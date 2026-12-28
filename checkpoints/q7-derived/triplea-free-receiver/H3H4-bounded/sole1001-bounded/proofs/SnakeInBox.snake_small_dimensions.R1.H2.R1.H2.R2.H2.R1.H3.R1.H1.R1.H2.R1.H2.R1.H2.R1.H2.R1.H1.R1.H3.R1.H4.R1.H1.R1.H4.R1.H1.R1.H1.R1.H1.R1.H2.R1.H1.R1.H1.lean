import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x14267d284)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee1642b853) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3c871) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1822fc50841)) (.fork (leaf 0xe21bc3584f) (leaf 0xbc571238))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14e86c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xde1a433863) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x11218d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1a23346288d)) (.fork (leaf 0x1f22043c875) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1ca2d452885) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1546a1540)) (leaf 0x1722d452835)) (.fork (leaf 0xfa1742a84d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c2364688a1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19e32463847)) (.fork (leaf 0xfa1e43a835) (leaf 0x120890))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1c230450899) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xde1b435863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635469853)) (.fork (leaf 0x1fa2043e86d) (leaf 0x12681c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc788e1)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 41 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 46 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14be9028a)) (leaf 0x16e2d459893)) (.fork (leaf 0x108159) (leaf 0xd212414809))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3846f8db)) (.fork (leaf 0x12621441803) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21bc34851) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1776e72a2)) (leaf 0x1f22e454899)) (.fork (leaf 0xd219c24829) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a464869)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x15229c52829) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x15eeb6294)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1c619c32863) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1922a444809) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21dc33837) (leaf 0x122894))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15229451885) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1da1b43584d) (leaf 0x11b886))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1b22e44c895) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3785f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x42004)) (.fork (leaf 0x15a2ac4682d) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 49 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x144858)) (leaf 0x1822c454891)) (.fork (leaf 0xf21642b849) (leaf 0x5209404805))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f236464859)) (.fork (leaf 0x2022043c841) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xfe1c43782f) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b458871)) (.fork (leaf 0x13a26c4a88d) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x16fed85ae)) (leaf 0x1822e45a899)) (.fork (leaf 0xee19c31827) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16e2a453887) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x157ea854e)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfe17c2d84f) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ce39471863)) (.fork (leaf 0x15224444885) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2344648c7)) (.fork (leaf 0x105175) (leaf 0x121892))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x2b3)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf61ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16e25c49887) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fe2043f87b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023f4788c1)) (.fork (leaf 0x1762b45582b) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 47 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x150e9a28c)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3846f89f)) (.fork (leaf 0x18a25444885) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1aa33462885)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1101f7)) (.fork (leaf 0x1c23045089f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x154878)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21c434829) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622a452829) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd219431845) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x105133) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x15a2744888d) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d63346588b)) (.fork (leaf 0x1021e43b875) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2a452885) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1141bf)) (.fork (leaf 0x1da1c43684d) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc3)) (.fork (leaf 0x15a2944682d) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 45 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x144e82286)) (leaf 0x1822c4568a9)) (.fork (leaf 0xee15c29847) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23846c899)) (.fork (leaf 0x1021f43c871) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1822e450841)) (.fork (leaf 0xe21bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x16ced229c)) (leaf 0x1722dc54899)) (.fork (leaf 0xee1bc33863) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23c4748e5)) (.fork (leaf 0x340580a012223044010) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1da3344684d)) (.fork (leaf 0x1021e434859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15229c51887) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x156ea6290)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x400708de1b836050060)) (.fork (leaf 0x12e23c43883) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1d432835) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23645c879)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61bc35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x115195) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b634c49853)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023f47c8e1)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 47 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1468dc)) (leaf 0x1762d459833)) (.fork (leaf 0xf61742d853) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x10712b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x12a22442883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1aa32462885)) (.fork (leaf 0x1e22043886d) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x153876)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21a432849) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2744a893) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e2344668c9)) (.fork (leaf 0x104a07) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15229c44829) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x161ebc296)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1c619c31823) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a23445885) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1c43684d) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1b22844c819) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x14968b288)) (leaf 0x10e1b1)) (.fork (leaf 0xf21642a819) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f636c698cb)) (.fork (leaf 0x14621c42883) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1de1fc3786b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1736df2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe21a433849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1a626c49883) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e32c6388f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e29c51827) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x14a864)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0x1be1fc2f81f) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c51863)) (.fork (leaf 0x15222442809) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1e43b867) (leaf 0xce595242))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62cc51883) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x2bb)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xe21b43584d) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x102151) (leaf 0x2023e478881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(inc h 43 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x15369f28e)) (leaf 0x1171b3)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x116a2b)) (.fork (leaf 0x3105209411822042804) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1aa31442845)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1c22844e891) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1558fa)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1d21c434829) (leaf 0x119802))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16a2744a885) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1c234464851)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1d22c454829) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x14d8ea)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea19431845) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a2344280d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a23346588d)) (.fork (leaf 0xf21dc34859) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161fb)) (.fork (leaf 0x16a2b452885) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xda1942682d) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10d1ef)) (.fork (leaf 0x1762744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1f23846c8d5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xea15429815) (leaf 0x73)) (.fork (leaf 0x17e2c45788f) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x143856)) (leaf 0x1822c4578a9)) (.fork (leaf 0xee17c2b853) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c236464899)) (.fork (leaf 0x1021fc38841) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1822e4588a1)) (.fork (leaf 0x1de1c43786b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1e23bc68871)) (.fork (leaf 0x17626c4981b) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219c31847) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3446684d)) (.fork (leaf 0x1f21e43a869) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1488e0)) (leaf 0x16a2944a835)) (.fork (leaf 0xfa1742a81d) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x400708de1b034050060)) (.fork (leaf 0x12e23c44887) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae32463887)) (.fork (leaf 0xf21d42a835) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1c230450821) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3b47586d)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d43685d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc708c1)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 126, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14ce9228a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe1742d853) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x10ea1b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19a32462845)) (.fork (leaf 0xe21b434851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe21a432849) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x16a2644a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1e2384688cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c4548a7) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x14b8e6)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1c619431823) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394718a5)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1dc33857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a29451885) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xe21b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10f1ed)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc3785f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x54028)) (.fork (leaf 0x1da2c4568a5) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x148689288)) (leaf 0x1e22c454891)) (.fork (leaf 0xf21642b819) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x106181) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1de1c43784f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a468871)) (.fork (leaf 0x1422744681d) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1706d95b0)) (leaf 0x1722d454899)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d2394648a9)) (.fork (leaf 0x1a625c49883) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1f43d85b) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x16e2a453827) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x15aeae55a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1be1fc2f857) (leaf 0xa213424845))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ca38c51863)) (.fork (leaf 0x19226444885) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a232462889)) (.fork (leaf 0x10a175) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102145) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c62cc558a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2b7)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fe2043f877) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x2023e4788e1)) (.fork (leaf 0x1762ac5188b) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 43 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 54 7 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 48 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(start h 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1478de)) (leaf 0x16e2cc51893)) (.fork (leaf 0xb614c2581b) (leaf 0x420740c815))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x14a25446885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x19a31442845)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc6585308))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1181f7)) (.fork (leaf 0x1c22844e899) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x181efc2a8)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21a424829) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2644a885) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e2384688c9)) (.fork (leaf 0x1fa1f43d875) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1d22c454889) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x165ec4298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1b432863) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x10a133) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15a27446885) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e43b875) (leaf 0x123816))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10f1fb)) (.fork (leaf 0x16a2a452825) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x118a2f)) (.fork (leaf 0xfa1b43284d) (leaf 0x11c888))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1762744d893) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1f23646b859)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba15429815) (leaf 0x6604c)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x145e84286)) (leaf 0x1822c456891)) (.fork (leaf 0xee15c29817) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c23644c859)) (.fork (leaf 0x1021f438841) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1822c450841)) (.fork (leaf 0x1de1c437867) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1422744d895) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x14f8ee)) (leaf 0x1f22e45b899)) (.fork (leaf 0xde19c31827) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a626c4a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1f22043c859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1576a754c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x10915d) (leaf 0x16a2cc1a833))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15222443885) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0xea1942a835) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c629451883) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x158900)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1ac3182b) (leaf 0x11a884))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10d1d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023f47c881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 47 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x14fe9828c)) (leaf 0x16a2cc51833)) (.fork (leaf 0xbe16c2984b) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x12a23444885) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x19231442845)) (.fork (leaf 0x1e220438869) (leaf 0xc458123c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17def42a6)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219424829) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x13a2644a885) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43d85d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1622a452889) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x14c868)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xda1a432863) (leaf 0x1021e438869))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2744688b) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b63346588b)) (.fork (leaf 0xee19c2b837) (leaf 0xd259d244))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1da1f43886d) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x60040)) (.fork (leaf 0x1da2c45682d) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 45 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14585a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b216424819) (leaf 0xb21240c809))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x14622c42883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x108a0f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x151872)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xf21a433849) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1622a4538a5) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x15deb4294)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x10aa13) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1922a448889) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfe1e43b837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2bf)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfa1b43582d) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c895) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x12789e))) (.fork (.fork (leaf 0x10c151) (leaf 0x2023c4708c1)) (.fork (leaf 0x1da2c4568ab) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 49 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x153ea053e)) (leaf 0x16a2cc52895)) (.fork (leaf 0xba16c2681d) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3105209411021441004) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1111c5)) (.fork (leaf 0xfa1e43a865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1822844e821) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1857032aa)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21e434829) (leaf 0xb0559232))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13a25442815) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1e238468851)) (.fork (leaf 0x1fa2043e875) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1d22a444829) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xca18c22825) (leaf 0x19231444885))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1da3346588d)) (.fork (leaf 0x1f21e43b859) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x19214424809) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2b452825) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1822fc588a1)) (.fork (leaf 0x1da1f43682d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x13a26c4581b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3e871) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x7f07e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 46 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x142e7e284)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c29817) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021fc3c841) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b62744d81b) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xee1a433863) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e23c4580f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1da3446688d)) (.fork (leaf 0xf21d434859) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d452825) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x148860)) (leaf 0x1722d44a835)) (.fork (leaf 0xba1542681d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21d432835) (leaf 0xc958b240))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x1c230450891) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x188f0a612)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf61b435863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fa2043e85d) (leaf 0x12689c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc788c1)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 41 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x14c69128a)) (leaf 0x16e2d459833)) (.fork (leaf 0x10c159) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c237c6d85f)) (.fork (leaf 0x14621441803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a32462885)) (.fork (leaf 0x1021c436869) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1528f4)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21c434865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a454869)) (.fork (leaf 0x13225449885) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1622a453889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x14b866)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1c61ac32863) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da394718c5)) (.fork (leaf 0x13623c4688b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21dc2b837) (leaf 0xd0599244))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1c436865) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1722644a819) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1ec3783f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x4e01c)) (.fork (leaf 0x1da2b45582d) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1448d8)) (leaf 0x1e2304588a9)) (.fork (leaf 0xb215c24819) (leaf 0x9211404805))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c698cb)) (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1de1fc3886f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1422744a81d) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1706d929e)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xce18c23827) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x1a626c4b893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x15a6ad558)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d639471863)) (.fork (leaf 0x15226444885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d2344648c5)) (.fork (leaf 0x108175) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1c629c51883) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2b5)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd618c2582b) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e25c49817) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe214424811) (leaf 0x2023f4708c1)) (.fork (leaf 0x1762bc558a3) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 48 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14785e)) (leaf 0x1762dc59833)) (.fork (leaf 0xf616c2984b) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12a22442805) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ca33462885)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x112a23)) (.fork (leaf 0x1822844e899) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1816fb2a8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1d21e438869) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2644a885) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c234466851)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d22a452829) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1656c3298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xd219431825) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x108133) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2744888d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1d63346584b)) (.fork (leaf 0xf21dc3a869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424845) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1171bf)) (.fork (leaf 0x1da1c43682d) (leaf 0x11c808))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x13a26c4988b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23646b899)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x64048)) (.fork (leaf 0x1da2b45282d) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 66 [68, 74, 2] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x145683286)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xae14c23817) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1f23846c859)) (.fork (leaf 0x1021f43c841) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x2023045c841)) (.fork (leaf 0xe21bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b474871)) (.fork (leaf 0x11519b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x14f86e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xde19c31847) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a625c4a893) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1f22043c869) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15229c51827) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1576a7290)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1da2b43682d))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14e23c43883) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19231c43847)) (.fork (leaf 0xfa1d42a835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x158880)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3a43c86d0d61a834c61092)) (.fork (leaf 0x1fa1f43685d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213424811) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 42 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 47 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 105 [106, 107, 109, 97, 121, 73] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x14f69728c)) (leaf 0x16a2cc51893)) (.fork (leaf 0xba16c2981b) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x18a25442883) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca32462885)) (.fork (leaf 0x1021c434851) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1538f6)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf21a432829) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a25449885) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1a233464891)) (.fork (leaf 0x1021f43d875) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1d22a453829) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1626bd296)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1c61ac31823) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744688b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a2a452885) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xfa1c43682d) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1b226444819) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x128820))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x5d03a)) (.fork (leaf 0x1622b44682d) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 45 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x149e8c288)) (leaf 0x1101b1)) (.fork (leaf 0xf216424819) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b634c6589b)) (.fork (leaf 0x12622c42883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1fc37867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x173ee02a0)) (leaf 0x1822e454899)) (.fork (leaf 0xe21a433829) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23c474869)) (.fork (leaf 0x1a62cc4d893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14a8e4)) (leaf 0x17e2dc59837)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d638c51863)) (.fork (leaf 0x19222442809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfe1e43b857) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2bd)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21b43582d) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b895) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c69897)) (.fork (leaf 0x1fe2043f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0x104151) (leaf 0x2023e4708c1)) (.fork (leaf 0x1622b45588d) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 43 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x153ea028e)) (leaf 0x1722d459835)) (.fork (leaf 0xfa1742d84d) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3105209411821441004) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc74879)) (.fork (leaf 0x1c23045089d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xf21a424829) (leaf 0x119882))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d638c658ab)) (.fork (leaf 0x1aa2744a885) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e238468891)) (.fork (leaf 0x1021f43a85d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1d22e454829) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1686c929a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea19431825) (leaf 0x15229444885))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2b446885) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1da334658c5)) (.fork (leaf 0x1f21e43b869) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19216428849) (leaf 0x2023f47d87d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1822fc5c841)) (.fork (leaf 0xfa1b42682d) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1131ef)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3e879) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3)) (.fork (leaf 0x1de2c45788f) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 46 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1438d6)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xbe15c29817) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c236464859)) (.fork (leaf 0x2022043f871) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822e458841)) (.fork (leaf 0xfe1c437867) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16c6d129c)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xd219c31827) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a22444788d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1a23344684d)) (.fork (leaf 0x1f21e43a859) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1566a5290)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xfa1742681d) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x400708de1b834050060)) (.fork (leaf 0x14e23c44887) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1d432855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a45c879)) (.fork (leaf 0x1c629c528a3) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1578fe)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x114195) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae34c49853)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 47 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x14d69328a)) (leaf 0x1762d459893)) (.fork (leaf 0xba16c2984b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x11a22442883) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c436851) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x17e2844f88f) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe21a432829) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10e1e9)) (.fork (leaf 0x13a25449885) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c2344668c9)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1616bb296)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a23445885) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1dc33837) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16a29451885) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xe21b43282d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1131ed)) (.fork (leaf 0x1722844c819) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1dc3783f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x5a034)) (.fork (leaf 0x1622b45282d) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(bitC h 20 0 2 (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x148e8a288)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xb215424819) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1be36c6989b)) (.fork (leaf 0x12621c42883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1de1c43782f) (leaf 0xc057923a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x13a2544681d) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1508f0)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xf21c434867) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1f43d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1ce2a453827) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x15b6af55c)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d639c71863)) (.fork (leaf 0x1922a444885) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d234464889)) (.fork (leaf 0x10c175) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x103145) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c62ac51883) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2b9)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfa1c43686b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e25c43817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fe2043f86f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762ac5182b) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 43 5 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 48 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x152e9e28e)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xf616c2981b) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1151df)) (.fork (leaf 0x18a2944a885) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462885)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844e891) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15587a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d21c434849) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1c234464891)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1622a444829) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xda19431825) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a27446885) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da344668cb)) (.fork (leaf 0x1f22043c877) (leaf 0x123896))) (.fork (.fork (leaf 0xd216424845) (leaf 0x110a1f)) (.fork (leaf 0x1ca2a452885) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xfa1b43282d) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x13a26c4981b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xea15429845) (leaf 0x70060)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 46 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(filled h 47 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x146685286)) (leaf 0x1e2304588ad)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x3205404805))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f236464899)) (.fork (leaf 0x1021e438841) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x20230458841)) (.fork (leaf 0xfe1c43784f) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23b468871)) (.fork (leaf 0x1422744d88d) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x16fed829e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xee19c31847) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a625449883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1f21e434859) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x157ea8290)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10c15d) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1922a444887) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x10d1c7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x121812))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x18ff182b0)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61ac3184b) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b235469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f4788e1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 47 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 63 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x15069928c)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf617c2d853) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6785f)) (.fork (leaf 0x18a23444885) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca354668c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1c22844f89d) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x17e6f52a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xf21c434849) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa2043e87b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14c8e8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xea1a432863) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a24446885) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b63346584b)) (.fork (leaf 0x106a0b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15a2a452825) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1101bf)) (.fork (leaf 0xe21b42682d) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x17627c4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1c23646b899)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x43)) (.fork (leaf 0x1da2b45288d) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 45 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1458da)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c42883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21bc36851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x176ee62a2)) (leaf 0x1f23045c899)) (.fork (leaf 0xf21a433829) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4648a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1d22a4538a5) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x15e6b5294)) (leaf 0x16e2cc53837)) (.fork (leaf 0x10c15f) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1922a44c889) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xf21dc33857) (leaf 0x122814))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x63e)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b22644a889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1622b45582d) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 49 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(finish h)⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1546a128e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xfa1742d81d) (leaf 0x14226410819))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c688a1)) (.fork (leaf 0x3105208c11021441004) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x120810))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1c22844e821) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15687c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d21a424829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43685d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1696cb29a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1da344668c5)) (.fork (leaf 0x1021e43a859) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47687d)) (.fork (leaf 0x15a29442825) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1c43786b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1b235464899)) (.fork (leaf 0x1021fc3e841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 46 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe67a813f99ca04fe668813f999604fe60a8ccc802b005409fc273027f09fc09fc02b027f0a0409fc27b027f36fc09fc0df027f367c09fcdbd027f36a409fcda7027f349c09fcd39027f352409fcd59027f35bc09fcd89027f35a409fcd6b027f357c09fcd61027f355c09fcd47027f34dc09fcd25027f347409fcd1f027f04fc141c71117c5037e01580df84da037e14280df84e6037e13f80df84f6037e14080df803a037e06f8283829a0a0e6b6828399fa0a0e6c382839a260a0e6d082839a4e0a0e6c182839a720a0e6b482839a923562015c02b05070a046ad402b80560a0e13d8d4a805709fc015c02b1a7509fe139827f850634aa139c27304ff0a1468a427384da09ce13f8d0284db0894136c27319cd089666f8225844a33820a6c14d1b1d005600a826d850209b613d826d805609b6141826d850a09b613f826d9b4609b66d2826d9b1e09b600e826d9b0e09b606f826d9ada09b66ad826d9a9609b669d826d9a5609b668a826d9a020536679814d983e33d206fcd8f01bf357c06fcc371ac100766c7801d9aea007661d8d76802b007400ac283002b00ac00ac281002b09ec00ac285002b09cc00acd8b002b363400acd75002b35dc00ac14d002b345400acd2b002b34ec00acd4b002b356c00acd6d002b35bc00acd5f002b356400acd49002b34e400acd27002b344c00ac01501bf339c06fccfd01bf037c679401599be005600a8ce0829b09fc0a6c273029b34040a6cd03029b33d40a6cce7029b0534670401d84da0076140801d84f60076015801d85060076142801d84fe0076139801d84d600766b8801d9ae600766af801d9ab600766a5801d9a760076694801d9a56007668e801d9a2a0076680801d9a060076679801d99d2007600e828799963342141c28505070a0c68b42859a160a161138d0c84db0a04136c26d1ab90a066a7828180063542136c27b04db09b46a6427b9a7e09ee1148d4084db00ac136c26d1a7900ae143802b850600ae696802b9a5e00ae68e802b9a2e00ae685802b80563432136c26d04f70a1c698426d84f609b61368d1a84f70a0413dc27b1a110a061428281850233c2142c297050b0a1466e4297a1ba0a5e86d8cc8850f09b4143c2831a3109b613d826d84da341a13dc28104f709ec6774281850a0a061408cda850b436c142d0d9198d0a0e136828384fe3412136c27b04db09b4676427b850209ee13d8cd885034364140d0d7198909fe136827f84e633aa136c27b04db09b466b427ba1ae09ee86a8cc284e709b4139c26b19a909b686a826da1a63302135d0d304d7434465f4269a14209a65fc909c8017002c7af425580163d72129c00b1eb509460058f58849f002c7ab424d9eaa002e5f78f5280130024005cc6b0015092e004824b98d2002a003c009000f319c0054005800a001e631800684930014124cc61000d0906002824198be001a11cc009047331140054003800a000e619800680030004001cc2f000508de0008237985a000a119c001046730ac0014229800208a66148002844f0004113cc230005089600082259836000a110cbfb04432fc4604421797f2085e5f78c0684272fc4109cbfb1809083e5f7820f97f2300a105caaf00150826555800a840f2aa4005420594ee002a101ca7300150806535800a83fb299400541fb94c6002a0fcca5d001507de00581f794ae00220fac00b03eb294c00441f3943a001a0f8ca17000d07be50a800683db284c00341eb93ce001a0f4c9e1000d079e4ef800683cb277400341d393b6001a0e2c9d9000d06f64ea8006835f274400341ad939e001a0d5c0070357272400241a5800e06964e380048347001c0d1c9c50009065e0038197938600120c9c007032727040024191800e06464df8004831f265c001418d8ffa000a0c5c7f9000506263a8800a830f1d3c00541858e8e002a0c1c72d00050606395800282ff1ca4001417d8d36001a0bcc699000d05de34b800682db1a54003416b8d26001a0b4c691000d059e347800682cb1a3400341638d16001a0b0c6850005057e331800282b3192400141538c8e000a0a6c645000505062698008827b1344004413b899e002209bc4cd001104d6265800882431324004411f898e002208bc4930011045624880088227123c004410f891a0022081c48b001103fe244800881fb121c00440fb8906002207cc481001103de23e800881eb11ec00440f388f20022076c475001103ae239800881d311bc00440e78012039e235800a81970024065c467001502fe00480bf88c6002a059c0090167118400540ad886e0012054c4350009029e2198004814310c4002409f885e001204ec42d0009026e2158004813310940024097881a001204ac40b0009024e20480048123100c002408f87ee0012046c3f5000902261f98004810f0fc4002408587de0012041c00501070f840034081877a000203bc3b7000101ce1da800080e3094c000406d849a0002034c24b0001018e0c6800880bf062c004405d8312002202dc187001101660c1800880af0604004405582fe0022029c169000101460b28000808f026c002403d812e001201ac091000900ce047800480630234002402f81120002016c05d000100ae02c8000804f0154000402580a6000200bc035000100560198000802300c4000400f805e0002006c02b0001) (ReplayFast.packedGroup 6 0x2faa266c1a10475132e22384cb97ee132e52184cb935e2fd2264c1b1099306d4264cbe10993194c3df44c797fa131e5df84c7963a131e46c8bac898b0cf41d344c397fa130e17f84c38aba0dfa260c9f7098327ac10944bf97c612fe38f84bf98fe1c720a8c15117c512f6277823a89730bfc25cc2f109730c0425ccbfd09732fac25ccb5d175912ce5fe84b396ba12ce46884b397722eb21c1c38317e5124e38f8be289230bdc19b42b985722fa2247caef091f2bc4110448d8dde123637c8c0089170bdc19943df8f0e0f7a244c181091328946004487936a121e4dc852e890b2fdc242ca43090b32b452544839012120e306832a89030f24297447f877a11fe58e847f91c20ada23ec4eb08fb1834297447b889e14da23cc4eb047511de5088475883a2fca15bc2b717d10aae5de82aa80472f84011cc190047008c5f0447397e611ce49184738cae11ce54f8473934e2562235c46b201511c6235900c88df11ac807446988d241aa236cbe308db1bfc38e446ba00a11ae124900688d3418c234c24b20c9119e5f4846785fe0ada1fbc7cf07ed107e20f902288cb107c8124463883e409a230d08b08c3144c846445f97962d2a22dc52f08b714cc22dc0e9089d11661448be688af09241074451800e11fa227c507089f13fc10b443991a2246221bc8c317d50afe15f8be8886b2f9c21ac5410511101e5fe84078bde101e20384358a0e085a138c56f04e110ce380843382562faa218cbed122110be5f6842f97b62442216cbf7085b2f6c215c9a714850e1e5f98387870e10ae62c838a88530e1c5f94427882e109e209820e884b232c48c426f97da09be5df822791b224620eccbeb03b32fa40ecc83304dd01863ca806183b22fa2009c2270027004c0304423843a108e26f823c88432f9c210c2570525107e80e841f800a407a206c7610f91102e44d891084331f5c10c440985fe0cda203c5ef080f04842f9440584ae0a52201cbe1080702c4201c1b1003d10062c5840195462d2a1ffcadd17010ff6515821287f32eac5fe43f78f9a08821facb4f07eb32d45a543f3977a0fce5048b5087e3043c10b43ef93fa0fbe4f882128087010c1f7c65917c10f6e4f683db97fa0f6e5d983db93f20f6a1f6cadf07db13c45fa43eb87aa14ba1f4c11f07d304dc29b43e78a6e0f9e62e853083d307a41f2c16304250f8e0f4821287c3288410943df8f2608821eec6d310e90f6e10983db94420f6e5ad8baa87b32a141ecca9104410f5e275852e879b2fdc1e6ca2114910efe4dc8bf6877b2c9c1decb1f077b2fa41dec56b17f90eee22383bb94860eee4d38bf4877302ac14443b7816204021daca4517ed0ece3b683b38eba08820dcc1b904750ebe2cc83af96da2ff21d2c243074708541cfc21d042d0e765f5839d96ca0e7638388c2872f282c1cbca09072f280c1cbc101072f012c5f9438d80fa2fd21c4c5f517f908663ec821984320e2611083898496085a1c0c28f17cd0dfe2f98bfc86fb2fb4488437b92222fb21bbc38d17e50dce1998bec86e3433c86f400180023f7a1b6c0011fb90dae0008fda86c300047ec40df81be3a521acc0df1d250d5e06f8e9086ab037c747435381be3a321a8c0df1d15005600a8e2084ff09fc706434984fe382a1a2c27f1c110d0e13f8e06866309fc70242338466379a196c2331bc90c861198de2863b08cc6f043178466377a015c02b1ba90c560158dd284e709cc6db431384e636d2136c26d1b010c461368d7e816b02d46b24309816a358a140c2811aa90bce1408d5284f709ec6a242e384f6350a09fc13f1a6901fe03f8d2285c301fc6904285850a344216ec2851a1d08961128ce485b70894671426b84d6334a16cc26b19a10b568688cbc85a72fec5b8426f97f209ba00ccbef00310a4e1498be6859f24645f6402980522f8215ec2bd17d10b1617882bc856b26d45fb42b395222d4a158cbf90a9d0abe44682ab963a2d32154c0d3055302ac154c415020d0a963c582a58f2e0882150cbf3054326bc150c9bd05432fd414fc33d07050a6e567829b95a20a6e0cf823a821b0334086c0390219040e5f4810397e6040e081829b821e0a6e284829b8a160a6e1c2829b85720a6e0068bfe852f141414bc50d042d0a1e5f3828781560a3a000cfd3000300047ea40df9d0e037e11b8e88805709cc015cdbb005700ac06f427384da09ce1398286805709cc015c02b1b1109b605a826d84da359a139c26d04e709cc6b540b59abe02d66b080af815e02d65f180b58d7a02d605a8be0850f3614143cd9b050f3674143c01d1afd09b613682878502355a136c26d050f09ec6a3426d827e09b61368d36827f01fc09fc13f1a4901fe68e807f9a3e01ee03f807b97c601ee33c807b80f62f8200ac27f002b0054707427f9c0209fe11c8e02802b005413fcdfd1bd900561198015802a37a2119cddb046708cc6ee4015802a09fe139827f805609fe6eb827f9bb209fe6e0827f9b8609fe13f82879ad20a1e6c4828781be0a1e6dc82839b4e0a0e6208da881bf037c6cf427f9b8609fe6e0827f9abe09fe61c8d60805709cc015c02b1add09ce139827f85023562139c27304ff09ec6a4427384da09ce13f8d38802b04fc00a426d827e09b61398d26827f04fc136c2851a2504fe136813f844a04fe135813f99fa04fe67f813f99e6)) (q (ReplayFast.packedGroup 6 0x2565fb809593f202565e4809593da025604a82cd859a0e2e1c583b1876210760ba841d883a18ce5f08633836218ce11d8633971a18ce03c866a883b16bc20ec5b5083b12fc20ec63d083b2fac20ec597083b2ff420ec381083b0b1c20ec333083b0e4c20ec89d083b14b448e43b1866e0ec619583b18a2e0ec640983b1913a24721bcc19906f30de42ef438b8a5e0e2e299838b89320e2e252838b82420e2e10b838b83a20e2e0cc837980c60a521afc17106bf041c1afc053066d0b3650182cd93da0b364fc82cd883a0b3605782cd81560b3605182cd816e0b3638f82cd8e320b3631e82cd80f60b365f582cd88f20b3611f82cd8b3a0b362cd82cd83320b360d982cd859a0d7e107835f842e0d7e19b835f89320d7e1af837981de0e1204ac5b9012b2fdc04acbe7012b16dc04ac5b5012b02541bccbe106f319d41bcc26b06f30e2c1bcc49906f312941bcc379076302bc1d8c0ab0e310de65fa83798cea0de620e83798ce20de60ba837982020de61bc83b1876218ce3198679827619e61c0867980b2085a338cbf70ce327b4338c9f90ce31c64338c6a70ce3084c338c3810ce30a24338c0590ce3085c338c59b0ce32fac23642f985e20be617c867197fa19c65f48671963a2eaa1c5cc7907172fdc1c5cbc907172e341c5cacf08f909ae5e4826b98f209ae56e8b8c812b107404acbf7012b280c04acbc9012b27e404acc79012b010404ac0b1012b041404ac671012b16dc04ac5b5012b31e404ac5b9012b126404ac4a5012b0254135cadd171902565fa80958a7e025619e8095814e025609d8095817a02561c58095842e025604a826b833a09ae135820e8ce31074338c0410ce32fdc338cbc90ce3280c338cb8d0ce30e0c338c33d0ce311f4335cacd17e9199637f84368cc72884523465d97fa19762cb8bea8cb705a421b465982ea196605581008cab10d432ac0590701192e4d7864b89ba192e19e8bf48c7b1bd431ec6ff04250e3e12f838e8b1f06c45f0439390260cca1c7c19905210c5631e8be086030c0418ac8eb17d10b665f482d984420b661ef82d9906a21da142c76f08b109fe1c7827f87262ffa135c265052908ce358858e824f26cc093c9af08f902965f180a5814a049e0ab8127824e083a0a6c257029b098c0a6cbe9029b222c0a6cb1d029b0f7c43b407f80fe365a00ac015005709fc015c02b029b37e46f6407f80fe053600e814d8622366203fc14d00ff089403fccf900ff0a1403fc07f046704fc119c27b04670a04119c0b5046700746bd4225844a08ce135823385aa08ce65d8233997208ce16c8233999608ce6068ccc805708cc015c02b062b0c4c18acda9062b369c18ac3150c973704325cc411b851926324864b97d6192e325865597da1956795865585f23ca2324c6490cab2ff432acf2b0cab239c794464b9e56192e28b8f288c933cac324c3071e51191e7fc864784823fea322d0590c8b001c82d4641a0de190625b906c8c7f41dc31fc00920f118e685b8639a17218e631c863b96ce2faa31cd0b90c73134c85b4637a15218de1de90aa851f095c147449b842e126e227849b893614c231ac25f051518ce1448be68c571a8c10945f3889e0e222b2c07d0be5074629781d18486074629981d181d607460cc8564839307440e4c1c917fd18967b08625924a3d8a30dc0c70c3703345ff46178a5a00d2241c4830c2f20245f6461190ea2fa22fcc19b0bf306dc22745f5a18e4322197c19f17cd0bae5fe82eb898e0bae2d282eb97da0bae475832e83870bac5f541bf838606fe0df8bfe8be713ec11f436386c62ffa2f0c19f0485177e27582428b4b16945fe45cb8362172e03a82448b8b38442e2c1b51c25170e29985c381f214ba05ec0bd07f516fe71185bf8f2a38922ddc791180114f629e8242896f12dc2ddcaa117e516ce31c8be08b630bdc2d8c2f10b630be42d8cbfd0b632fa42d2cb1d0b4916b61c285ad98260dda2d4c28500fd16265f1858980ea16222d2cbad17f9168e49889d28b332f9c2ccc25703950d9e7b08367926a3d8a1aecf7506bb3ddc1aec35d06cf0d9c5ff457784ae0a4a2b6c5770ad9055611a853281772f8c05dc1510177055405dc0bb0a4d163e365858f8d9a084a2c5cb1d1761162605c81508aff2ebc5fe457989d608fa2bbcbf50aef32044c9456d931e2fd2291cba917f9046e3828212814b2f8c052c0a50237046c0ab45178a46145a2b5c5330ad714bc2b5c1210acb03e410b455b8a822e1a2abcbf70aaf2f742a7c9b5148514fe5fa853f875614fe60c83b08a7b305c11f4539954614e654c85368a5b2344296c8d90a5b2fac296c25717d10a461488be68a5728b4523452997ce14a605183808a4f0464293c123041d073650481cd877a2d420e0c1cd0383070410b452597ce149612b82908a470c3c291c8d317d50c665fb83199446291a183c30706330c64291cbed0a2f236c5f44515927e14564a2848c8a0b2f44282cacf170110ce09484338866083a0decbf7037b291c0dec1bd1485072e0cf8292838f071c0e5c1cb17fd13de468891689c30ba45f544dd935e13764de83a7874e2fd20f1c1e3042d13563918be289a72d7c269c5a317f9134654c84d1877a2d4a1d4c3a917e90aee1de82bb8aba2d4a0adc15b17c500d615d8be880632fa4018c035006300c415d44cf85d2) (ReplayFast.packedGroup 6 0x1afa345c68b0d810c2676f86c0827f04fc184468b9dc204fe09f8ec28d133b1c09fc13f1d511a1e09f8eac81bf3a0c06f46859d0a037a179ce8105e51a0e73f82f285c739f417146819cf60b8a170ce7705c10b7634082dc85b739cc16e413f827e0b6a340ce75027f04fc72c46499cba04fe09f8e3e8c8f390c09fc13f1c4d1916715813f827e3852320c13f1c310d266fb8348868b37d41a243438c820d0a140cdf1068504fe09f82808c8304fc6f9432d9ba20cb231fcdcf06590c866e683208c6f372c190431d8c6e0c7213dcdc7063904fe13d813e8c6f372413dc27b1b5509b613d8dae80ff09b403f4311862201fa13dc27b1b2116a66ca827b84f635e2238c27b1af9089611285a888df1b3c2d44371a1960dc2235d0cd06e10b5665c82d488d332ec16a42698c6e09a6134868088cb18fc232c64108cb11a4232d0570c89118e2318686883f107c344435986b21aa2231c46f08c5107e235846486b30d6420f446f88de406a235c46b20310d661ac901688df1924237446b8c8e11c21acc35908d519267fb868a8c8f3fd434643599fe6191a126cf3d04990d5e349868286ab1a5434743538d2e1a421a8c6b70d5d0cc635c8648862f1aac18bcf050d650c2676e86bc81bf037c34242f386b21a7a171c3570d490b861aa86c285bb0d4c36442db8d9a0b6e7388350850337bc198413f9b8a0c5a05ac13f016909ee13d8308827f04fc140427b85b60bca09fc13f04f50b6e17182db9a660b6e17082db99ee0b7216ac2db05ab0b54667463b89a618ea081c0ff0205198e14e8662881b012c20640bd848202f217cc2f705f119c656786708993067c26445a38482168a0e5c1cb17cd122e2458bec884b10945f6440b88162fb2150c9b505411b1605786c4805324645f64023804600a2176c2ed17d50b9e1738bea8bdf17bc5fe4755918e2faa3a9c91717d908de11b87fe8ea3246c5f6474f922a2fb23a6c91317d91d2e4608bea875b0eb45fa4385870a2fca3a4cba717f91d1e38f8be2804300845f0474590e22fa23a1c8c517d51d0643c8be88e7f21dc5f4473d90e62fa238dc71b17c51cee5238bf68e7329345fb473794922fda39ac2390eb51cce1258a7a8e6325745f9440f8492103a2f8c5f117f90b961728bea8bdb17b45fe45f78bee2ff2397c96317e50a360038a6685170a345f3422985162f9a045c22901150cd619a8bec8e5b0ccc5f6432b86562fb238ec71d17c51c6638c8be28e431c845f146438c862f820abc15717c50eae1d58bf487f709041fd472b94862fda00fc01f17c11ca64ad8bf28e4f25645f9472397c61c7a10cc22304311c5e273823a8e2b097438ac83317d106265f58189830e06260c488c48e272fdc5214711836208ea387c23f0e1f08ec387c21d0e1f0854387c0eb042d1c361e48bf28dfb262c5fa46f381621bce0208100875f134c1d7c3af17d51bae5e48b808dd3030c374c0d3041d1b9e12089d28dcb2fcc372c41b053f0f2414fc041053d1b7617886dd85fe1b765f586dd96ba2ff224ac24b09291b6e5e48b808da32f3c5c04225844a33ea367c22519f11b3674b8e988d933a5c74d46c39d2e3a72360cef31ded1afe7798ef88d7b3bcc77a46b99e363c7a35bcf1b1e411ace78d8f1c8c93192479746af8c923cc2355c6491e59191e3238ffe8d5340a481646a59d2e3a7a34fce971d411a767798efa8d373bcc77e46999de63bfa34bcf1b1e451a5678d8f248d273c6c79346918c923cca347c6491e691a3632390008d17191c8014689a05240ba343d0292061191632290608c83190483a463f8c7e41fa342ce971d451a0e3248f368c7318e485e402b8056387a340d0a3214d18de31b90ae802b005471c438d95aa0e3233fc52f0cff14dc33fc3c30cff01c45ff467b843619ee0338244881b0104206c04f081b10345f0451b9412146e4468b508a33146428dc51b042d19e603d867980fa19e603a867997ea19e65f086799246262a338cad10ce32b34338c38d0475186630e86198c323002335c07d0cd713ec11d466397d6198e0698663854e0ba629382e88b5f15045a5439d886a2d2a168cbf705a32edc3314185940e2fda08dc7c1023706143df409597ee02565f38095812a046e5f1811b8b5e046e2da811b98f2046e2dc811b93f2046e504811b93da046e505811b82ea046e055811b866e046e195811b82ae046e083811b8702046e28b811b85a2046e14c811b97d6046e5f4811b9066046e21b811b873a046a325ca990c67204c3df428997ce0a2605782898d5a0a262c782888b6f2c745fe456d87be15b6110855f8ec21f0a20ec07b083b01f438c4203840608821d8c4bf07631c741d8cbe1076301ec3254379816e083a162c2c517d109ae33a823e83db157c2c84095812a07b662c81ed879207b61ea81ed97ee07b65fa81ed97ce07b64f681ed979207b64fc81ed8b5e07b62db81ed8b6a07b652381ed876207b65f081ed8cee07b613581ed883a07b605781ed8d4e07b614481ed86f207b610981ed836607b651081ed83da15b65fe856d8ada18ce2278633959a14da20ec725083b1c6420ec63d083b05d420ec0ab083b2fac20ec337083b0b1c1c043b18b6a0ec605883b183620a221c5c2f106650b3654c82cd954614ba04ac095059b28245fb409597ce02562d780958b6e02562da809598f2))) (q (q (ReplayFast.packedGroup 6 0x1fc610987f182c61fc636987f182d61fc63a387f182ea1fc605581068fdf1f743f7cbf70fdf2fa43f7cbed0fdf1fac3f7cb1d0fdf18145fe47eb96a61fae54887eb950a1fae30287eb97fa1fae1ed87e785b21f9e5ac8b868fc705a43f147e581622f823c6c1f1042516ee3c685ba8fc7058c30847dd97da1f765fb87dd8e561f763ee87e38c0a1f8e5c087e396961f8e27987df896e1f7e3b482cc8fbb2fa43eecbfd0fbb2c745a847db84261f6e41887408faf23443ebc52d0faf2fac3ebc30f05791f3e22787cf852e131a3e6c33b08a101461628051806a0146007805180a22ffa3dbc7d90f6f1f5c11047b18c1a0cda0dac1b517cd131632984c58cbe13165f084c5898a2fca1fdc33907f5132e26587b194122fda2d6c5ad17e513165fa84c5879213123d6c4990f5b0f2429a47ab97ee1eae0f187368f532f8c3d4c6750f4f1ab438c47a397ee1e8e4d2872a8f432fdc3d0c1e30e6d1e7e5fe879f860e17ba3cecbf30f3b0f241c1479b896a2fca26acbe309ab18f426a4797a11a1e5e14b908a8f133ea43c4cfa70f131e243cbc9691801073e71281cf839e388a2a3c5470f2f0d04228436386b60d8a3c2c21b0f090f860338bfe83c7289c1f0406180c2078a3c9c239091d1e3e0cc878f8f1e1e4e07f82168f1f06643c7c3f1057913165fa84c580f213123c5cda90f1704946d347899f521e264ba8fa686cb3ddc1b2c3651ee90afe01a82bf822a0afa262c4c517e90f8e0b583e28f0b019c11e478397c21e0e18a87839902190a3c0cb1d0c211dfe02e83f08edf01ec3b7477584b20a4a3adc259052118ae35a862a8eaf125c3abc4a3042d16a632e8be884032d2c100c20116a1128656e8b8c812f025c15f43438ca6192a16ec4ad05bb128410b42258b4e089611282dd8c6e0b761a282dd9c360b761a182dd863a0b7672282dd8c920b7617082dd8d9a0b761a482dd9c3a0b7671882dd9c960b7601582dd865a0b7671b82dd9c9a0b7606f82dd9cce0b7634182dd8eae0b762d482dd9cc60b7634082dd9d720b7675a82dd85ba1d6e768875b9d9a1d6e764875b8d521d6e34b875b8d261d6e344875b8d321d6e352875b8d3e1d6e34e875b8eb61dd612a877584a61dd612887759ede1dd67b687759ed61dd67c387759f061dd67bf87759f3e1dd67cd87759f2e1dd635f87759f6e1dd67d98774839317740e4c5e3006906fe0df81c98392085a3becbeb0efb08643a147799f121de67c287798ebe1de23bdcb1916a51de67cf87799f361de67da87799f621dd635e87758d721dd67f587759fd21dd63b187758d861dd682586c08cbb232c32ec8d90cb919a63348c008ee7164c3b9c59b0ee32ff43b8c8d117d51dbe3f8823a8edb2fb43b6c60d06551da6243876787aa2fca3b2cbf50ecb26cc37e470b87d21c2e26d82428ce719cc60046458c8a3eba364cf931f5d1a3e7c98faa8d173d9c7bd413f827e3e02198cf671f010936198824c862f0c5c12646899d8a1a3a184cec506110b6e16d8eaa85bb0b7475846879c82396a324ce411cc1191e70b8e2888df11bc717431d9c2e38ba140c31d050109ee13d82808c8b1a2c127c689027f04fc127c24f06630cc4320c6870c8319242d4c64705bb16a416e410381f2040a2d4c6450b5319042d3c5a908df169c1a1c343063b09b418e438b87162fb2112c2250ec902d623780b48d6711bc364407f88de01fa357c46f0ec91a2e23786b28d1311bc357413f88de04fa127c46f049d0cc623783308d0f11bc345464988de1a22323c46f0d0d0b7623782dc8c8b11bc324464188de191a2d4c46f0c89169e2378640868711bc1a1431d88de0c72238c46f08e115be23785a884db11bc136455194721c2a28ecafd15f511765bb8b74889b117422640db88ba036a00dc51d003509ce2b785508263169c098407f80fe09ca3b2c07f1b610c461888db08d930c44364447188e236b22d4c5a91b5902d605a8dac8d9302d46d9426d816a09b231cc639218109a6849826888cb119484446c18d824222231c4630d911d8e231903e80033eec00046bf9f761afa3afcfb90d7d1d767c68fa28eb73e2c7d147599f1a3e92005c00b1ee51aae0058f708d331aac7b843578d320d5a354c6990d511a6e34d86a88eaf3af476a46cf9d763b52342cebb1dad037e73680de8c7f39b43424015802a394a196c0151ca10c4e189832c84e709cc31f46cd862618fa238c4711b2502d605a8d928b5302d42d44469a18a432216acccb05a9107e665846886b3107c1ac46c9883e4102361c41f20750d661ac903c816b02d46bd407f816a01fa238c0b508e118e685a863884d3426c1344465a0a21192360d04f08c9118e7f7846280033f4400046bf9f9e00021b6cfcd06d91af67e5836c86d73f241b546b99f8e0daa1b0cfc506c11ade7e183608d671acc7ca46af8d5e3df2359c6af1ef104fe09f8f688d5f04fc7b2400b9ea2002a355cf4f001509567a5825484a73d1c12942519e860942127c6ab049d093679f824e827f04fc12646ab827e3d021abcf1906ad1aa678b835686ab3c541aa46a59e260d521a9cf1106a51a7e787835286a33c341a8469d9e160d42198c69d06610c5e7838330827f04fc18b469d827e3c2234ccef10d311a6e77786988d2f3bb434d46959dd61a6a349cee90d391a46773869c8d1f3b9435f468d9dc6) (ReplayFast.packedGroup 6 0x39620180e5897e039604980e596aa039639b80e58e5603960f380e58c7a039635d80e58dce039620e80e592721372049c9ed012727e431e405182f601460b8805182ea01465f4805197ce01465f58051903e014612b8051899e01460e180519066014610d80518422014610e805197c20146406805180a2024e0728093842e024e0d980938a9a024e079809381d2024e07680938526024e11d8093815e024e078809381de024e06e809380f6024e2148093806a024e3908093812610ca072cbf301cb2fa4072c2bf01cb0d8c072c0cd01cb038c072c0e501f72ffc07dc12b01f70e1407dc0fd01f703ec15e412b97ee04ae1e3812b878204ae395812b837a04ae168812b97ea04ae4fc812b8cee0b02094cbf702531bdc094c703025310cc094c2410253084c039c9ed0f4101465f3805197d201465f5805184ae0146419805197c201460e18051843a01461088051843601462678051903e01460ba805180e601460288129852604a6057812981ba04a63908129857e04a603d81298cee04a610b8129847604a627c8bf480a32fa4028c25700a306cc028c0510253085c094c0e5057d01ce5fe807397d601ce5f3807397d201ce12b8073838601ce10e8073842201ce10d8073899e01ce40f807397e601ce0958073825201ce213807380a201ce1498073816e01ce06e8073886601ce2b4803480a32ff4028cbe900a3095c028cbf300a305ec028c17100a306cc028c78f00a3085c028c56700a30afc028c36300a30b14028c5ed00a30144039c0e300e703f4039c073070920365f3880d97d220365f5880d84ae20361cf880d901a0e0212ec25d106f095c21b427f819a09fe063827f84fe1ba228cd08d0a331464845480d81ba0afa3f5c7eb17ed1fde36e8b86884727b4211c9f90fed0e8616181ca87072ff41c1c2f717d50b7603d82dd8cee0b7625e8bf4802f207c00bcbeb002f2fcc00bc19f002f0e8400bc423002f01ac00bcc27002f090c00bc21d002f084400bc2dd002f083400bc383002f2ffc00bc1bf002f005c406c0f308510e0e5f9838387820e0e1c28383870620361ad880d81e60e92211c19f08472fac211c81f08472fcc211c3a1084701ac211cc270847090c211c21d08470844211c2dd08470834211c7cd084706fc211c3a508470f0440643a184760e8612283a188460e8627c83a184360e8610883a18742085a3f3cbf70fcf280c2a743a197e60e8616e83a186c60e861c283a1874210a2054cbed01531f9c054c0a9106f0cd441bc6dd170d20c628488318a02085a416c107105b3074085441381a6104e20981068aff2fdc2bfc9ed0aff2d342bfc1e70e6d02a63f380a9905a02a65f380a997fa02a65f680a982ea02a65c380a98dba02a62bf80a9953202a654f80a997e602a6054881996a2203e5c8873681532ff4054cb8701532d74054cbeb0153095c054c1c301530874054c4cf0153207c054457f97fa15fe5f6857f970e15fe5ae857f8dba15fe5f5857f84ae15fe0e1857f899e15fe40f883081532f8c054c4b7015320cc054cbe1015302a42bfcbfd0aff2fdc2bfc9f90aff27b42bfcb390aff0b042bfcb5b0afd02a633b80a9903202a22bfc8330aff2f842bfcbfd0aff2fdc2bfcbe30aff2e2c2bfc4f30aff02a42bfc2c10aff0b442bfca210aff1c0c2bfc3d50aff15fc407c721101f14d4407c0af101f0a5c407c1b305250b065f182c184260b06415880e815301ec054c677015308ec054cbf5015306cc054c3c90153085c054c53501530eac054c3a7015303fc054c10f015302a4160c33905831ba41604833816220ce0d8829290630844418c21b10630874418cbfd10632fb4418cbf7106305ec418c17110632d2c418cb53106311dc418ca0310630ef4418cb1d10632fcc418c2bd106300d4418c05110630374418c0e310630a4c418c1b31063085c418c363106303f4418c3c5070920b63f3882d97da20b617f87fe905718f4415cbeb1057084c415c25710571bdc26748298e0620a637b8212904f081c2d24825902a0f6a411c03917fd20863e3882198f61f02201cbe108070104201c33d080701e4201481f97d6207e12f881d842a070a40dcabd10372b241ef481989de2fd240bccf3044920563a2881582ee1cfa407c6a70e4120361b183848fff1ffc5f6439f97d60e7e5f3839f85220e7e0e1839f83320e7e0d9839e90171bc4405c6fb1801200e3268c00867f3d8419fc33f1ec51fee72b87fb843e39523f3cbe90fcf2fb43f3c7e70ff71fec401cb5110072c74401cbfd10071814401c3070e591ffe302872c8ff71f9c3fdcbe90ff72fb43fdcbf70ff727e43fdc9ed0ff71fec3ffcbfd0fff2c743ffc3010fff2d4c3ffca910fff2a143ffc73d0fff05d419a473d97d21cf65c0873d970e1cf6104873d96b61cf61ef873d84421cf639e82128ff72fdc3fdc9ed0ff727e43fd47fd97c21ff603d87108ff72fb43fdc6050fed1cf65f4873d906a1cf639e87fb82c61fee0b587468ff32d8c3fccac117111f9e3ee87e797d21f9e5fb87e78ff21f9e5fe87e7963a1f9e5a987e787b61f9e54887e7950a1f9a3fcc7ef0ff31f743fccbf70ff327b43fcc9f90fef2fb43fbc32b0fef122c3fbc1750fef2fac3fbcbe30fef18f43fbcb810fef12fc3fbc71d0fef13cc3fbcbe10fef01ec3fbc71117cd1fc65c387f196ca)) (q (ReplayFast.packedGroup 6 0xffc26ecbf505f90fe649486e687c7012c1f1c42702010bf65f682fd97ee0bf63fb82fd97d20bf644582fd87be0bf61f182fd86560bf60ba82fd858a0bf65fe82fd860e0bf617b82fd85fa2faa1f1cbe907c718141f1cbfd07c70c041f1cb1d05810f1e81983c7946640d2099c83502650f063b583c18fca0a12117c22f0783005c1e0cacf07831b445fb43b789b2085a1d9cbe3076702bc1d9c0b107671c641d9c67517c10e56445839596a60e563e3839596460eca162cbe9058b222c162cb1d05890da621984ce86c72d441b1cc9716a90c7e5f6831f82ea0cd217ec2fd06372a7c188c70d05990bf65c382fd96ca0bf65fb82fd97d20bf65a582fd8afe0bf623b82fd93f20bf63f887da85f72b0c17dcad704410b065f482c191160b063f58b50845f2fb4117c017045f2f9c117cbf7045f0b04117c335045f1ffc117c175045f2ff4117cb81045f2b0c117c7f5045f2b5c117cb87045f03cc117c719045f2fac117c0af045f08bc17dc25705f7053417dcbe905f72e4c17dc88b058b2d4c162cb51058b2a14162c9ed058b27e439e422f838608be117829285832fb4160c01705832e04160c3ff05831fb4160cc4b05832b0c160c7f305832b5c160c7f705832fd4160cbe90583222c160c3df05831f1c160c4b705832a7c160cbf305830f24160c52f05831814160c7ef04e30c045fe422588ee2d2a0c3c88b030f0f7c410417b8cae2fca0bbca9902ef222c0bbc81b104104ce30f8734825b1a9c096c6bb042503c63b080f1830e03c63ea80f18fa603c640187c481df2084077c7c101df2f84077c043076d03965ad80e596b203961ef80e58e7e03963a280e582ee03960e982128107020c10940a99f0a02a67cd80a99f6e02a635e80a99fd602a63b180a98d8202a682580a98d8602a67f480a98d7202a67d880a99f6602a67d480a99f4e02a67cb80a9872a02a67bf80a9841e02a67bb80a986d23dd2042c1f107c50066034801980c6006618d801983b20066138831e802f006400bc0a9002f021400bc01701cb2fa4445401797da005e3fb8017866a005e3ff801782ea005e0b8801782f6005e5fe8017802e2f9a052c4bf014b1c74052cbe1014b01ec2664017814a005e5f5801784ae005e2678017833e005e5fb80178b32005e4198017815e005e078801781de005e5f0801785ba005e39080178e06005e09480178492005e160801793f2005e37380178b46005e4948017802e2fd2052cb5d170d02165f6808597c602160ba8085866a021604280a597d2222a042c6dd170d020e0f1808396360fe200cc0a9003338ec00cc88b00332fa400ccedb0033039400ccbe700332fb400ccbe3003305d400cc58900332f8400cc0ab0033054400cc07d00332fd400cc36700333ef400cc067003301bc00cc1570033370c00cc5c500333b0400ccded003339bc00cd0b1003311ac00ccf3b003342fc00cc32b00330cd400ccc5300331b7400cc2f100330bf400cc2fb00332ff400cc46900332fac00cc63900330b1400cd0970033410c00ccb8b003313cc00cd0810033029400cc01b00332fcc00cc82d00330a9c00cc2990033388c00ccea500330a1c00cc2930033066400cc1b3003308ac00cc7970033395400cc01904d1006e5fb801b934e006e501872a80333c0400cc02b003336a400cc6cd00330d2400cce1d003338dc00cce4d003338c400cce49003339a400cc68300333adc00cced100331a5400cc6a50033095400ccf6f00330cb400cc0df00331b3c00cc69b00331a6400cce6300331a0400cceb300333b3400cc69100331a7c00cc25300333db400ccf8900331d6400cc0d5003335dc00cc311003318dc00cc3450033386c00cce2d0033391400cce5f00330b8400cceaf00333b2400cc68d00331a7400cc25100333dac00ccf8500333e8400cc6bf0033033400ccbff0033030c00ccd8f00332fcc00ccf9100330d7400cc3c500333e6c00ccf7f00333f8400ccfb700333e5c00cc6bd00333ecc00ccfeb00331ae400ccfe90033089400cc0830033021400cc12d0033404400cc101003304cc00cc4630033010c00cc01b00331b0400cccf5003300641b1d04b06c70b541b1c35906c719141b1c6b71fcd089606a82259aee08960668225818608966c782258dd208961588225814208962a98225a066089600d82258032089616a8225844a0d8e23b8363983a0d8e8098816844b363c112d011044b0404112c22506c7010c67a40a597ee02965f180a5815602960ab80a58e0a029638380a586c6029612080a593f2029605283c1882611ca1b1cbf706c71eac1b1c9ed04250b165f682c582ea0b1619a82c58dba0b1603e82c597ea0b165668b8a81cb02a4072c88b01cb325c072412b97ea04ae1d5812b874e04ae19c827e81f7083c07dc6e901f7096c01a40e597d203965f680e58fee039619a80e581ca03ee3ff80fb97fa03ee07680f396ba2e1a076cbf701db2fa4076c7f701db2f9c076cbeb01db207c076c05101db095c076ca0301db070c076cb5501db1cdc076c72b01db0874076c3bd01db2e44076c9a701db0efc076c03501db0b14076cb8b01db2fd4076c0dd01db13c4076c29301db06cc076c78f01db085c076c0fd0a6903965f380e597da039619a80e582ea03965fb80e58fce03965f980e580a203965c080e595a2039656680e597ea) (q (ReplayFast.packedGroup 6 0x2ff400cc01902ef0bfc0bbc17717d1022e00b808b863e022e04583328eb706643ad408b97e6022e180808b97ee022e5f6808b81e6022e5f5808b85ee022a199cbed0667183c199430197da0c0630783018e5a0c063f8830197fa0c023f8cbe70fe30fb43f8c4af0fe3183c3f8c52f0fe30f543f8c2d10fe306f43f8c4810fe32fd43f8c80d0fe32f843f8c53d0fe320cc3f8c2c30fe303cc5f5426797d6099e133881c803300645c045eb95221fc2240c3c9090313bc297401997ce00665f68019802e006600c84818c1e1cb2211c4af090100665f680199006006600b801997e6006619180198032108e5fe842396220c065fb830187da0c0625783018a5e0c061ea83018e56108a00ccbed0033005c00cc31f0033200c00ccbf300330c8c00cc7f7003305c400cc3010033106c00cc3ed00332c4400cc4af003314dc00cc52f003317ac00cc3d500330f2400cc2d1003306f400ccbf50033203400ccbe1003320cc00cc041003314f400cc0b10033041400cc2c3003300f400c480d97c6203633b880c902f2fa440bc88b1049062636e818985e206223b1cbf70ec7410c3b1480d825a1c62372cbf30dcb12bc37247938f260a5a401c627002d1fc644587f1963a2d5a3ddc21d038513e627c87ba8fdf3ddc3f7cc571ee90d3e7b0834f869e3d8a3f5c0a30fd70a4c3f5c03d020d1c6e31e871a8fcb02c43f2c1b108b11f7602187dd8cae1f763f281008fb73a943edc7151d4d1c066d487018e02369a3eace250fab08bc71142199cae086610c8e548fa70b0c00c47c98f921f4e5a387c4897340cc25cd03504071154101c453041d06261018189831212e625c8205840a08823ddc4a90f77150c3ddc1b30f991d8e1e387788e7b35d439ec0d51aed021e02480868e433ea4390cc5b1f4d1be60f1873a81170bc4045cbe90117206c045cbfd01170c04045ca990117222c045cb1d01172054045406b843601ae035823e8c43107c310c62105a910a65f38429834e11621cdcf61073724b47b14385870a0e6e62a842887233ea41c8cfa707230e6c1c8c39117fd1bbe5f386ef833e11621e0c04b07811b362b180348c533894314c2a51c45189e5f686278c1e0caa311c3df17d1161e3798bf28ad3321c3e444898d3a12267f4848984a2122635c84899ed612267d984899efe3e5a233c41f08cf188c16a444d826e085a225c151089731040ae444982b611266128156887b1f2421ecc950f850f2e32b83cb80860f2e5f983c18836040218fc31f002d0e6621e83998886083a18fcbed063f05d418fc60f06550bf607782fd8f8e0bf62c383c08407062410140cf87b62fda045c3db16ad005e00b8be6810f0f2c0454011819e00460088087841e021e043838685b3012441140f797e603de1e280f78a6a03de41880f7810203de07b8376858b280c36642b380f61c6211bcfa9046f0e647d340f183ca03c60f380f197c603c637c80f18dde03c639980f1844203c63b080f181e208de3e282378c9a08de2448237846e0ace45282b38e6a0ace31382b38c521c6200bc017170104c66ba81318da635da00bc01702630b643ff412f97c604be04984be81db1ba4233408d8ec2088200fcec9003d01465f480518dd2014601a80518ad2083a00bc2d9002f005c028cbfd00a30144046cad7011b2e1c046c31f011b2d74046cbeb011b0ecc046cbf7011b0b14046c257011b133c046c09b011b0a4c046c381011b03d4046c08901d901465fe805185fa01465fb8051802e014616c8051863e0146028808d97d20236162808d9116023658e82b280a32ff4028cbed00a32fdc028c17100a303cc028cbeb00a3095c028c051011b2c74046c363011b27e4046405197fa01465f1805197da0142046cbeb011b2f8c046c1c3011b133c046c21b011b026c046c44d011b0234097c0a3025f1124097c44b025f04c4097c12f08671c0c219444d87021136149844d811211360d980ed889203b622682b080a303cc028c05101db1f9c076ca9f01d90bf619a82d997ce0b6616c82fd97da0bf65c082fd85fe0bf662982fd970e0bf610482fd8e420bf656b82fd95ba0bf657082fd85fa2fd2390cbf70e432fa4390c88b0e43108c3ee45559d663b32226c44d0aa91c361d085e085b32e0416c452984b614a216ccbed05b32ff416cc30105b31fdc16ccbe905b32c7416cc88b05b30d8c16ccb5305b32a4416cca8505b31bdc16cc2d90e1b0f6c5fb46f797fa1bde5ac88268da32d74368cb590da305345f546cd953e0aaa322cb1d0c8b222c5a945c580ea1c4226ec47317e908be152822f8012018200fc68d003f1a74128401797ce005e00b801f845e007e26e801f8b8a007e5c0801f97da007e56e801f95ae007e5fa801f863e007e396801f8c0a007e5fe801f97ee007e1d9801f970e007e322801f80f6007e33a801f97c2007e0d3801f807e007e00f86cd867a1b365f986cd94061b3639b86cd97221b365aa86cd96a21eea322cbf70c8b03cc322cbeb0c8b2e1c322cb5b0c8b1c64322c71d0c8b0594322c0730c8b2f84322c1a70c8b0a4c322c257058901ce5fb8073825a01ce35d80728b8b13742e2cbed0b8b2f8c2e2c175066910ce21985c58dee171612482128b132c8c5a944dd89ba2f9a2a9cb4b0aa732745aa44f1896a120226ec01709bb2e0426ecac309bb2b8426ecad709bb) (ReplayFast.packedGroup 6 0x2fd4036c0f700db040c036c8d900db2344036c52d00db2fa4036cb8700db18ec036cb9300db2e64036c1c300db133c036c36300db2d4c036c0f100db1cec036c47700db02ec036c4b700db2fcc036c3d500db041c036c10100db050c036c14500db14d4036c04900db01b409541039012040e44e891c817702ac05dc4490177046405dc4770177041c05dc0d301770e6405dc07d017503de5fe80f797d603de5ae8b8681031814040cbfd0103183c040c28b01030c9c040c3ed01032274040c0ab010312ec040c0f701032364040c8d1010314b4040cbe901032e1c040c63b01032e4c040cb990103207c040c1c301031384040c36301032d4c040c0f101031cec040c21b01030844040c12301030444040c477010312dc040cbf301030f54040c10701030404040c53501031ba4040c2d901030204081c83102070d041bb40f78c0a03de5fe80f78c1e03de14580f781ee040e44e8103970e040e5a8810397221cda07bc4bb01ef0fb407bc5c501ef2f8407bcbf701ef181407bcbfd01ef183c07bc28b01ef0c9c07bc89d01ef02ac07bc47701ef280c07bc10701ef040407bcbf301ef010c07bc00d01ef012407bc55f01ef040c07bc4b701ef07e407bc3d901ef2ce407bc14d01ef08e407bcb8701ef0b0407bc63b01ef2d7407bc0c701ef034c07bc1c301ef138407bc52701ef086c07bc21101ef2ffc07bc3c501ef03dc202c535080b101426fc54d1061040e5f9810387da040e26f8103800e040e1c6810395aa040e5a98103842a040e11f810397ea040e58e81038436040e10e81038792040e5f48103842e040e12b8103818e040e08187ac8abf08245c344df829a137e5a984df877a137e58e84df9632137e15e84df8442137e152855e8977181425dcbfd09772fac25dcb5d170d0a2e3b6828a8957195c393449f887e127e22286e8863f20b418fc107063f282c239430180fa112a145c017051718ec5c34249896e092213ac29304eb0b0c1214249859a07665fb81d98ed21caa0b8c19d01b709641454017802e2e02052c4df0033087411f40178032005e5f68017802e029605280db95ba036e56780db8c1e036e57080db97ea036e5fb80db89e2036e25880db97e6036e24380db94061caa052cbed014b0064052c017014b029406dcbf701b712c406dc3ed01b7183c06dc48701b7280c38940d98956036624f83a4814b0064052c31f014b005c052cbf3014b193c052c333014b2f9c052cbe3014b2fb4052c171014b106c052c04b014b12ec052c19f014b0834052c301014b2b34052cad1014b0a6c052cbf5014b029406cc24301b3107406cc40301b3016c06cc0af01b3041406cc6ef01b30a4c06cc03d01b30a9c06cc00f01b3156c06cc2c301b32fa406cc1f301b3076406cc12d01b309d406cc24901b31b6406cc0db01b1193e3138016803300645c043b78a620ede29983b7892e0eda2b4c1b30a270664227448d89b6085a10ac215091b066412240f197ee03c639d80f1994a1cda00cc01901e30c7c078cbed01e3005c078c7f101e3183c078c0f10e590bee2b487c6835f2ff40d7c55d035f09642f940f197ce03c65f680f1959e03c657080f195ae03c656180f18c1e03c65fb80f1906e03c665280f1877e03c64d180f1936e03c624380f18e6e03c629980f1896e03c625180f1895e03c641c80f197fa03c617b80f185fe03c622780f18a2603c65f580f197d203c611c80f187be03c617d80f1835e03c624680f1897e03c60788802891b0ecc246cbe1091b0674246c58508b106be5f181af900206be3f481af8e3206be38e81af904e06be23681af891a06be32781af929206be39881af8e6606be0d7883b965a084a41ccae110732fb441cc60f1073121c41cca271073200c41ccbe110730ecc41cc585107306c422c483797ee20de501872a904f1c64413c1650e39200e5f188038cea200e25f88038e32200e0f8812c8fe300643f8c31f0fe3200c3f8c0170fe30ccc3f8c7e70fe1209610f81328fe32fb43f8c3230fe32fdc3f8c3ed0fe31fc4412cbe1104b2094413ca030e55209629e8825934e20961df8825890e20965fa88258b86209629988258946209603c8825826e209625e88258336085a411c71910471c74411c165104707c426047f18fe22f9a40ec5c3103b14cc40ec4a308991fc65f687f186461fc61f687f197c61fc65fb87f197da1fc625f87f1903a1fc65fa87f18fe2208e5fe882385ee208e5f588238dfe208e37a88238982208e3958823877e208e24388238a66208e251882389fe208e227882383a2208e0cc882380c6208e11d8823883a208e05782928fe30fb43f8c7f1104703cc5f547f197c61fc640e87f197ea1fc63f8882397ee208e6528823877e208e24388238e6e208e1e688238b86208e51388238e1e208e096841c903b12fc40ecbf7103b269c40ec73b103b06f440ec1f110191fc65fb87f194061caa22ac0790e2100665f68019802e006600c8455970211565f9845595ba115656784558c1e1156570845597ea11562578455879214ba00cc0191701114e2018bf482ef1ddc0bbc933051900665f38019802e006600c833281f72fa407dc13501f709fc07dc21701f7096401a408b97d2022e22a808b88a603ea00ccbf30033005c00cc31f00330c0400ccacd00332fd400ccbed0033100c00cc08b0033))))) (q (q (q (ReplayFast.packedGroup 6 0x19aa036c28b00db01b4040c0d101032274040c60d010313b4040c08104172a7c105c2cd04172fcc105c3c904172b745fa408195ae02063068081866e0206241808181560206040820b97d2082e10582258b5e089614282258f8e089656183de8417120c105c477041703bc105cac307bd0206241808181560206040820b88ee082e2d7820b850a082e3e380f7817603de56181888103041c040c10101030a64040c043010302043df40d180da034614580d1913a034605580d189fa03462e280d197c2034606880f7953203de07b820b83fa082e112864a81ef02ac07bc06d01ef034407bc28b01ef183407bc33701ef03dc105ca990417204c105c4fd04171714105cbe1041709c4105c18717d103de05d80f7840e03de10580f7841203de55f80f78b6203da138c28b04e301b4138c0d104e32274138ca9904e313f4138c5c504e309c45f042238176088e55e818881a301b4068c0ab01a30344095c7b1025713f4095c38d02572b54095c12b044708fc111cbf504470b2c111c44702b904ae003812b8f6204ae05d812b8c1a04ae27e812b96fa04ae1c6812b95aa04ae23c812b847e04ae5fa812b833204ae223812b889604ae3a5812b844604ae10b812b8b8604ae1e4812b87a204ae5f9812b97ee04ae501871281a301b4068c7b101a302ec068c60d01a313f4068c28b01a32274068c0ab01a30344095c40902570bdc095cbeb025704ac160ca9f058314e4160c2cd05832fcc160c5e30583141c160c4ff058320b4160c3c905832fd4160cac105810bae0cc829285832a7c160cbf3058312dc160cbe905830f7c160c3d9058308e4160c82f0583085c160c74105831524160c1b30583035c160c0c505831734160c547058310fc107412b815604ae145812b913a04ae036812b89fa04ae2e2812b97c204ae3d8812b81a204ae17b812b8c1a04ae204812b97d204ae3d8812b817604ae0fc812b87be04ae09582c18f8608960218225879608961128100825706d4095c761025710d4095c589044103463d880d18176034630680d189fa034605580d197fa034609580d1953e034629c80d1859a03465f980d180e2034603b80d1905a03461e980d180a6034617580d197d2034658e80d1858203461ef80d187b203463a280d18e7e034606882f5905e0bd65ff82f597d60bd603382f5843608fa175c0cd05d72ffc175c06705d708fc175c02d05d7127c0ae412b8f6204ae05d812b89fa04ae2e2812b97c204ae138812a8583081c160c20905d504ae5fe812b97d204ae58e812b8dee04ae5ab812b87be04aa138c0ab04e109d6374831e84e31ec4138c2f104e302ec138c1f904e30624138c27104eb11dc13acb4b04eb0f2c13ac43504eb06d43e14271820e09c60808271853209c6021827181021f0a0fccb7d03f3082c0fccac101ef1d2c07bcbf501ef111c1804081836a0a4a036c28b00db2274036c0ab00db01b4040ca9901032b3c040cad1010319c4040c5c5010306d4040cbe10103192c040c3cb0103010c040c101010311dc5a5406d851601b6055806d87da01b60368081810203de56180f795ae03de56e80f797ea03de07b81f9881207e65f481f987be07e618d81f9901207e644e81f985fa07e607781f988ee117a07bc80901ef0cdc07bc0bb01ef227407bcbfd01ef03dc0fcc2f103f305340fccbe903f30a4c0fcc3df03f306d40fcc2fb03f30c443e3414587920b32040c06d01030cdc040c0bb01030fb4040c28b01032274040c0ab010302040a2c2f5028b0bc40a2c2f7028b09d40a2c199028b06cc0a2c14503f30cdc0fcc2f103f32fa40fcc2f703f32ff40fccb1d03f322740fccb57049105165f4814597fa051658e81458dee05161f6814588ee05160838145820205160068145825605161ef814583f205161c6814595aa05165a98145847e05165fa81458586051610e8145843605161c08145842e05162c281458b8605161e7867e82572fa4095cbfd02572c74095c81717ed02ee183827081030fb4040c5c501032f84040c06d01030cdc040c28b01032274040c0ab0103020405dc40901770c0c05dc305017702ec095c12b028b0f2c0a2c103028b001c0a2c1f9028b0e340a2cad5028b07ec0a2c23b028b2fd40a2c199028b113c0a2c533028b0f240a2c3d10e4d040e5f5810397d2040e5c381038412040e1ef8103811a040e59d810382060f62046c3df011b2d5c046c7c3011b2c8c046412b913a04ae095814583f22d2a095cbeb02572274088cbe902230fb4088c0ab02232e1c088c20102232d2c088c20902230884088ca9f022314e4088c2cd02230f7c088c239022320bc088cbf30223143c088c3d30223113c088c741022320b4088c1b302230344088c3e1047502ee5f480bb97d602ee05580bb88ee02ee08080bb808602ee08880bb817604ae5c3812b968a04ae59f812b841204ae1ef812b8f8604ae39f812b836a04ae38a829282230fb4088c00702230e34088cad5022308ec088cbf502230664088c44f022314cc088c3c902232fcc088ca0317ed02ee5f480bb97d602ee5c380bb817604461048111967204461ec811187be040e417873e81772e1c05dcb530177082405dcb230ad902065f5808197fa02065ae8b8680db0fb4036c28b00db2274036c0ab00db0c9c036c60f00db1814036cbfd00db0204036cadd00db) (ReplayFast.packedGroup 6 0xcb61b0832d87361a3a189c057042d0a0e258852e84c7098c141c71517d500560158015865a005671d8015802a0a0e7118283988e389203fc04f00ff01fc141cdc305073704141c28306250e6e7de839b8e423efa1cad011072b404c1caca0b17ed0dde841837787da4202015c02b068f38441a3c1b51c25013e67a804f809e0d1e5f983478cc233ca027ccf5009f013c67940159c6a0052189c6af06250cfe712833f8f32388a10cc33f04330e6c5f941a98a9206a2102c7fb040b08645f5411b9142046e08d82058f8208161028b5286832c7428d429587be0e5213fc25b052903ee07d827f84fe0d0608782b684bb0e0412ec44b04b90c6e7b0831b868e3d8a0ddc1bb08a104d609a821686230f7c17d42e985d22faa182c44f17f90c0e43682fb845e0af2152c27d0549055e1ea872a804b0544012c02502ad0a962a182a584f20a9631d82a588420a9614982a597d60a965ae81ae852b030c01a409182020246085809181220a5601e820e841717cc5fe41a98352082e25687cc817302e422c41fd83321dd2040c2a50f8d01b61d4806d98aa0eaa01bc03700db01b4040c08103fb2b440fecacf03fb19c40fec28b03fb17140fec1b503fb2f840fec20b03fb0d0c1954081810207f603681fd806e07f619581fd866e07f605d81fd913607f6404891c810301b4040c081066d07e6031822882570664081c5c302071134299408d8a66023627f81d0810300dc040cbf701030a54040c4f3010301b4040ca0901030bec040cbf7010300dc040ca0901030a54040c6270103226c040c081011b2ff4046c2f7011b0bfc046c0bb011b00dc046c0ab011b13cc046c06d011b0924046c5c5011b2f84046c653011b2fa4046c103011b07e4046c12b0119040e329810397d6040e5f48103820607f60fe830396ae0c0e5c383038f860c0e592830396ca0c0e43583038c561bb2180c5330603316429b4295806e0a56036829584160a565fb829594120a56279829584922d2a040c4f3010301b4040c0370103020414a42fd895e120217dc4b105970764297408197ee0206504808184160206242808184920206165808181020bee5f982fb895e0faa165cbf705972824165c2cb05f72fa417dcb1d16ad0b2e36e8b86852b00dc14ac4f3052b01b414ac20b052b2fdc14aca09052b09245a5420b913e0caa088cda902231c146d3406d806e01b6306806d8c1e01b6302806d97fa01b60368111806e044644f8111911a044619a811197d2044636e8b8680db2fdc036ca0900db1cdc036c3f300db2e445c3403780da00de1458037815600de0368037806e0446276811185960446088820b84160a5625882958a5e0a561e0829597e60a561df871284170e5c5fb4111852a04465678111852a04461658111806e0446105811180da0446055811189da044656e811197ea0446278811182220bee5f982fb96962a7a14ac037052b01b414ac19f052b0b2c14ac20b052b02ac14ac435052b0cdc14ac4ed052b067c14ac243052b09c414acbf5052b02ec14ac0ab052b2df414acad5052b0e8414acbeb052b0bd414ac743052b0a5417dc2010f6d0bd638a82928597183401b42c197d60b061fb87428517067c338403780da00de0558037851600de01b82c1959e0b0657082c195ba0b065fa82c182220b0616082cb89620b2e29782cb87a21c4a160c0ab058301b4160c28b058300dc160cacf05832b74160cbf505830444160cae1058313c4160cbf30583082c160cb4b153d04461cb8bf6806f0a2c01bc337006f01b401bc0ab006f067c01bc671006f2e1c01bc4f3006f178401bc70d006f08ec01bc069006f2fac01bc06f006f019c01bcb5d006f2ff401bc305006f0a5401bc111006f12c401bc52f006f14dc01bc077006f2ffc01bc0370583042c160c00f04190a560558295872e2fda088c28b02230cdc088c0ab022301b4088c19f02232e1c088c4f302231c34088cbeb02232d74088cbfd02230c14088c23b02230e34088c5e1022301a4088c6dd022302ec088c20b02210a2e105828b80da0a2e055828b8c1e0a2e302828b97ee0a2e5fe828b872e0a2e145829597d20a5658e8b50851701b4145c0ab05170b04145cacf05172fdc145c39705171814145cbfd05172b74145cbf50517183c145cae105170a2c14ac327052b082c14ac2cb052b2e1c14ac63b052b2d7414ac3f5052b2d4414acbeb052b12dc14ac3bd052b2c7414acb91052b095c14ac739052b0a5417ac2bd05eb070c17ac3d105eb06a417ac1c105eb04dc29a42cb970e0b2e1fa82cb96a20b2e31d82cb96ba0b2e25b82cb877a0b2e58e82cb97220b2e5f582cb8e720b2e12b82cb87a20b2e15e82cb806a0b2e0e182cb8a6a0b2e33182cb826e0b2e2a681c085830a2c160c3270583082c160c06d058302ac160c19f05832e1c160c4f30583183c160c605058318ec160c23b05832fdc160cbfd058301f4160c39705832d74160cbf505832d44160cbeb05832c74160cb9105832fa4160c7390583095c160c9a705831384160cbf305830464160c12307c50a160ca877484e3067c335422581fe0af2105c28b113903de56b80f7958603de07b862281a30bec068c7c701a32fcc068c4b7090102065fb80818a8202063958081877e02061dd8081934e020624380818b9a02065fa8081894602062b580818332)) (q (ReplayFast.packedGroup 6 0x7145a946b78be21ade62785f68d17167c10b43fd94460ff232dc6770e3106860d08be08c4b0864312c62517e917b654f85ed97e617b61ea872a8b7302bc2dcc0ab0e3115f6315857d8a5e15f62e38b8088cb2fb4232c8cb0ea5118e54f8463913a2d2a20cc63b170d10565f68415913e0dea203cbfd080f0c1c1bf43e597da0f96442836b91b21d4a1a5cea50697098c753431197fa0c461bf831198e217b20f5cbe903d7095c39341d783ae14ba01dc03b03d70f943a041d798e214d20e4c3bd039315f45a841bb9f1e06ee3f7868a835f14445ff419d95ba2e1207dc1650cb502f61b680bd8a8e02f67f480a18d7202861b580a187363eb204fcb1b013f27cc5a8409d8f022fa2032c4ef0a5d017e722805f9c8e017e71d805f839e16c201dc73f007707ac3a04023822a008e08783888027004c5f34021880e008604f820a8027004c010cbe900432ff4010c55d00430bfc010c60f00432b5c010cac300430084011c54500471064011c5910047128c011c497004700ec011c311004500ee5fe803b85fe00ee307803b8e2a00ee12c803b835e00ee10b803b8c7600ee2c98b868047183c011cbfd00471574011c591004712bc011cbf30047195c011c4b1004712dc011c76b00470bfc011c7c900471f0c011c9070e5900865f4802197fa00862ae802185fe0086567802195c2008656e802197ea008638a80218042008e04580238c1e008e078802388462fca010cbe900432ff4010c2ff0043183c010c4c3004318ec010c021004716545c3402197d200865fe80218aba00863748021806a008612d802184b200861078021880e008620a8021894600862a1859080272fa4009cbfd00271574009c2ff0027183c009cadd00272fd4009cae100272f84009c1bb002702c4009c021002717bc009c4070027130c009c5110027143c009c25900270674009c1c9002702f4009c2bd0027031c009c0cd00271ba4009c05f0027016c009c09d002702b4009c023002700ec009cbff00270194009402197c20086058802195c2008656e802197ea00860dd802197d200865fe80218aba008617f80218c1e00862318021835e00861c480218416008615e8021806a008628880218a1e00860ce802183ae008602f802180b6008606380218046008601d802197fe00860328021804202861a580a18dd2028607d80a18142004a231cadd08c72fd4231c6e508c72fa4231c55d08c70bfc231c71508c702f4231c08b01e102f631d80bd8e2a02f656e80bd97ea02f62a280bd869602f620c80bd817a118e2dc8b86849f1d7c127cfb5049f1af4127cfeb049f3ec4127c6b9049f3fa4127c463049f3eb4127c6b7049f3f9c127c24f08cb11943b1d04320951bde37b8536813b02743b1c0a70985077e0ef8bfe8e970d1427e41bb894606ee2a181ba8e6705d438e47278dd200d21a6cc3b0dd906ee1a681ba83ab075410b455f9cae157e3e88e548aab1a942aac3550aab3c0c2aac6910aab1f6c2aa45479fd6151e23185478a8e157a390c6b104251c6e13082928e2b2f245fb471393da1c4e4fc82128e1b203c5c3470594062fda37bcbe90def13fc37bc44f0def070437bc25905791b665f186d9825a1c6a1a7c175006d08661a7821984322f82361c4630d87093c2afd04b0abd0a0e30782828cc3269c33046c185fe1b065db8bfc844732c411146b3a12e1ace23082688d5f0184711468f85e20cda33fc541170119862748bf48c9f02bc327c1b508b1191e54f8647941e2d2a321c8cb0c872344321cbe90c8715745fe44e589ca190e251852e8c8302bc320c1b50525136631f84d9892e136625184d9842e136622784d989b214ca02acbe900ab096402ac29300ab015415e463f8a6218fe297863f89ca113a095c23f025706cc095462b87da14ba1f5c05b07d511b6236862b97c618ae0968718889b2fdc226c71d089b209c2264623889e1e7a2f9c4b70be716145a5439597da0e5644e837a86ef0c1c1bbc2ff0ea502e65f380b9836202e21acc39506b30ddc3b1434786ee0d1e1ca877881530e54054c3770151093e1ca8358809f0d1c027c04f049d169e1a385a7809e190206fc34701bf013c2d34015802a037a2f1c0150c7d02d602780b48adf013c3594471809e11c2237c04f0add09b6027826c8693013c237431d868e0c72140c04f050101fe03f83488b8b013c357413f868e04fe027813e88c70e54231446586ee11922d8c3470c8d157e1bb86c08a8f0e54361424d809e09361a3824c89fb0d1c70d44f3868e3872015c02b1c6d02e605c8be689db280c2394189817606261ef818983122fa226fc89d0c95133627784cd80fa133611f84cd897a13360cc84bb903a14ba215c42b17ed12b656784ad95a208ea255c0af08b11136395844d837a113639d844d93f21e32224c37b08932474224c0bb0f6110265f484098ac2102608782bc87bb0f745f4406997e601a649184aa804f08ec013c243004f009c034c06917fd10165f184058c7a1d1a1fbc0790999014e02982d882db2f840b6ca2102db289c0b6c62b02db190c0b6c5b302db1bb40b6c93102db05b40f143f597fa0fd658e874887e32c141f8c29706010fae09b83f087c312645f943d1889e0c021e0c07b078319f411d43a9934e0ea63cd81268743164c10b436197da0d860ba876c85eb0bd45f3432d8d6e) (ReplayFast.packedGroup 6 0x1be61fe837e88eb11d45fb454780ae151e02c81c288eb2f0437c437981460de21a3c857068f3e241a3cf85068f3e841a3cfb5068f1af41a3c001068f151c1a3c34708eb3fa423ac7c108e921ae0cf83a486e72fb41b9c60f06e521a612b886797ce219e055829288c7280c23148658a2e1d32364c257050d025e04b82bc8d5f2fdc357d0430d5f0f1c05e463f8d5e3892312c6010c7d02f642b80bc8bc701f411f455f833e19ca279cbdd12390cb6364832c870b01fc1c2cded070b0c6c1c2c219070b215c1c2ce31070b39241c2ce63070b1a041c2ceb3070b3b341c2c691070b15bc1c2c637070b1d2c1c2ce2d070b39141c2ce5f070b0b841c2ceaf070b3b241c2c68d070b0d4c1c2c253070b3db41c2cbeb070b3c0c1c2c78b070b1a741c2c0b5070b09441c2c27b070b3dac1c2c5b1070b3e141c2c687070b3e6c1c2c2db070b3edc1c2c309070b00041c2c317070b0cc41c2cf97017b3ecc05e434b97d60d2e130811997d6046608c84ce839f0e145f94015805600562f18015839e00565f58015802a0d2e2af8e6e839f00ac0e7c7fb0bc500ae03f802b8056073e71881cf8696073e5f481cf89e6073e0e78e3a869701fc1a5c02b069738c42df431b86962f9a10cc62504332fcc10cc21906370c6c5fa45e39cce178a41ac83510f513de27b8bec837308ec0dcc23f0373015c081407980f206e203fc07f1bd90d9e2b783678c6e0d9e19083679b820d9e3c580b486370d9c18dc31b17c1218673188619cca218672b88619c8a21863ec88618c5238b242fc4b710bf2a64240453d820614f2393ca030e4d2176057822890b7079c1094859a06621661fe90348e0f1c1c5f542e385c621663fd8e5e87072d941c1cb5b0705138e0cc84e38366138e10b84e3889e138e24b853689af135c271c4e3042d215e7f18857877e3f8242ac3bd1699214e0da87c690a315045c0484f877e0a0a175c25f05d52136409884b91062472095c3bf025713bc095c12b09791e3633b878c8e732fdc39ccbc90e710c3e443830e87f7105c1fdc44307f508265c0820984122e1a3cccbed0f331d4c3ccc4650f33234c15e46b98a961e62214cbe7085302c421444759efe11d635c84759f3a3ec20c2c18508e921265e98b80908b2fb4422c38b108b1cb4422cbe9108b0bdc422c84517f9211e4d7872a908b2ef41a047ab97ee1eae5de87aa9087280c5f94841979221065048b4a907f01ec41fc67d08f120f65f5883d88660b9241dc3c117e916265428588907301ec12348379012177a419ca9916a520be2758300903b11545fa478196a6198643187c688ef198424341c9820e072601a81c988ee072206bc6e901af1e0406b4053905a014e0298100861f2c74187cbbf16a10c1e1878307860e20765f4881d91d62ff240bcbeb102f2ff440bc597102f17f4407c81f041520065d087368fe303043f8c86317d11fbe01f81008fd705d41be47518a822d4a1a2c3250ea108be1928752844b0fac11241db9026076e32581db9532076e3bb81db845e20820eac1db03a9002e76d800b80fe002e718800b8056002e724800b9cd2002e341800b9d6e002e768800b8d2a002e352800b802a002e367800b8d36002e12a800b80160d167b783458b8a0d1631b83458e960d1671683459c8a0d1673283458d020d1675983459d9a0d1634883458d3e0d1612983459eda0d167c483458eb20d1605a834584f60d162d883458c920d1617083459d5e0d1676483458d1a0d1634e834584a20d167b583459f0a0d167d083458d7e0d123b3cbd3170910964438424877f0efc3b3467380fa12f208fc04b020901b65fa806d823e01b60a0806c8cdb19b433947e98b2a2ff231fc63f0fd3113c3f4cc5d0a6d1f765fb87dd979e153e2a78bf6829f01ec0a747db91962fa23ebcbf70faf1cac3ebc66105951f465e9837a829f053c38c47c985da1f2609e84ce815b070c056c0ad05d91f067c887c18fde3e3a3cfc81b17d10b06117843c83ef2fac0fbc1f705832d8c1604665833e12f216fcbeb05bf2d94332415b82b60b7e16f823e8f37095c267477187821dc633b877183622f822cec5950b3b16743b843ab81fa0eae02e821681af083c06bc6e901af035c04e40a7814e0eaa3ccc4170f3302dc3ccc44107f51e3e3d2873e8f1b13ec5fa4781818a0272246c0430f7d0e862f783a18be20e862b383a087ab26bc1eac60507ab0f54246c44f091b14c4246c301091b126424643b187622f8a015c02b1c9d13ce0158e4c80ff01fc2794303944a0c0e5148c0080e71a9c03940c1877a0c0a008c0c100211de607a878e8eeb17fc1e8405580aa2f9a1dbc4e5076d1dbe0cf8be68ed31fac5f3476391b21f5a1dcc3b917cd0a161428be683fb07f45f3417182e22f9a32fc65f0fb91d6e3ad8be6876702ac1d9438f871e2f9a1e5c653079513d64198be685bb19d416e4343913e0d0a0d4c4f503511d7e0da876e88cf119c5f043d189d60f42393cbc91695049e4d3812797e6049e257812689fb18ec5c54489959a2e020ddcf9703773e640ddc1bb1f210d162e283458c6e0d161a2848989fa12265f484899db6122639e84898d22122605a84898d3e122613d848984a6122618e848980be12267b684899cbe12267c1848985c212267cd84899d5e12267db84899d92122635e84898d1a12262448546838b))) (q (q (ReplayFast.packedGroup 6 0xaee30282bb97ee0aee82182bb88d60aee2fa82bba17e0aee85882bb8c720aee35982bb827e0aee5f382bb97da0aee1ca82bb90120aee50182bb9f220aee5f982bb830a0aee5f582bb913a0aee79c82bba12e0aee6c782bb815e0aee28b82bb91960aee5f482bb8e7a0aee38082bb8d9e0aee15d833984fe0ce6361833982ce0ce608883398dae0ce620f833997c20ce614083398d4e0ce618e833980be0ce6760833983fa0ce66e1833981be0ce619c84439c76110e0cf8443823e110e0258443896a110e4338443853a083219ccbeb06731c0419cc6cf067301fc19cc8cb06733b6c19cce6f06733c0419cce490673399419cc6810673192419cc87d06730b8419ccecd0673224419cc69106733b2419cc69f06731a3419cc25306731a7419cc8790673094419cc88f06732e0419ccf8506733c0419cce6f06732fac19cc70106731b3c19cc07f0673392419cc87f06731a0c19cc87b06733b4419cc69506731a9419cc255067321dc19ccf8906733e7c19cc68506731a6c19cc69906731d7419cc3ed06731e2419cc00706732b5419cc38d067302a419ccbf506730ce4221c44310e70f241d347899cde1af67cd86bd9f6e1af61b686bd9e021af65f586bd8e021af636786bd80fe1af672486bd90fe1af634186bd90f61af634286bd8d361af634c86bd9da21af634a86bd8d4a1af612a86bd90ee1af63ae86bd80021af65c386bd84121af645586bd8c521af672b826c86db1af41b6c36d0f130e6c7d846d7865a1b5e1f688488d871c4c361cb65170d031636b80c5818a1b0e3c486c391c20d1a136cf9b04db3c04136cbeb04db1c04136c6cf04db38b4136ce4504db397c136c2e104db2244136cec904db09b4361c27b0d8716c4361c6870d870b6c361c6890d871a74361c2510d87223c361c02b0d871a0c361c87b0d871a14361c8710d873924361ce630d871a04361c87d0d873b4c361c6a90d871a64361cecf0d871a5c361c6a50d870954361c8770d871d74361c3090d87013c361c3170d870444361c8e101790cb60d88074827f2ff409fc8e7027f181409fcbed027f17f409fcbf7027f23a442440a1879202862778534809f21cc027c04f014304fc050cf9901433ecc050c0a1065b0cb4361c8750d87220436143fb9f120fee7c283fb9f420fea474c60511d32fb4474c60111d331c4474c3ed11d323a4475c4b711d714d4475c3bf0e5523a644e8b4a91cf2ff4473c8e711d318145f648e797ee239e47388e9902623a61ca88e991be2f9a473c5fd17f909fe13f8be891cb27bc3d048e397221842397c0170e5f18ec5c543fb97ea0fee1fd80a88e532fb4394c0170e530d3c27e4519935e1caa1c8cbf507233efc1c8c391068d12e65f384b98cfe1bba054cfbf01531afc054c519015309a4054cbf5015312e405445d38e5e174e63e8728848340cc120d03504832164120c5d90483174c120c2410115238625c88e184822162380c56f0e01237e19488df806e2122188c52d17f905960b2831182d21d52161cbfd05870984161c2c30623080c18848bf8d0e22fe45f80bc91bb059c20f41198a2e0466193874c81cf2fac073c30d01cf133c073c11901cf048c02840a981ce02a6054821691b7221c2324047808e046245fc8bf062d1eee2cd87ba91ab05d43a948d38ade234e31b88d38d9e234e71688d39c8a234e72f88d38c92234e72b88d38b62234e45c88d384f6234e6d480b488bb23b422ec2d308bb1174477474997fa1d260f18748919f0e1413448cd90b623360eb88cd877e1ce2464cadd0ecd1d265fe87498a461d263a488c996b623265958212918f14dc462c3ed1091230e3838212918312e4460c00310b122fe16d83088e0318dc380c3210e03370c380c701016922de5c388b790b61cda261c3fd0985226644c8bec916b2d6c5c5470796b62e1a11bcbed046f2f141f240e79f7e039e5fa80e781ce08de11b87078a321c1a3e8c7d117d910e65f68439977210e200fc891003f007c44748b385ce22ce03184ce8e0f0d1c13441bb8ace082a05ec331017b3e7405ec1bb017b3edc05ec00101790176383821280b7016c02ec05d03851f6672f87d98c921f6672b87d99caa1f662d887d98fb218a2454c69111531a4c454cedb11533b24454c5bf11532244454c5b11153192417048a784a621e2452ce57114b1edc72a48a397920ffa44cc80911332fb444ccbcb06f5225e1708890912b2ee444acb5d170d224e10588938ab2085a42bc251111d1f2e1d187cb842e1f2e26d823e80eb01d411d474b86021d2e29b874b97e61d2e24b864686370f7c3e5421995322102005c85700170c6c005cded0017086400541bb843206ea367cded0e95093e42b824e86b3215c1ac40a990ae02a2027c31b009f37b4027c219009d169e18d85a79bda169a06fcded01bd0d266f68348850337b4140427b9bda09ea355c2190d5504fe18d813f9bda04fa198c2190661093618d824d9bda093234cc2190d310b6e18d82da802b0054367c31b0d9d1a1618d8685802a1a12448c31b1d5d223e10c8f6a9103215c7f3402b8056399a03fc07f1c6521fe0158e6890fb0c6c759487b86363ada43cc2191ed921de10c8f6e90eb215c7f4487390ae3faa438c07f1c611c1e6d487078f161c1a42dc1ef10b521be39d886f837a21be0f782128f83190c3e0c3a317d5) (ReplayFast.packedGroup 6 0x2d40e4c82d0393219c0e4ce3b039309ec0e4c1b3039339240e4c31d0393017c0e4c7970393398c0e4c2e3039321f40e4cecd03931a5c0e4c8a903931a940e4c69f039309540e4c253039321dc0e4c87903931d740e4cf8903933e7c0e4c13103930c340e4c2ad03930a9c0e4c46903933b6c0e4ce23039318e40e4c2690393410c1c24131838604c609882e882a32fb40a8c89d02a3011c0a8cbb302a30bac0a8cbe702a3033c0a8c26f02a30b3c0a8cbe902a314b40a8c6c902a3219c0a8cbed02a322740a8c26f02a32fa40a8c2cf02a30c1c0a8c0af02a314b40a8c1c902a3034c0a8c43902a32e1c0a8c63b02a3070c0a8c2e902a302240a8c22b02a1047608e86d584360bb2342ca9f0d0b280c5ab40cf8c1a033e30480cf808e033e5d980cf85d6033e2de80cf819e17663648be6819f2fb4067c89d019f2fa4067c8d9019f2c74067c7e3019f0c3c067c5fd019d173e2bc85cf82720bb22d0c7d5119d167e3dc8b52883f2fdc20fc71310310ce65f3833983660ce62a4845885d72fac175c04705d72d74175c2eb067318345c342eb808e0bae5f582eb97da0bae44e84f685770bac5f3405197ce01465f4805184ae014618680518d92014601a8051857a014613f80518a8a014633180518b420142023cbfd008f011c15dc60517d9011e0238bf6827f0e8c09fc13f042d05de548817795aa05da09fc59f038501d60d88074808f0aec023ca03008f2fcc023c1ad008f2ff4023c5fd008f31c4023c605008f181c023c13f008f2f9c023c89d008f02bc023c41f008f204c023c809008f2014023c811008f39bc023c443008f2fd4023cfbd008f2124023cb87008f1b5c023c3ed008f18ec023cbe1008f0d54023ce3b008f011c19ccdc306731a9c19cc75306731b0c19cc86f0673145c19cc81f06730efc19cc1d70673129419cc49906730e8c19cc7cb0673050c173404797fa011e2fe804795aa011e30380478412011e314804797c2011e5c380478c76011e09f804788d6011e2fa8047a17e011e3008047a162011e31c80478d66011e50180479f22011e0d68047a086011e30280479e72011e19c80478b12011e1ef80478442011e3b080478b9e011e760804686ab280c1aacbf306ab06141aac39706ab067c1aac11f06ab12d41aac04b06ab17841aac17306ab05bc1aac67b06ab14d41aac20d06ab08441aac3c506ab003c5ff40479e06011e5fe80478c0e011e09f80478ff6011e01580478d06011e43d804790e2011e3c580478b8a011e31b80478d9e011e71680479c96011e73180478d02011e43e80479da6011e34280479b1e011e233804788e2011e13d80478b62011e72380479cbe011e17080479122011e76780478d2e011e1ab80478d32011e76480478d26011e1aa804784aa011e43b80478eba011e5f080478ec2011e343804785b6011e344804786a6011e129804790f2011e7c480479f3e011e34e804784a2011e44780479f0a011e06280478b4e011e02385d9862e176676c85d9817a176612b85d9861a176642c85d9904a070a2e7c6c30b9f22ec099433997fa0ce63038339827e0ce63fd83398bfa0ce656a833984120ce631483398f160ce65c3833988d60ce62fa8339a17e0ce63008339a1620ce631c83398d660ce650183399f220ce60d68339a0860ce630283399e720ce66c78339815e0ce65f483399db60ce639e83399d820ce62cc83399c760ce619c85cf91621d4a221c4ef088719cc221c07d08871eb4221c1b3088706643e5441f913a0dea098c089026308ac0a840c59aea03166bb80c58262031636a80c485ab095c16ac30d05ab0b5443342bb8576107e5fe841f8c0e107e2fe841f9026107e638841f913a107e200841f9092107e1f6841f8a6a107e1df872a85ab08b40e140479e06011e00a80478056011e341804790f6011e76880478d52011e34c80478b8a011e31b80478d9e011e03f80479c92011e73180478d02011e43e80479d9a011e34b80478d4a011e12a804790ee011e3ae80479c5a011e72280479cbe011e17080479122011e76480478d26011e34f804784a6011e43c80479f12011e7cf80478d1a011e34e804784a2011e44780479f0a011e7cd80479f6e011e000804786da011e1c280478672011e0278047a066011e0cb804785aa011e2ec80478b9e011e02388e086733c0c19cc015067300ac19cc683067321ec19cced106731aa419cc6990673171419cc63706731b3c19cc07f0673392419cce6306731a0419cc87d06733b3419cc69706731a9419cc255067321dc19cc69106731a7c19cc253067321e419ccf8906731d6419cce2d0673391419cce5f06730b8419cc89106733b2419cc68d06731a7419cc2510673223c19ccf8506733e8419ccf9b06733edc19cc00106730db419cc3850673013c19cc8dd10b10aee5fe82bb8c0e0aee30282bb913a0dea0b4cac90519059e1f68167800e059e56a8167871a059e5fa8167847e059e3d683a2827f2fac09fcbfd027f239c09fc5fd027f181409fcc71027f2fb409fcbf7027f227409fc13f02cf280c0b3cbf302cf0e540b3c2bb02cf12dc0b3c7af02cf1e940b3c0a102cf1b0c0b3cbf502cf05a40b3c16706732e1c19cc7f906730f6419cc735067322ac3a942bb97fa0aee30282bb97da0aee44e82bb8ea60aee5fe82bb91ce0aee30082bb8bfa)) (q (ReplayFast.packedGroup 6 0x1ad43d0436797ce0d9e0d8836785260d9e12b836797d60d9e5ae8b8685e70774179c60517f9077602381dd83ba0bce5fb82f385e60d9e11b8be885e70774179cbb305e7011c179cbed05e7226c179c2f306cf13dc1b3cbeb06cf2f9c1b3c0af06cf095c1b3c58107010b8e0cc82e383660b8e3cb82e384d20b8e0d882e397c20b8e78182e39cde0b8e5f582e38ff60b8e01582e38d060b8e43d82e39da20b8e1b382e38d9e0b8e03f82e39c920b8e73182e38f160b8e05a82e384f60b8e18e82e380be0b8e171839190fa0e4676683918d2e0e46352839184aa0e4643b839191520e4634f839184a60e4643c83919f120e467cf8391802a0e4635483918d320e463ae8391870e0e461c2839182ee0e4631f839197ea0e4626d8391843a178a1c3cf03070f2fac1c3c7fb070f00ac1c3c683070f21ec1c3ced1070f15bc1c3c637070f1b3c1c3c07f070f1e2c1c3c0b5070f09ec1c3c31d070f392c1c3ce63070f1a041c3c87d070f3b341c3c697070f1a941c3c255070f21dc1c3c05f070f22a41c3c69f070f094c1c3c879070f3e241c3cf9f070f00541c3c6a9070f1a641c3c75d070f06cc1c3c199070f1e5c2d042f383ba0bce5d982f3808e0bce5f682f391360bce179838783d20e1e1c88387870e2f821c8cbf7072328241c8c6a307231ad43d0438797ee0e1e504838797ce0e1e196838787da0e1e39b838787e60e1e5c88b8a85e7011c179cbf705e72824179cbed05e70774179cbb305e72f9c179c5c105e7102c179c80905e70cb4179cbe105e71a8c179c6b50f410bae28c8bf685a312dc168ca9f05a302845f942ad97ce0ab619682ad87da2122103c1b5087907a65f681e9913622620f0c19f077107765fb81dd808e07765f681dd913607765fe81dd8bfa077630381dd9412077620a81dd9026077639581dd877e077602381dd9412077630381dd9702077630381dd87da077620081d6831f0efc39d4169958205a656a822082a308fc0a8c1c301cf0fb427e40cf8e9e033e6498752808f2f9c023c0e7008f011c067cbb3019f05d4067c0cf02a300dc5c040e7808e039e5d980e797ce039e06780e797da039e44e80e781ce05463a981518a5a05464338151836205465f08151970e05465ad807281cf2fb4073c89d01cf011c073cbb301cf2f9c073c0cf01cf02bc073cbf701cf039c0a8cbe902a32c740a8c8d902a31f8c0a8c74d02a3204c0a8c80502a305440b4c58102d318040b4c38102d30f6c0b4c26302d31e3c5ab415191b2054658e815197ee054644e81519766054618781518b1205460d681518e2605461ed81518d8a05460f18151916a05465ad815185a205462eb81518d8e05462c58151831e054628e8151840e2bda073c04701cf2ecc073c0cf01cf2fb4073c89d01cf0544073c2a701cf39bc073cbf701cf13dc073cdc301cf3ce4073c2eb01cf2f9c073cec101cf42fc073cd8f01cf02bc073c6c901cf095c073c58101cf0a4c073c64101cf118c073c0f501cf1664073c1fd01cf13d4073ce3b01cf2f84073c16901cf425c073c0e301cf2c74073c8d901cf2d4c073c74d01cf2a44073c7a501cf039c0eecb5b03bb2d640eec41f03bb09bc0eec1631069039e44e80e7963a039e5a980e79522039e25b80e7861e039e0d680e791b2039e5fb80e788c6039e5f980e78f9e039e22180e797ea039e5c580e787da039e56080e78a6a039e13780e7877e039e39d80e785a2039e0f180e783d220d2071c79701c73c0c071c78b01c71714071c63701c71b3c071c73d01c702d4071c27b01c70c74071c05f01c701fc071ce4b01c73994071c2e301c721f4071cecd01c722a4071c69f01c7094c071c87901c71fec071ce5f01c70b84071c89101c73b24071c01501c721fc071c2f301c721ec071ced301c71aa4071c69901c73e44071c69701c71a94071c25501c721dc071c75d01c71604071d0b101c72fdc071c3c701c7410c071c16f01c705cc071cbb301c711ac071cedb01c71a34071c69d01c70944071c88f01c7039c071c26901c718e4071c46901c7175407140e79f12039e7cf80e7870a039e71280e79c46039e3ea80e783c2039e0ee80e782ee0e42071cbf301c7176c071c5d101c7039c071c13f01c700d4071c2bd01c7105c071c08f01c7045c071c0e3070d05a65f68169913a05a654c8169902605a6325816996a605a63e381698e9a05a608c81698c6205a60b487f0854f20243f5426f844209be1ec877a82a32fdc0a8cbed02a322740a8c04702a32ecc0a8c2eb02a32f9c0a8c0cf02a302bc0a8cb8702a30544137c58104df1634137c60104df1b24137c38104df041c137cbe904df098c137c52d04df1b44137cb1d04df0f740e4c3db0bd505460238151819e05465d9815197da05465c3815196b6054644e815182a207265f481c9963a072646c81c9861e07263f1871282a32fb40a8c04702a32ecc0a8c46302a33e440a8cbf302a342c40a8cf3902a33b040a8c151039320240e4ce6f03930bac0e4c7fb039300ac0e4c683039321ec0e4ced1039300540e4c0cf039302bc0e4cbe703932e1c0e4cb5d03933c0c0e4c6a903931a640e4c63b03930f1c0e4c8130393425c0e4c78b039317140e4cdc3039318dc0e4c6cf039301fc0e4d0bf039311ac0e4cd8f03931cf40e4c6c90393095c0e4c599039307f40e4c4130393) (q (ReplayFast.packedGroup 6 0x11bc0cbc6bd0ea500067cd80019f6e00061b680018ade000631b80018d9e000603f80019c92000643f80018d06000643d80019da2000600a80018d2a00061ab80018d32000678080018d4a000612a800190ee00063ae80018002065e45281978442065e233826c809f2f84027c0d5009f2fa4027c73d009f2f9c027cedb009f39bc027cbf7009f0cd4027c601009f0f74027c463009f3e44027cbf3009f1184027d097009f09a4027d043009f31c4027cd8f009f1704027cf39009f3b04027cbeb009f1fec027c237009f110c027c1b3009f0b8c027cbf5009f0904027c177009f065c027c7d5009d0b065fb82c18b820b0619a82c1913a10ba158c8cb059d013e781804f8056013e341804f90f6013e768804f97d6013e3c5804f8b8a013e31b804f8d9e013e03f804f9c5a013e725804f9cc6013e340804f90fa013e766804f8d2e013e352804f84aa013e43b804f9c8a013e72f804f85c2013e448804f9d92013e349804f8d3e013e129804f90f2013e7c4804f9f3e013e346804f8d3a013e128804f911e013e7c2804f9f36013e7db804f86da013e00a804f8d52013e34c804f8eba013e000804f870a013e02782b188de216211bc86917cd07a65ac84c681ab03540f4cbe903d307a411bc5c1046f08dc5fb427393de09ce4fd821283d32ff40f4c60103d303540f4cbe903d30f740f4cbf703d3146c0f4c33503d322140f4c84103d312dc0f4ca0903d317f40f4cc7103d3011c0f4c21903d307a4139cbe104e7194c139c6ed04e71b2c139c73704e71cac139c3bf04e7075c139c2d104e70fb4139cbf504e72e2c139c11910b507a65fe81e9866a07a65fb81e997ce07a62e081e98bfa07a60f486d681ab170406ac33501ab0f7406ac0d504e7226c139c60104e72ff4139c4f704e71604139401f802a007e015801f8d06007e43d801f9da2007e354801f8d32007e03f801f9c92007e731801f8d02007e43e801f9d9a007e34b801f8d4a007e12a801f90ee007e348801f8d3e007e129801f90f2007e7c4801f8eb2007e7cf801f8002007e065801f86ca007e31f801f9f06007e716801f9f36007e722801f9f6e007e357801f9cbe007e7cb801f85c2007e00f8f7e84e72f9c139cbeb04e7095c139c0ab0701097e0da825f8362097e264825f97c2097e546825f8ca60b0206ac33501ab0f7406ac89f01ab035412fc25f04e709cc158cbf705632824158c40105631cac158c3bf0563075c158c3ed170109ce5f38273815609ce19a8273913e09ce5fe827388fe09ce5f5827387ba09ce323827397ce09ce12b8273852609ce0d8827397c209ce5f98273870209ce13982b181120ac604782b1856210563298415808e10560da8415882a15964088565900a05665fb815994120562158cbf5056301f4158c4ef10e509ce2e08273866a09ce44f827381aa09ce5fe827388fe09ce5f5827387ba09ce5f3827384ae09ce1498273836609ce1c08273856209ce13985658c2a184a23fc5c108ff0f7427b44158b8210561ee84148683140c10b425f84322fda08cca010b45035606a81198bfa2ff206acbe701ab02ac06acbf701ab2f9c06ac33901ab0cd406ac89f01ab170406ac3dd01ab011c06ac1cd01ab0d0406aca0901ab210406ac3f301ab086406acc6f01ab174406ac6ed01ab035408cc11904bf097c23fc80508ff204423fc32d08ff1ebc23fc15908ff2fd423fc2d108ff159423fc3eb08ff11fc3a9411987ba04663a681198232185a2e8c5c10ba30f742e8c7b50ba320043a6415997c2056637681598f06056639b815982b2174651885d1945a1746334816c8b832fdc2e0c3350b832f9c2e0c3dd0b83183446f433597da0cd619a85c18c0a2ff210cc8a104310cd619a85c197ce17065f685c18b8217461ee85d186c21cba2e0c1750b830f7401b433597da0cd6307833597da0cd60ba833597ee0cd65f683358c1a0cd65f3833587ba0cd61a0833597d20cd619a85c1806e170636e8b8a8b4305d43a6458b97ce162e29682868b0f2fac2c3cb630ef914765018b4c83c307845f34519816a14667cd851980021466027851984f6146623785198b62146647088be813b098c04ec52d01390b5e0da82d7833e1f0a161c2d7058511c612a887688df18845f0441f915a1c9219fc02b067f1a0c19fc87b067f3b4419fc695067f1a9419fc255067f21dc19fc5c5067f18dc19fc6cf067f01fc19fce49067f398c19fc681067f21f419fcecd067f1a4419fc69f067f094c19fc879067f3e2419fcf9f067f02d419fc27b067f0c7419fce45067f397c19fc2e1067f224419fcec9067f1a3419fc69d067f094419fc88f067f3e1419fcf9b067f3edc19fc36d067f005419fc69b067f1aac19fc75d067f000419fc467067f0cfc027411191b2247202ecda700bb044402e401d88e2007600e846e882f034c366425f97da20220cac19504bf097c149439b93ee0fe2000c6bf000300041cdc39b1f69102e3898b5087bb181c1eecbb317f9089e1138bec87232e6439d42279106089a1b3ca9116a50bce64d874e83bb06140eeca030b0d011e0ee80478c1e011e02382f385e60d9e5048bf685e70d9c179cbe905e70bcc1c8cb1d07232ecc1b14367808e0d9e1b3839194122fda1b3c04706cf02bc1b3c1dd06cf0bcc1b3cbb306cf18341b3c36707232f841c8c6a30723) (ReplayFast.packedGroup 6 0x76160801d90120076737801d800200762df801d90e20076724801d90fe0076341801d90f60076768801d97ce00765fe801d97ee0076300801d87ba0076231801d97e6007636b801d97c2007644e801d8b1200767c8801d90220076402801d88c2007684b801d88d600762fa801da17e0076858801d8c720076134801da0860076638801d81aa00766c7801d8b82007679c801d802a00765f5801d9e0600763c5801d8ff60076221801d8d5200762e2801d9cc600765fa801d9f7a007634c801d8c6e0076340801d909200765c3801d82ee0076367801d90fa0076104801d82d2007631d801d9c5a0076766801d87be00763b0801d88ce0076722801d8d2e007600e804f9cbe013e352804f84f6013e170804f84aa013e2d8804f9152013e448804f90ee013e343804f8d3e013e764804f8eba013e16d804f84a6013e344804f90f2013e34e804f9f12013e128804f9f3e013e447804f818a013e7c2804f867e013e2d3804f9db2013e18b804f84ae013e186804f817a013e0e1804f8696013e41288e080032ff4000cbf700030cd4000c60100030f74000c46300032fcc000c2c100032024000c89d000331c4000cbe700030354000c0ab00031704000c04700032fa4000c1fd00031b5c000cbe10003013c000ce3b0003000402ec84900bb2e1c02ec75300bb0ddc02ec3ed00bb18ec02ec05d00db06d4036c1b300db017c036c8ad00db048c036c72500db1b0c036c07b00db19dc036c00300db08fc036cbf500db1eb4036c21700db01b4044c14b0113104c1cc405f808e017e5f5805f8886017e12b805f97ea017e270805f8cee017e092872480bb08dc02ec2dd00bb107c5f5404f97ce013e06a804f866a013e1ee804f88c6013e5f9804f913a013e055804f833e013e3dc804f896a013e025804f90ce013e5a5804f841a013e505804f853a047a000c0d50003363c000cbe900031cf4000c56f0003370c000c63700031b3c000c07f00032f9c000cbfd00032fdc000c33500030b04000c80900031804000c3dd0003118c000cbf3000311ac000c5f5000342fc000d0b1000318e4000c6d7000302ac000c1fd00033b6c000ce6f00033e44000c4610003425c000c2690003410c000c5c100033ce4000cec100030054000c04700033924000c87f00031a0c000c87b00033b44000c69500030d5c000c6990003013c000c00100bb06d402ec1b300bb030c02ecf0100bb1a9402ec25500bb21dc02ec75d00bb048c02ec9ed00bb27e402ec6c300bb017402fc00300bf11bc02fc28100bf037c02fc34900bf017c044c64901133994044c2e101131a04044c891011321f4044cec901133b34044c68d01131a44044c35301131a74044c25301130944044c8790113223c044cf8901133e14044cf9f0113056c044cbf501130fec044c0a9011301f4044c4ef01130f24044c089011f023c1d3415b9f36056e7db815b86da056e2b7815b8c6e056e367815b80fe056e724815b90fe056e341815b90f6056e768815b802a056e34a815b86ae056e34c815b8d4a056e12a815b90ee056e3ae815b97c2056e3fc815b82ee056e314815b840a1462091cbe102472fdc091c60102470f74091c46302472fcc091c89d024731c4091c36302471004091c20102472d2c091c0a102472a44091c7b502472fd4091c78302471fe4091c84902472e1c091c5a302470884091c3ed0247187c46640c397fa030e23080c3a12e030e1ee80c388d6030e2fa80c3a17e030e30080c3a162030e31c80c384d2030e16080c3866a030e40480c397d2030e76d80c397ce030e5fb80c388c6030e5f980c38dae030e6e180c3809e030e00080c3836a030e2e080c39e72030e76080c39cde030e06a80c39b1e030e39e80c38ade030e31b80c38d9e030e03f80c39c92030e43f80c38d06030e43d80c39da2030e00a80c38d2a030e1ab80c38d32030e5f080c39f22030e44e80c3a086030e63880c38156030e02380c38f16030e3fd80c38886030e12b80c3861a030e05a80c39cc6030e5fa80c39f7a030e13d80c38d02030e3fc80c382ee030e42480c3970e030e18e80c380be030e3ec80c390fa030e2aa80c38c52030e1f680c38c76030e45880c385c2030e76680c384aa030e2d880c391aa030e44880c38d22030e43b80c38d0e030e41680c382b6030e76480c38eba030e16d80c38186048e03d81238456048e34681238612048e177812386a2048e1a981238246065e128819784a6065e2138197911e065e43c81978202065e7c481979f0a065e02181979f3e065e7cd81978b66065e4bd81979f52065e1278197868e065e7cb81978482065e198819788de0932000c5c100033ce4000cec1000339bc000c0d50003363c000c73d000315bc000c63700031b3c000c07f00033924000c87f00031a0c000c87b00033b44000c69500032f84000cbe700032fdc000c33500031804000c3dd0003118c000cf9100032274000d043000319cc000c2370003219c000cbf500033c04000c25b00031fe4000c17700032124000cb8700031a94000c62900030fb4000c8d300030954000c24300030b84000c87700032184000c89100031a04000cec9000321f4000c68d00033b34000c69d00031a44000c25100031a7c000c88f0003094c000c87900033e24000cf8500033e7c000c001032f08040cbc6c3032f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc0e6c57d039b0efc3954139a16204e65f38139839204e640481399cde04e676d813997d204e671d8139a12e04e685f8139800204e61b881399d8204e65f581399e0604e612b81398f1604e63fd81398b8a04e60fe8139852604e60d9813988c604e63cb813997e604e67c88139827207366c781cd8e7a07360ba81cd816a073679c81cda08607360ca81cd82a207365fe81cd88d207361e381cd8c72073617181cd84d207366e181cd803e07360a487ca82a32f9c0a8c1b302a32fa40a8cbeb02a3095c0a8c00102a30c340a8c44f02a30c040a8c23502a308b40a8413997ce04e65f4813997d604e612b8139901204e61498139836604e60fe8139992604e60008139941204e64208139839a04e6044813997d604e615e8139827208160a882058f960816116820587d61d2a100c07d040313bc0dc41558a6205560aa820189321f2a0fbc4990a6107d61d1824483bb2f9c0eec1b303bb150c22c404797d2011e20c804680a32fa4028c55d00a1076e5f481db97d6076e12b81db85da076e3e481db845a076e098853683a72fa40e9c57503a705dc17d41c98392074e44e81d397ce074e5c081d3806e10ba0e4c89d0fd504e625b81398272072617681c984620b2a015c02b039101fe03f8e4883931a0c43d41978d0221f20cac3210d9d05a6224876c82cf22740ed415b8a9e1f5a09fc13f17d5052e300889282870e845fe40119592088a006c00d002104c613c8778824b0ac45f64123832a2f9a08ec57717cd046650481dc822b10945f640e397a20baa06fc8db17d9035654c82d0819f2b3431540c581660892061c1f503ed02f61ee84008153033c5f6409d8d6a046204bc11d17d5023e35b8bfc8113145c117406d8a522f9a028c05117d50006000806d8b8201b619a806d87ba01b6409839480030004036c5fd00db2ff4036c5c100db0cd4036c3dd00db2274036c06d01132fa4044c8d90ea501b6000806d866a01b644e806d87ba01b62fe806d97fa01b6036808997d6022646880898b821d4a036cbe700db02ac036c00100db0ce4036c33500db0f74036c5fd00db2ff4036c5c100db1b24036c5ab00db152c036c0cf00db2364023401d97fa00765f4801d91b2007644e801d803a1d3202fc14305c9011e12b80478a2e011e468804785d2011e0e18047809e011e04b8047822a0e8a000c001008f2f9c023c0d5008f02ac023c335008f0f74023c04700bf2fa402fc88300bf236402fc8d500bf017c036c60100db2fdc036cb8700db2f9c036cbe900db2364036c88300db0f74036c58100db1634036cb1d00db0e04036c10700db0274036c6d100db1b4c0e4405f87ba017e19a805f97d2017e46c805f8b82017e441805f844e017e187805f963a017e5a9805f8f4a017e40a805f8e8a017e0e9805f97ee01764fc88c2808f0004023c3dd008f011c02ec05d00bf2fac02fcb5d170d01762e0805d866a01765f3805d87ba017612b805d8d9201762b8805d8a8a0176079805d970e017631d805d819e017646c804f8a2e013e3b1804f8cc600d2023c001008f0f74023c047009f2fac027cb5d170d011e5fb8047866a011e44e80478002011e2e0804787ba011e023804f91b21d4a023c335008f0004023c89d008f011c027c809009f0f74027c463009f2fcc027cbe7009f08dc027c1b1009f2f84027c6c9009f095c027c5c1009f013c02ec0f300bb2e1c02ec75300bb18ec02ec51700bb017c02ec1c300bb04dc3bc404f9db6013e19a804f8002013e44e804f808e013e404804f9cde013e1ee804f88c6013e7c8804f97e6013e1e3804f97ce013e06a804f8156013e2cc804f9c76013e364804f84ae013e11b804fa162013e39e804fa17e013e84b804f9b1e013e2e0804f9e72013e760804f88d6013e6e1804f809e0176209805d970e01765ae805d8c760176098805d861a0176234805d8c72017682182e2809f2f9c027c0d5009f08dc027c1b1009f2f84027c1b3009f02ac027c599009f38ec027c6c9009f095c027c335009f2274027c1fd009f0004027d0bf009f425c027cd8f009f1704027cf39009f3b04027c3dd009f13dc07140478b8210ba00ecb1d003b227400ec30f003b2d4c00ec3db003b1e9440a4001858200065fe800197ee0006300800198e200065f3800181aa00060558001866a00061ee8001913a000640480018002007600e80479c76011e0cf80478f72011e02780479696011e5f58047918a0d52000cbe700032ff4000cbf700030cd4000c2c100032024000c60100030f74000c46300032fcc000c6d700032f84000c89d00030004023c589008f31c4023c5c1008f011c02ec84900bb2e1c02ec20900bb1d4c02ec46500bb18ec02ec51700bb235c02ecbeb00bb110c02ec16700bb2fd402ec3df00bb088402ec67700bb1d8402ec72500bb049402ec1f300bb138402ec2e700bb0b4c02ec26300bb087c02ecb7900bb1cd402ec13300bb154402ec61d0e11007619a801d800200761ee801d913a00762e0801d9b86007600e8464809f0cd4027cbfd009f2fdc027cbe7009f1804027c89d009f0f74027c001009f2124027c3ed009f0824027c2c1009f2024027c6d7009f2f84027c589009f011c027c673009f08ec027c243009f2fd4027c38d009f1edc027c169009f0f7c027c761009f04cc027c6c302450076760801d866a) (ReplayFast.packedGroup 6 0x2d633980b58bc602d605a80cd96ba033646880cd91aa033615480cd8ab6033603680cd8732097205ac4ef016b2f9c05ac0ab016b07f405ac1dd016b000405acbfd016b157405ac44f016b138c05ac13d016b0e241bb402b97c200ae44a802b97d200ae5f3802b815600ae0fe802b83ba00ae000802b97fa00ae227802b80560276501809d97e6027625788c680d3269c034402b97fa00ae227802b88e600ae25788c6803f072400fc809003f2fa400fcbe7003f002c00fc0ab003f07f400fc1dd003f000400fcbeb003f095c00fc01f00572fd4015c07d005713bc015c4cd0057178c015c3c300570f3c015c7cb005701ac015c2110057125c015c5610057186c015c3e700570fac15c401f8392007e005801f97d2007e5f3801f8156007e5f5801f8842007e2ec801f803e00ae12b802b89ea00ae5f0802b83ba00ae649802b968a00ae015809d85ae02760e9809d85e2027628b80a880570724015cbeb0057002c015c01500572fa4015cbe7005702ac015c00100571764015c58500570614015c257005713d4015cbe100571514015c4210057324c015c3cb0057010c015c1050057034c015c527005702240ed401f97d6007e2ec801f8b0a007e5f3801f97d6007e2ec801f8002007e165801f87da19fa00acbe7002b02ac00ac809002b2fa400acc93002b204400ac805002b282400ac015003f0ab400fcbe1003f225400fcbe7003f07f400fc1dd003f000400fcbfd003f00ac00fc55d003f0ddc00fcbf5003f082c00fc4ef003f19cc00fc5e3003f04f42714015941200565f4801597ce00560ee801597d600562108015836a00560d8801597c200563298015802a007e5fe801f803e02765fa809d813a02d65f080b582b202d635187aa803f000400f401597ce00565f4801597d600562108015836200565f0801584ae00561c080158b0a00560fe801583ba00560a880158c4a1372005cbe7001702ac005c1c900172fa4005c00b002b005405ac05f016b2d745c3407f906201fe5ff807f8a160d0202fc80900bf2f9c02fc05f00ff07f403fc2ad00ff2f8403fc00100ff2ff403fc06f00ff116403fc28700ff06cc03fc44f00ff01fc05acbf5016b13bc05ac301016b118c5f9407f97fa01fe227807f863e01fe14c807f854601fe111807f841601fe501807f8c7601fe1028bf280df2f9c037c1fd00df0004037c46300df2e04037cbf300df0fb4037c82d00df0c04037c45b00df031c037c0cd00df143c037c51100df113c037c3d300df2ffc037c1b300df019c11d405f9012017e156805f97c2017e5f3805f9926017e000805f9412017e0e6805f88b2017e0d9805f8332017e00f805f97ea017e015805f96ba2e1a015cbfd00570ddc111401f8402007e1df872a802b002c00ad0b1002b2f9c00ac1c9002b202400acedb002b2fa400ad0bf002b000400ac371002b2fac00ac257002b035400acd8f002b1cf400ac237002b07f400ac4f5002b06cc00ac463002b2f8400acbf3002b3e4400ac82d002b054400acbfd002b11a400ac639002b007c00ac481002b0054015c17717e9007e62c801f8932007e0aa801f8f96007e10b801f9062007e033801f80de007e281861a802b0f1c00ac001002b2fac00ac68f002b3ce400ac481002b3ef400acf03002b3b0400ace6f002b2fac00ac7fb002b38ec00ac78b002b171400ac0b5002b065400acbe7002b06cc00ac7d5002b38b400ace45002b397c00ac897002b3b2400ac68d002b1a7400ac857002b01fc00ace63002b065c00acecd002b1a4400ac69f002b229c00ac797002b425c00ac269002b00ac00aced1002b1a5400ac6a5002b11c400ac015003f1a6c00fc699003f1d7400fc257003f410c00fc359003f007c02fc38700bf3e9c02fc7cb00bf0e8c02fc21700bf370c02fc13b00bd035600080d597d603560e685d880172f9c005c1c900172024005cc9300172fa4005c001001704e4005c2ad00170224005cbe100170354005cd8f001705d4005c1fd001713dc005cbfd0017002c0a4c459029306cc0a4c44f029305240ddcbf5037713bc0ddc3010377118c5f9414997fa05262278149803605265f98149860205261f6814989b605265c28149842e052631d81ba80170724005cc93001705d4005c4f700172ff4005d0b1001742fc005c00100170dc4005c5f5001718e4005c6b30017118c005cbf300173e44005c00b02932fd40a4c4ef02930f2422d400b8392002e649800b82ea002e27b800b97fa002e821800b9e72002e46a800b82e6002e0b7800b97d2002e39e800b8112002e5f3800b9012002e737800b9c76002e000800b9d82002e0bb800b970e002e3fc800b9092002e458800b9156002e456800b8c52002e1f6800b9e02002e72b800b9b52002e180800b88b6002e27f800b8a22002e227800b877e002e1e4800b8262002e2a6800b8e56002e7de800b8476002e4fc800b80ce002e0a4800b9182002e1ae800b9b86002a06ac80901ab0ab406acbe101ab324c06ac00101ab073406ac45901ab0354112c17509ed03565f380d5833203560d980d59412035604480d597d2035600080d597fa035622780d5844603565fa80d581aa2d2a111cbfd0447113c111c4730447088c112c301044b18ec112c4db044b0e24112c567042d088e23982058ece08161f68300839b28240e6cc93039b)) (q (ReplayFast.packedGroup 6 0x3e385800f841a003e00e800f801e065e0cb81af89ce06be0eb81af8a6e06be03b81ae832f126c0cbc3c5037d06565f38195839606560cf81958dde065644381958246065600081958be60656187819596a206565fe8195877a06560ca819789ce065e2a6819783ae065e2f08197877e065e1618738832b2ff40cac70b032b126c0cac3bf0e55061633c8bf282c705540b1cbe702c72fac0b1c01502c700a40b1c72902c7221c0b1c163030b0e5c153416397ce058e5f5816382aa058e00a81638052058e3948163861e058e5fe816382c60616253818589ce06160eb8185877e1caa0b1cbeb02c705540b1c02902c72f9c0b1c72902c70c3c0b1cbfd02c72fac0b1c01502c7048c0b1c44f02c705540b1c00102c7221c0b1c163030b0f9c0c2c4b708bd058e4518bf480532234014c16300532824014c72b00530efc014c029030b12dc22f4029805221220b1c001108905565f58155802a05560aa816397da058e5f381638246058e25881638002058e377816382a2058e5fe816391b202a20accbed02b30bcc3f5415597ce05560ba8155869e0556000815590920caa0a8c54302a3113c463414980fa04aa00ac149002b2f9c00ac01502a31ca40a8c00102a321145f5414d97d605362b1814d8ac20536293814d8f92053618982ec829300540a4cbed029305d4313409d89460276257809c827b0efc395409d97e6027625b809d892e02763ab809d8746027626d809d8bc602762e5809d97ea02760348be0805300043154015802a00a65f3802980520276055809d940602765f9809d80160276441809d97d60276000809d968a0276257809d8576027609d809d813a04f646c813d91aa04f6501813d97e604f6240813d97ea04f646c813d941204f6505813d910604f65f3813d820204f6379813d808604f65f0813d82ee04f609e81498a6e05263e781498da205265ac8149852605261ef82d6827b0fb409ec4db027b2e2c09ec217027b2d6409ec24b0ad902765fe809d97ce0276055809d827a027209cc2030273000c1fe409d80020272014c00b005300a409cc88302732c7409ccb570273000409cc24902730fb45c04029802a00a65f3802997d600a65fe8029827200a60558029901200a60a4802997ea00a64048029857600a6014814d88562fca0a4cbe7029300040a4c07d029313bc0a4c0a50293138c339413d857604f6227813b97ce04ee0d9813b8a86116209ccbfd02732fac09cc00b0273220c09cc00102730e5409cc7eb092104ce17b833681ab2f9c06ac52f01ab023406ac4a501ab040c06ac19903f1017e0158028802b002c00ac01500bf220c02fcbe700bf119402fc17500bf00dc5c0405d852e01762278748802b005402ec00b00bb017c02ec05d01a9039e40480e797ce039e00080e7865a039e18080e797c2039e05a80e78366039e25280e78ce6039e11d80e78452039e22880e78a5e039e5fa80e780f6039e0a680e7926a039e560876480bb236402ecb1d00bb220c02ec30f00bb2d4c02ec9ed00bb1e9402ec81500b9035606a80e79406039e5f980e793f2039e5fe80e780be039e40480e797d6039e5f380e78016039e44180e78002039e2c480e7970e039e10480e79702039e36b80e787da039e5f080e78602039e05a80e7800e039e0d980e7894a039e1ef80e78442039e12180e78a5e039e3b080e7843e039e1df80e7826621ba06ac00b01ab220c06ac0010199034640480d197ce034600080d1865a03465f080d188e603465fa80d18ce603462f180d18366034608180d1877e1caa066cb81019b2d2c066c3ed049100a60008029819a00a626d802989ce00a60ab8028819b2f9c066c001019b0c04066c0b5019b1294066c1570a5d02d628380b58a260e9202fc00b00bf220c02fc00100bf0e5402fc17500bf0cdc02fc517123900ae5f3802b833218d2014c44f005307dc10b401597ce005600a8029801600a64658029910600a6014802b815600ae46a802b80be00ae5ae8b868053002c014c8cb0053220c48e4015801600565f58015802a00a65fa802997ce00a6000802980fa00a62778029805200ae404802b8ce600ae10a802b847e00ae0d9802b820600ae1e4802b88c62fca014c0010053007c014c883005308dc014c1b500532d4c014c86d01a1007e54f801f90be2fca00acbe7002b2fac00ac257002b002c00ac883002b000400ac015003f201400fc811003f02ac00fc237003f13d400fc1fd003f06d400fc1b3003f118c00fcbf3003f007c014cbfd00532c74014c8d900530c3c014cb5300530f6c014c7b500531e94014c02900570fb45c04029910600a658e802996a600a646c802997c200a60bb80298a7200a63ef80298f9e00a639d802996b200a65168029946200a613780298c3200a641a802982c61e0a00fcbe7003f2fac00fc237003f06cc00fc0ab003f07f400fc001003f113c00fc301003f0fb400fc4fd05a900565f580158016005644180158002005600a801f91b2007e2d0801f8d1e00a200acbe7002b2fac00ac257002b000400acbfd002b0c3400ac0ab002b08dc00ac1fd002b06cc00ac463002b113c00ac13f002b2fcc00ac567002b0c0400ac0e70415002e5f3800b97d2002e0e4800b9012002e649800b8016005600a801f8156007e00f802b855a00ae01580b597ea02d603e80b589de) (ReplayFast.packedGroup 6 0x30e00580c38002030e21a80c38772030e17a80c388be030e2a480c38b8e030e2f980c3861e030e5fe80c39532030e29b80c3803a030e22780c38186049611c83d8822b003c08acbe7022b05d408ac037022b002c08ac7b1022b1b745c6408f97ce023e0ba808f806e023e055808f8016023e000808f833e023e0f0808f832a023e19c808f886a023e149808f8cd6023e2e3808f971a023e5fa808f8486023e11d808f96ba023e36e808f8752023e031808f97fa023e5f4808f8cf2023e2a9808f97e6023e54c877480fb0eec2e64077877e1212037cbfd00df116c037c44f00df0efc037c08f00df080c1da400f97ce003e055800f8016003e0cf800f886a003e44e800f86f6003e22f87b88017003c005c1e1001500be4048394801f003c017c585005f01f4017c00b005f12d4017cbf308c5003e007802f80fa00be005802f800200be5f3802f822a00be0cf802f80de00be092802f918e00be2be802f8abe00be28f802f80ee00be017813397ea04ce11d813380ce04ce00d813382ea04ce5f9813381be04ce025813382de04ce5f48133838e0832092cbe7024b002c092c07d024b0a2c42440e390260e52037cbe700df01f4037c06f01c700dc424406f97ce01be005806f81c601be007806f80fa01be000806f826601be2be806f829201be0378125815604964438125824a05361cb814d96961ee20a4c3bf02932824395406f97ce01be5f4806f801e01be03e806f822a01be44a806f97fa01be071806f815601ba099c28b109104964438124822b01f408ac3ff022b2fd408ac0e3022b002c08ac001022b0454099c3ed02672b3c099c4f102672fcc231408b8bca022e2f4808a822b212403e40e3801e038e03e80e38016038e00080e397ce038e0718115833e045608a813387da04ce1458133848604ce44a813397fa04ce0a8813380c604ce0558292822b212403e40e381c6045603e880881c72f9c071c00b01c7003c071c07d01c70004071c11501c7067c071c0e302672ff4099c0ab02670a4c099c13302930fb40a4c28b0293090c0a4c06302a104ce5f38133815604ce25c800a822b2f9c08ac543022b01f408ac00f022b000408ac133022b052408ac3ed022b2b5c08acacf022b14dc08ac115029b2ff40a6c793029b10e40a6cb41096504560058115801e045603e8115826604560a48115959e04561f681158002045608a814d8aea05365f3814d8a86053637b814d8a2e1d3a0a4c85117cd04ce5f38133869e04ce4288be681c72d742ad407d80fa038e0ba8bec80fb00041954029800200a60a48be6801700a4005c07d0017002c071c81301c70e54071cbe701c700a4071cbe901c70004071c17501c70654071c6dd01c700dc5c240c1961e04aa03ecbed00fb000403ec175065500a6007802997ce00a6014807d910601f65c0807d869e1192014c00100532fb4014c175065500560b68736801f2f9c007cbeb001f00a4007c00f002b005403ec88700fb2fa403ec0ab0b310056007801597d600560008015802a01f6446807d87162fa2007cbe7001f00a4007c00f00fb2fa403ecbeb00fb02ac2cc400f97d6003e03e800f802a003e00780c1902603065f580c180fa030600a80c1800203061bd80c1923a03063f580c1860e0cda03eca0900fb030403ec00f00fb141403ecbe700fb00a403ec19f00fb030403ec00f00fb038c03ecbf500fb01f425e40c1818204ce2a9813397d604ce5f6813396ae04ce58e813397fa04ce17b8372818300a4060c7b901830304099c001026704cc0a6c19506f504ce28b891c81eb080c39b40c197da030600080c182ea0caa023c4ef008f0cec023c1b3008f12942284029801e00a65f3802997d600a601480479532011e02380c19026030644e80c1826603065f480c184ae030614380c1846e03060da80c196a603063e380c182aa03065c080c181ea030656480c08267003c099ca990267011c099c89d0267204c099cb81026719c4099c81b10a501461e4853a808f0004023cbed008f05d4195402997ce00a65f580298052011e00a8047829a011e5f4804780a2011e12b80478266011e143804797fa011e2a180478a8a011e02380a8829b003c0a6cbeb029b00a40a6cbe7029b02ac0a6c015029b204c0a6c163029b2e040a6cacd029b2fd40a6c14d02e705d40ac41638052058e5f58163801e058e00a81639106058e5c081638ce2058e40d820680532f9c014c0ab00532fac014c00f00530004014cbe70053058c014cbe900530e2c014c8130053226c014c25700531084014c381005303d4014c5450051058e007816382c605ce4098173911205ce000817382e6065e3e8819582ea0cda0b9c00f02e7058c0b9c5171099058e000816397da058e0ba832a80532fac014cbe90053095c014c25f005300a40aac2f110c90536021814d87960536080814d88060536505814d97e6155a00acbe7002b2fb400ac017002b05d400ac4d3002b00dc5c5400f97ce003e055800f802a003e5f5800f801e05362cc8be882670004099c1750d1d00a65f48029829a0af200ec001003b05d4099400f97d6003e00a800f82aa003e014800f97ce003e091800f8002003e394800f82c6003e0cf800f8b32003e33d800f832a003e505800f872e003e0ba800f9406003e0b7800f82e6003e5f9800f896a003e08f800f8096))) (q (q (ReplayFast.packedGroup 6 0xf6021803d8cb200f6085803d807a0226044808f97ce023e055808f8002023e275808f8172023e2e6808f97c2023e32b808f8796023e5f9808f8556023e3f4842681132f9c044c0ab011310fc044c445011101be5f3806f800e01be00e806f815601be007806f801601be037808f9416023e32c808f820e023e021808f8f7e023e0da808f90ce023e14c87b080df2f9c037c00700df0074037c0ab00df003c037c00b00df16bc037c39d00df0a1c037c1b500df1efc037c04300df042c037c2990f61001e00e800797ce001e05580078016001e000800797da001e037800797ea001e04780079012001e409800789d6001e03a800797c2001e00380c981aa032650580c9940603265f980c9905e032601680c9818e03265f480c981ce03265f580c9821203262e680c98b2e03260648bfc821313ac084c54102131524084cb53021302d42db40e78016039e5f380e78156039e5f680e7811e039e40480e781aa039e50580e79406039e5f980e78002039e40980e7905e039e00380e7805a039e06380e797d2039e00e80e791961d4a063c1fd018f0404063c10d018f0ce4063c82d018f0124063c0c700fd00b6033802d82ba00b6016857881ab001c06acbed01ab023c06ac80901ab2f9c06ac00b01ab13ac06ac07501ab2f8406ac81301ab01bc06acbf501ab007406ac0ab01ab000406ac5af01ab11cc06ac5cd01ab20bc06ac3af01ab048406ac17701ab003406acbe901ab0354073c091169503565f380d5815603565fe80d5898e035615580d582761e4a006c4eb001b07f4006c339001b15ac006c3bf0e55001e5f68007811e001e404800797ce001e005800789d6001e03a800797c2001e409800780de001e5fa8007803a001e05580078002001e21f8007888a001e13a800797d2001e08a80079406001e5f98007905e001e08f8007801a001e46c800789ee001e5f58007800e03265f480c991b2032658e80c982ee03261ed80c9902a03263c380c987be032624781e8800f2024003c813000f2f9c003c0b5000f001c073400d97da0036037800d811e0036404800d97ce0036005800d89d6003603a800d887e0036055800d888a003608a800d80020036409800d940600365f9800d905e003608f800d941600365fe800d81aa0036287800d8a2200361e9800d98b20036091800d97d6003605a800d83660036228800d845200363c2800d86ea0036130800d82120036107800d801a03260648bfe82472f84091cbf5024709d4091cbe901bd047e2e4800a822b2fb408ac08f022b202408acbe7022b002c08ac4eb022b01d408acbe1022b204c08ac06f022b2fd408ac01d022b02ac08ac001022b16bc08ac473022b045408fc58b023f055c08fc0d517f904565f38115801604560558115803a045621f8115888a04565f68115811e0456404811589d6045603a811597c20456037811597ea045613a811597d204562d7811588e6045608a811f97ce047e155811f8836047e1c0811f820e047613180d6822b2fb408ac08f022b202408acbe7022b002c08ac4eb022b01d408acbe1022b01bc08acbf5022b02ac08ac001022b204c08ac473022b20bc08ac01d022b2ff408ac4ff022b2d2c048cbe70123138c21a408f803a10ba044cbe7011316bc044c39d01130e04044c091011306d4246406f97da01be5f3806f801601be000806f89d201be03780899012022640980898ce602262f18089833202260d98089820602261e4808997e6022650180d080df10bc00ec00b003b22741b04015888e005627485cc801f0784007cbe7001f002c007c00f002b005400ec88d003b282400ec001003b17cc00ec5af003b2a6400ec3d7003b0efc3954015802a00765f6801d801600760ba876c802b2f9c00ac19f002b0ee400ac015003b16d4005401597ce00560cf80158772005600e801597d200560078015913e00560008015802a01be404806f86f601be48e806f8176065200acbe7002b002c00ac867002b096c00ac0ab002b0a1400ac00f002b227c00aca09002b16bc00ac54b002b152400ac001002b13ac00ac271002b01d400ac23b002b01bc00acbf5002b1ecc00ac7bd002b01ec00a401d97ce00760cf801d801e0076504801d8016007644f801d97ce0076055801d873a2a62007cbe7001f067c007c01d001f05d4007cbed001f2f9c007c00b001f02ac007c00f01132fac044c12301130004044c43501130ee4044c11d01131524044cbe90113221c044c15901130224047c8d5011f2364047c65d011f082c047c3bd0b3d0076000801d865600765f3801d815600761cb801d801e0076005801d811e00760cf801c81871504187401d97d600765f3801d8156007621a801d823a00765f4801d861e007600e8bfc811f2f9c047c19f011f2f9c047c0ab011f0e5c047c00b011f003c047cbeb011f048c047c001011f10d4047c3b9011f0474047c549011f2fa4047c887011f0c3c047cb51011f2ff4047c3bd011f165c047c20b011f145c3a9400f8002003e007808f97da023e0ba832a801f2f9c007c0ab001f003c047ca0b011f0e5c047ca03011f05d4047cbf3011f047c047c19f011f2f9c047c0ab011f037c047cbe9011f012c047c293011f0a74047c4b50419003e5f3800f801e023e08a808f97d2023e0cf808f9196023e443808f811e030e5f380c38156) (ReplayFast.packedGroup 6 0x3e5f9800f9532003e000800f801e0076404801d905e007600e802597fa0096012802797d6009e013802d8a2e00b6296802d91b200b62e7802d97d200b609b802d826208da013c007004f0034013cc9711a900965fe802582ea009664b84f6803b05d400ecbed003b202400ec4eb003b2f9c00ec549003b02ac00ec44f003b02d400ec1fd003b2fac00ec0df17d1003e006800f82ea003e003800f992e0df2006c00b001b0d84006c007001b2a7c006cbf3001b2a64006cbe7001b02ac006c00b001b0004006c82f001b003c006c00d003b162c00ec01b17f90036007800d803a0036404800d97ce0036005800d89d6003603a800d97c20036000800d800e00363ef800d9532003654f800d97e60036417800d8f4a0036548800d992e0036055800d804a0036016800d8b9a00361d7800d804e00365fe800d801a00de5f48037963a00de2d280378e7e00de3c9803784c600de0d98228801b20bc006c0c7001b282c00640278b2e009e0138bea804b003c012c007004b002c012ca9f004b2fcc012cc97004b2f9c012c0ab004b10fc012c445004b009401bc00b006f2f9c01bc007006f2a7c01bcbf3006f003c01bc001006f2a6401bc82f006f02ac01bc01b17f9009e54c8027953e009e5f98027905e009e00f80279522009e5428027896e009e5f38027804e00de2278037847200de0cc803787b200de1148037906e00de1318586804f2fd4013c809004f13ac013cbe7004f06cc013c229004f20dc013c23b004f1144013c263004f1edc013c07b004f24d4013c743004f2df437e401b97ce006e22c801b8672144a007c001001f001c007c00b001f13ac007c2cd001f2a64007ca9f001f2fcc007c82f001f2f9c007c0ab001f009c007cbfd001f003c00dc517003714b400dc8d10037236400dc097003700e45f4400f800e003e548800f8002003e54c800f803a003e005800f953e003e5f9800f9012003e417800f97ce003e2a4800f804e003e5fe800f8f26003e2a5800f89d6003e166800f878a003e3ef800f8f4a003e64b800f8156003e007801b805a006e01b801b8f62006e416801b80e2006e00d803d80a600f65f4803d9416030a01cca9f00732fcc01cc0c70073282c2f64037800e00de64b8752801f2ff4007c00f006f2fa401bc0c3006f2c7401bc5a5006f27e401bc81510dd009e00e8027800e009e5f380278016009e2a48027953e009e5f980278002009e54c8027905e009e0558027889e009e0cc8027906e009e0318292804b2f9c012c381004b0474416401d80160076003801d992e05a200dca9f00372fcc00dc3c900372fd400dc3c500370f4c00dc6e900371a3c00dc2990037186c00dc00500372fac00dc4f50037009400dcbe1003717b400dc6770037024c00dc0730e49003e055800f893e20b2003cbe7000f02ac003c00b000f0004003c01d000f001c007c175001f2fb4007c027001f2024007c813001f13ac007c00f0037235400dc58b00372ff400dc01b006f173401bc65d006f1dcc01bcbe9006f024401bc75b006f0ce401bc44f006f20bc01bc46317e5006e275801b97ce006e000801b888e006e0a3801b97ea006e2bc801b8476006e00d803780ae00de0d9803787a22fca007c007001f05d4007cbed001f009c007c813001f0074007cbe7001f02ac007c00b001f0004007c541001f1524007c463001f2d4c007cbf3001f0ef4007c82f001f00dc007c517001f003c01cc8cb0073234401ccbfd007301542274037803a00de46a8006804f001c013c01d0fd5003e5f5800f8a2e003e2a0800f8a92003e2a5800f96a6003e1de800f902e003e46c800f8a5a003e5f4800f809e003e2ce81ea800f0074003cbe7000f02ac003c00b000f0004003c007001f003c013c483004f0d84013c195004f23fc013c813004f13ac013c339004f00dc013ca0b004f280c013c659004f041c013c35f004f2fcc013c039004f0124013c82f004f01c4013c027007b2ff401ec03d00cf00b4033c0c700cf0b64033c07f00cf0f14033c50100cf0664033c1d100cf0a4c033c7690fa500f65f3803d815600f621f803d888a00f624f803d97d200f658e803d81ae00f6131803d8ea20e02013c4eb004f1dd4013c50f004f06640134037801600de5f38037800e00de0558037801e00de19c803789d600de1b08037902600de47f8037806e00f6000803d832a00f600e803d8b5e00f61ce803d870200f60cc803d84c600f601e806780ce01be2e6806f875e01be163806f8ad601be21b806f877e01be0ab806f830a112a033c44700cf10fc033c44500cf0eec033cbf500cf1cac033c0d700cf2fcc033c3d517f900f65f3803d801600f61b0803d89d600f6409803d815600f641680d0801f2f9c007c007001f0074007c0ab001f003c01ec00b007b000401ec06f007b2fa401ec03d00cf282c033ca0300cf0464033c65900cf03bc033cbf300cf2f84033c04300cf00e4033c04900cf1e54033c7bf00cf06d4033c76b00cf1ddc033c47900cf177c033c45900cf10d4033c29300cf061c033c067011308c4044c5490113018c044c7b101130024044c35f01132d4c044c0270113085c044c07f01130ef4044c35b0113126424a403d80de00f65f4803d97ce00f6003803d803a00f6055803d801e00f6005803d8b5e00f61ce803d870200f60da803d8f7e)) (q (ReplayFast.packedGroup 6 0x1aec026c24b009b008c026c86f009b0884026c20d009b2c1c026c761009b013418d407f806201fe030807f97fa01fe301807f800201fe2ad807f8c7601fe28b807f8a8601fe5f4807f8aba01fe1c4807f80fe02465f58091915a024625f809181222f8203fcbe900ff22c403fc25700ff070c03fc81f00ff031409f40618a8201865fb80618ab6018631d80619592018655e80618062018647d80618a2e018647f8061818601865fa80618a86018646c80618a5a0186468806180fe018606b8061973201865f4806197d601860e18061936a018639b80618746018610e806180ea01865f980619416018612580618eae018615e80618442018603080df822e037e20681ce81730efc05cc72b017306b44374031806202e65fe80b9815202e605c80d78722156a05cc57501730efc05cc03101732ff405cc0a90173234405ccbeb0173236405ccbe9017314b405cc5170173151405cc543017300d405cc2bd01730e5405cc813017302e406bc0ad0dd102e61f580b9874602e607e80b98a6a02e60378bf680631604018c0310173204c1ca40318a8200c62ad80318c7600c605480318a2e00c606b8031973a00c61c48031880e00c65c0803187da00c62a280318a8600c6105803181be00c625780318a4200c65f9803181e200c6101803184ca00c601880b9901202e664980b9811a02e640780b987d61e62018c0a90063145c018c0b9006300c402a40df8a82037e2ad80df8c76037e05480df81ae037e5ce80df9702037e2a280df8a86037e28b80df8712037e20380df8c56037e1df80df901e037e39d80df9196022a06bc54101af2fdc06bc55b01af18ec06bc57301af157406bcbe901af02e406bc0a901af204c06bc51701af232c06bc81f02a103565f180d58cee1e9a068c21701a3136c22d402997e600a628a802881932fac064c9eb01931304064c9f70193059420240c78c0211ea061cbd1091102e63a780b999360dea04ecbd106f500f654c803d807a02765678b80807b204c01ec883007b2e0401ec3ed007b2b3401ec81b007b2fd401ec7c7007b208401e40978e32025e0af872281230fb4048cacf01232b3440e4025893a0092047c5c3011f04d4299408991a2247203fc51700ff236403fc8d100ff099c5f4407d875600d203cc1a7041901d62b087c080e30f0c30d406f87da01be275884880cf18ec033c65d1709017e0d987ca808b2fcc022c04500bf0cf43ce405386221d4a027c23b009f139c0fa4049833601260db8216807b01e45f040398c762e1201bc41717d100b62608bf680571e44015c64d087900a62e98bf2800300045fb402789b61d5a00dc531003714bc00dc4e7089d00561168102801f15a45fe400d836a00360cf800d836200361a18be080032f24000400b9166082a003ca0b027900060058001801e0006000800790120d82000c001000f001c006cbed001b05d4195400797ce001e0058007801e001e2758007802a001e00d8007800e0036504800d80020036055800d801a009e0158027813a009e40982ca802b003400acbe7002b02ac00ac027002b0054014c1b508b1009e00780278016009e4048360802b001c00acbe7002b228400aca09002b02ac00ac01b002b003c00ac00d002b002c00ac001002b13ac00ac075002b2f8400ac653002b0054013cbfd004f009c014cbf5005311cc014c2490053055c014c2af00532fa4014c45900530e2c014c1b30053204c01c4027800e009e45080279412009e0008027803e2d2a00acbe7002b002c00ac4eb002b01d400acbe1002b001c00aca09002b02ac00ac01b002b003400ac001002b165c00ac015004f1734013cbf5004f132c013c05f08e5006e5f3801b8036009e0da8027801a009e05584588037003c00dc00b0037006c013c027005300a4016c80906c100a6003802997ce00a64508029941200a60008029801600a60078029815600a6275802980ea00a65f080298ca600a60168029827600a6014803797ea00de239803782ae00e2014c00b0053001c014ca090053003c014c02d005300a424240278036009e5f58027801e009e0058027804e00de4048360804f2f9c013c001004f002c013c007004f2284013ca09004f13ac013c075004f2f84013c653004f13dc013c027006f2fd401bc473006f00dc01ec157007b11f401ec4a5007306e401cc07b007305b439b4037801e00de016800a804f001c013c8a1004f2824013c001004f007c5a5401b97fa006e013801b801a006e5f3801b8016006e003801b9412006e000801b801e006e055801b88b2006e275801b803600de016803789c600de41780378b2600de03e8bf2805b204c1b040278016009e275802797fa009e0068027800e009e50480278016009e5f380278156009e00080278036009e45080278a722d2a007c00b001f13ac0074025882207b200ec28f17cd003e003800f97ce003e450800f9412003e055800f801a003e000800f8492003e5f3800f89921162006c007001b2f9c006c8a1001b2824006c00b001b16bc006ca99001b17cc006c001001b13ac16540078016001e003800d992e003654c800d953e00365f9800d801a003e0ba800f97da003e007801d803a00965fe80258b16235200ec001003b2f9c00ec0ab003b006c417400f97ce003e005800f801a003e0ba800f97da003e003800f953e) (q (ReplayFast.packedGroup 6 0x1f1a09ecbe7027b150c09ec1b30a4901860308bec82772fb409dc2ff0e5904de44f8430819f033c00b413597ee04d65e9872a8267001c5a84131910e0daa092c1f30e25048e5f181238cfa1132090cbf702432f6c090c0010899047e5ed8bf680a70f74029c60d00a717f4029411d800e2f9a08bc4bf022f22b43a9411593da04564fc86d882231e34085408381062ff2086ca271005042e03d810b8cea08ea084c32302130c9c084c3dd02131db4084c017021318ec5c34107911620ca077c0af0525028e5f380a381461c6a014cbf300531bd4014c6ff00530fbc014c029006304b401840e782fe039e0f980e7915a117206dc19901b502de28b80b7816e039e1bc80e78b3a0132072c43b0b99004e5f18013815e004e058801281bf0f0406cc6770341035e0728be8819f16d420c40c991a21d4a063c6a10e4103165df8110812302445f140c3969602e62f682cc813b1eec5f540918c7a1c72047cbcb170101fe1f6807f89d62e12030c813013900f6047853e80630fe431e40218cb62f8a003cbcb000d004e5f0801385ba1c62005cbe300171ac438c40078a82001e00080078062001e01e80078c1e001e5fb80079702001e1f680078016001e1658007800e004e25f80138e3a004e5f0801380f6004e388801387fe004e5fa801394061b92003c541000f0004003cbe3000f156c003cb81000f00c4003c03d000f183c003c0070027002c009c62b00270efc009c73b002707bc009c1bd002718ec009c3ed00270c94009c5450027150c009c013004322f4010c02100c321bc030c82b00c310cc030c82700c32fa4030c8b300c3133c030c07b00c3031c030c27900c32ff4030c23b00c32024030c52d109500862a0802197ee008601e8021806200863078021970200861f68021801600864fc82ca80271504009c00100272f8c009cbf70027156c009cb81002700c4009c03d0027183c009c00b002718ac009c3bf00271cec009c1ef002706f4009c3ed00270b2c009cbeb002722b4009c0f3002722e4009c63d00272ff4009c0c9002706b4009c15100272fcc009c7190027108c009cbf5002706641e0400b8a82002e000800b97c6002e5fb800b8ab6002e31d800b8062002e003800b864a002e307800b8ae6002e257800b97e6002e078800b8026002e5f0800b897e002e030800b801600865f5802181e6008637a86f880170004005cbe300172fdc005c4af00172fcc005c0f10017004c005cbe1001712fc005c06100170214005c021001715cc005c55b001718ec005c0310017001c005c3250017183c005c5450017150c005c8bd001710cc005c4cf0017002c03fc26300ff0a9403fc52d11c5018635d839a80431504010c00100432f8c010c01300432f84010c4bf004315cc010c55b004318ec010c0310043001c010c3250043183c010c5450043150c010c88300432fa4010c27f00430a94010c037004300d4010c04d0043083c010c0dd004303cc010c0550041004e00380138062004e2ad8013864a004e307801380260186441806197d2018615284f480271504009c00100272fdc009c4af00272fcc009c0f1002715cc009cb8100270fb4009c0310027001c009c32500270184009c823002701ec009c7110027202400940618a820186257806197e6018607880618ae601865c0806187da01860188061800e01861928061885601865fa806188aa0186404801380262472019cbf5006703545f0400780c2001e2c180078062001e01e80078c1e001e2a08007800e2e02009c5410027156c009c63b00272e04009c0310027183c009c5450027150c009cb9900272ff4009c0130067101c019c20b0067232c019c2030067151c019c8b3006700cc03fc2650525001e3158007800e2fda030c03100c300f4030c60f00c31504030c00100c32f8c030cb8100c3156c030c20900c30fb4030c07f00c32fd4030c3ff00c32b54030c33700c31fdc030c18900c32fa4030c88300c31dc4030c71900c3209c030c0b900c30fb4030c60f00c30a0c030c0cf00c30184048c4af0123197c5f9407f97ee01fe2a0807f800201fe5f1807f807a01fe5c0807f87da01fe104807f8ab601fe018807f8c1e01fe19b807f884601fe28b807f8fee01fe1c1807f97e601fe078807f80fe024648e80919012024622a809197c2024632f80918122030e06180c5877e031624380c58256031665280c5896e031620e80c5825a031603080c583ca03160c480c583f61cc2061c00101872f8c061cbe1018712fc061c0f10187145c061cbf701871cac061c1bd01871304061c823018704b4061c17d018705e4061c16b01871d7c061c31501871d04061c92b031102463078091884602465f9809181e202465fb80918506024625880918cca02460ec809180f6208a03fc54100ff00c403fc60f00ff0cdc03fc7f700ff2fa4441406187da01863158061896e018616b80618f86018612180618c82018603184ba807b204c01ec03d00c3227448e404d86d22faa01ec67f007b150401ecacf007b2b2401ecabd007b0fb401ec031007b23ec01ec517007b23fc01ec0c3007b2fd401ec001007b2f8c01ec543007b156c01ec63b007b018401ecbfd007b180c01ec07f007b232c01ec03d009b2fac026c3f7009b0a6c026c19f009b2f84026c07b009b1074026c0d9009b21ac026c827009b) (ReplayFast.packedGroup 6 0x5260208149867a1e72044c81301130024044ca9901132274044c82101132fdc044c4f301132f6c044c0890293218c5a94089811205260e08149800205265f481498086052608581498012052602481499026052654c814981b205265fa8149913a05265fb814989e6052605d814997b605263b5814997ce052611d81498292059e0b38183857a060e12b818397d6060e0ba846c829307040a4c339029302bc20e40898382022644e808997ee0226409808989e602260048089953202264108089831a02260218089821602265ed808989be022632880898c9a015e00080578382015e5fb80578afe015e25f80578e32015e2268057825a015e4d2880a80870cbc021c1c100870004021c17300870024021c04900872274021cbf70087204c021c4f300872a64021c0d900872fd4021cbdb008706d4021c4df00871f1c021c18d0087054c021c04300af209c02bc44d00af1c7402bc9a500af26ec02bc80b00af1c4c5a540438fce010e00080438382010e0b0804380f6010e5f980438c1a010e1e480438a76010e02180578112015e3ce805797c2015e19d8057897e015e33380578cea015e0bf80579802015e11f805782a2015e02b830481b3000406cc1c101b3227406ccbf701b313cc06ccbdb01b326bc06cc12301b3113406cc73b01b301ec06cc75f01b30f0406cc67701b3060c06cc23f01b303640a4cbe10293015c0a4c4df02931f1c0a4c1b7029306340a4c153029319b40a4ca2d029328bc0a4cbfd02931834311404997ee0126004804997b6012644e804989a20122044c29f17e501260008049838201261de804997ee012623e80498c1a01261df8049809202265fa8089889a022609180898cee022603d808997c2022627580898e222f9a024c4810093007c024c51d17e50026004804982e601260248089800e2f9a024c00100930704024cbf700932f6c024c47d00930efc024c4eb0093072c024c60b00931644024c0ff00930554024c44d00932fcc024c07b00931204024cbf5009320fc024c67d009319dc024c23f00932f84024c3e900910026305800997ee00260b98009913a0026409800989e600260448009815e00260e280098b220026321800997d60026004814997fa052646c814997d20072004c89d00132fdc004c813001313cc004c1730013182c004c1c500131644004c64300132fac004ca9900130224004c0af00131574004c55900132fa4004cbe700130e3c004c14900131164004c6ef0013193c004c217001306c4004c14d0013137c004c009039b2f840e6c81b039b0f7c0e6c631051907160038be6825326bc226408989d60226000808983820226044812997fa04a644e812997ee04a6409812989e604a65ee81298c1604a609481c58c8607162ac81c58aea07165f581c582aa071638c81c597e6071603d81c597ce07160e281cd836607360d881cd874607361358be0838b07040e2c07b038b0f040e2c247038b2fd40e2c7cd074504a6305812982e604a60e28be68113182c044c17301130224094c1c517cd02260008089838202265fb80898c1602264098089913a0226279808991b202265f4808989d602265ee8089811204a65f58129817604a62b1812982aa04a638c81298e8e04a65f98129825207365f381cd8a5a073617681cd80ea073627c81cd836620ea0b9c173039b05740e6cbd7039b11f40e6c3bf026905ce44e817382ba05ce0e6817382e6073e54c8b4a82e705740b941cd82ba073623e81cd89d6073630681d8839718240e5c4eb0a6d05a65f58169819605a62cd8169843a05a6173816982d2072e40483a483932f9c0e4c007071d071e3938bf6838b001c2c841c180022f8a0dfcbdb081506ee2768bf2835f05640dc41a781e2069e00081a797ce069e0d881a797c2069e25f81a783e2069e0cc81a797ee069e5f181a78e56069e21581a78fba069e1df81a797ea069e1db81a78ad2069e5fe81a7944e069e08681a7825a069e0a7812a80272f9c009c01308b104de09b8bec8343227448e419797da065e17b81978bfe1cb20cac89f032b2a6426441898002062642e8718830f2f24395409b813607aa0c2cbe9030b095c0c2c61b030b00d40c2c2b9030b0c2c0ef40ed81da2fa20becacf02fb2f1c5c04179856e05e63bf803482ef12dc0bbc4af169505d60e28b4a81ab13bc06acbf501ab03540bacbe102eb06c45f3405b87da2e02011c1c100472fa4011c51700471974011c8d90047016c011417382da1caa0b7c6e517e9008e0e08023842e008e5f480238cba008a0b6c41b02d9047608e828882cf31ec0b3416d856a2fca064c0c917d904de404813682d718ec5c340ab800202ae38f8be2802702ac00940318dfe00c20a5c14b17f904c60988bec81b7036c5f340c5910e0312064c89f0191005602b801482d3145c1a2402f805e2fb207bc71501ed025e000809682cb000438c4163913a058e5a58a9882bf00040afcbe302bf10a40afc6ef02bf2f840afc0af02bf044438c41078c16041e2ff8107820e2ff20a6cbe7029b20840a6c7c7029b2f840a6c1b50299025604a85cc82bb282c5fb4159836e1c5a0aacbf702ab280c0ad4051895e0142083cb1d020d05465fb8151934a14aa0a6c0b108b105265f38149836605262a18458828f2ff40a3c5ef028f17c40a3c5590d1504fe3e2813f990a))))) (q (q (q (ReplayFast.packedGroup 6 0xa60048029901200a62758029800a00a644e8029805200b65f5802d805a0116021804581d60116022804b8e32012e03d804b8af2012e387804b892e008a022c001008b0024022cbe7008b13ac022c809008b00b4022c043008b06c4022cbe1008b12fc022c005008b03ac022c029008b2fac022c90f008b12dc022c89d008b02bc022c04500970074025c1f3009707c4025cbe90097012c02ac4af00ab03c45f9404b97d6012e5a9804b85f2012e1de804b963a205a016c001005b0704016c029005b2fac016cbe7005b0024016c813005b2024016c60d005b13ac016c005005b12dc016c89d005b03a4016c007005b152c016c023005b071c016c579005b20dc016cbf3005b01ec016c199005b09e4016cc59005b1c64016c71d005b15ac016c1ad107900a60008029838200a65f38029801200a64878029902200a64028029902600a640480298c1a00a62758029800a00a625b8029913a00a6016802981d200a6003802982ea00a6014804b80f6012e38c804b8e3a012e0d6863c80530704014c001005312dc014c1b900531c44014c3bf00533164014cbe1005300a425f402d800200b60e0802d97ce00b6004802d902600b6404802d8c1a00b6275802d800a00b6021802d81d600b60d8802d97c200b625f802d8dea00b637f802d808a00b638c802d80f600b60dc802d98b200b60168bf2808b0704022cbe7008b13ac022c009008b2024022c043008b06c4022cbe1008b243c022c005008b12dc022c89d008b04b4022c175008b12bc022c9f117e5010e000804388b2010e11d8043815e0aca011c4b70047071c011c3e1074500265fb80098012008e44e802397922472004c005001312dc004c89d0013240c004c0bb001323fc004c00900472f9c011c023008703a4021c54b00872d4c021c3bd00870114021c60d008501163b980458b3a011632e804597d20116374804580fa0ada021c9030087008c021c8ff00870024021c0bb00872f9c021cbf70087118c021cbf300872274021c005008717cc021c9f9008712dc021cb5300870ef4021c1750087152c021c0e9008713ac021c045008709f4021c043009714b4025cbfd0097101c025c389009704e4025c0f900971cec025c04b00ab070402ac00100ab0efc02ac8cb00ab024c02ac05500af0ec406840438382010e00080438046010e481804391fe010e5f380438176010e0048043913a010e00280438be6010e25b804382ea010e5fb8043808a010e13c804396a6010e1de80438a96010e074804389d6010e021805797fa015e20380578712015e04c80578096015e46580578126015e07680578e3a015e1f5883880970ef440b4045800201160e0804593f2011627a804597c2011625f80458126011641484ce80870314021c8d1008714b4021cbeb0087026c26740238176008e481802391fe008e02280238012008e0218022808b1d6c022c5a90091008e0028023808a008e30680238002008e38c8023800a008e275802380f6008a024cbe700931d6c024c7db103d01160ff815e80470704011c00100472f9c011cbf7004702ac011c17f00471c64011c75f0047025c011c8ff0047240c011c4b700472274011c7c700471efc011c18d0047054c011c1610047008c022cc01008b02fc022c013008b06c4022cbe1008b195c022c021008b19d4022cbf3008b2fd4022c0a5008b08fc022c3c9008b2fac022c103008b04bc3d140439206010e47f804397ce010e0028043896e010e44e8043815e010e327804388b2010e37780438672010e1c080438332010e0d880438f8e010e3df80438a5a010e5f08043831a010e0a9804397fa010e32b80438ca2010e316804397e6010e02b877480470004011cbe7004712dc011c89d00471c64011c75f0047004c011c0eb004707fc011c1b10047085c011c7bf00472f84011c49902f50026000800997ce00262758009800e002600480238ebe008e327871880132f9c004c00700130024011cbe900471d6c011c0050047008c021c7730ead008e004802397d2008e00280238af6008e5f38023800e008e05d80238046010e46880438a5a010e3b1804381fa0e7a011cbe70047001c011c60b004713ac011c5cd00470024011c005004715ec011c0bb00472ff4011cbf700470e24011c4070047008c021c13500871cdc021c12700872fd4021c4410115008e5018023895e2fca004c005001315ec004cbe7001302ec004c60b00132274004c65d0013232c004c8d90013207c004cbf700130024011ca0300472fcc011c4a90415002625b800996ae00262588660800b13ac002c001000b0704002cbf7000b2f6c002c005001311f4004c60d00130efc004c15500131134004cbf300131204004cbf500130f04004c67700132f84004c1b117cd001600080058382001604480058086001600480058092001640980059532001606c800597ea001644e800597ee0016279800597b600160b980058afe00163f3800597e60016022800597c200160858005897e001638c800588da00160578005809600163568005825a00165f5800597ce00162cc8005800a008e38180238352008e5f480238146008e1f1802382d2008e1068023820e008a022c7e70089022602480899026022654c808982e60226044814981b205265fa814997c205265fb814997b605263f3814997e6) (ReplayFast.packedGroup 6 0xd601f803585be00d6016803597d200d601a803a80b72f2402dc07700b7019c02dc02d00b702bc02dc06500b701d402dc0cf00b72e0402dcbe100b70c9402dc3ed00b7016c03fc7ef00ff0574395403f805a00fe057803f80ce00fe03b803f85ee00fe5fe803f97ee00fe5db803f80ca00fe03a803f970200fe383803f97c200fe1f6803f80fa00fe067803f807e01fe02d807f864a01fe09a807f82ba040203ec1c100fb2fdc03ec6b100fb1a8403ec8e5018d01e60cf8be680ef019403bc33300ef001c5f34075838201d6356807597ce01d600380ce80cb00b4032c0af0ddd00b6000802d80ce00b65fb802d8e3200b603d802d805a01965e780658ede01962568b80805b183c016c4b1005b00b4032cbf500cb13bc032c06500eb2fdc03ac48100eb2fcc03ac70500eb2f240ec402d800200b638c802d805a01d61f6807580ce01d63758bf680cf019c03ac54117cd019e0e080678002019e5f380678dde019e2148067833e019e057806797c2019e088871880b700fc02dc4b100b7213c02dc16d05410126000871880870014396403984c60e02018c0310073049c5fa4031877e00c6301803189d200c62728031884600c6299803197e600c622780318c0600c65e4803181e200c65018031806e00c6342803183ce00c60028031800200c60e08031832e00c65f58031807200c65f08031806212fa01cc541007302c432a4037911600de44e803782762fa201ac4b1006b00fc01ac0790f290036006803594122fda019cbeb00670e3c019c5c3006715ac1cf401989d6016a006c001001b2f9c006c89f001b003400cc7530033145c00cc0490033001c00cc01900672fac019c46500670324019cbe900672ff4019c601006700d4019c4ef006700e40194035809200d644f8035801a00d60308035803200d65f58035819200d65fe80358c0200d6232803597d200d63a980358c8600d65f38035800e00d628b8035806a00de299803783ae00de27f8037894600de3ab803782f200de07080da806b0efc09a40198092006644f8019801a00660308019826e00663a9801980ce006601a801997fa00663008018806b003401acbe7006b012401ac007006b227c01ac753006b145c01ac3e5006b14b401acbe9006b0e0401ac13d006b038401ac037006b00d4021c379008701d4021c0c9015900660e0801997ce0066003801985120066000801997ce006602180198e320066271801980f60062033c00100cf0724033cbe700cf001c033c51700cf0fb4033c0d500cf136c033c4e700cf0a44033c52500cf14b4033cbe900cf019c0a54039800200e65fe803989b600e6273803980fe00e64568039892600e6057803982e200e610b80398ace00e2024c00100932f9c024c89f00930034024c7530093145c024c07d009301dc024c04901132ff4044c0c901130f94044c52d01132fac044cbe901131494044c38101130354044c0e1011302e4044c8550069012603e804997ce012644f8049801a01263a980498a2e012602480898112025e1f280978a5a025e01a809781c20e02024c077009301f4024c89f00930034024c06100931d4c024c51700930ef4024cb4d009312dc024c5ed009314c4024c01b00931774024408980ee022603e8089913e022600680898ea6022628b80898112025e465809797d6025e1c780978072030a044c077011301f4044c89f01130034044c06101131d4c044c51701132fa4044c089012f12dc04bc5ed012f02e404bc531012f006c04bc4db012f139c04bc0db012f03840bc4089913e2d2a01cc3ed0073139c01cc4eb007300e41054077913e01de00680778ea601de5a88077817a01de04480778bfa01da044c1c10113227c044cb5101130ef4044c00d011310c4044cb4b01131ed4044c061011317b4044cbe701131d4c044c5170113016c044c1d701132ff4044c3e5011101f644f807d801a01f6030807d8ea601f65f3807d826601f62f9807d969601f62f6807d80fa025e2de809780b6025e0eb807681131c1c044c09f011314b4044c0c701130d3401a407d913e01f6061807d8b8e0332006c1c1001b0004006c099001b0224006c60f001b01f4006cbe7001b04d4006c00d012f202404bc1b1012f2f8404bc6ad012f008404bc09702c90036006809b8112026e307809b913e026e48e809b8a2e0cda04cc07d01332f9c04cc81303290036044800d80fa00365f3800d826a0036006809997ce02660e080998002026619480998362026608e809997c2026638c8099804202663d4809780f6025e0958bf48113227c044c089012f183404bc605012f2ff4045c70d16a102260028089913e033203ec07d0113004c044cbe70113227c044c13301130224045c60d01171814045c70d17f9022644f80899696022654c80898be6022616580898b8e033203ecbe700fb001c009407797fa01de5d0873680af0efc09a405583ae2ff2025c1c100970004025c14f00971c64025c7f5047500b606f81c080530004014c12917ed001644e8005800a00a625b8029801200a64878029805200b60168b4a808b0efc395402d97ce00b6003802d8c1a00b6275802d800a00b6004802d902600b6014802d921e00b6251802d895e00b6404802d808600b60cc802d8eae00b601680458b9a01160d38bf2805b15ac016c593005b01dc5fe40298002)) (q (ReplayFast.packedGroup 6 0x2b200ac293002b02bc00ac0b1002b2f8400ac11101d90036003800d83420036404800d801a00565f0801587da0056010801597ea005600a802380aa008e5f5802380a2008e035802380b2008e44e80238152008e00280238e0e008e05680238172008e5c3802382d6008e25e8023847e008e02780238366008e1088023804601765fb805d806601765f9805d81420176240805d8a12017607f805d8a1a0176194805d82120176043805d830a01761fa805d963a0176187805d944e01761b3805d93f2017606680d680b32c440d040558152015600280f2802b2f8400acbfd002b0054028c1a100a32fac028c81300a30684028cbf7006b008401acbf5006b001c01ac809006b0fb401ac165006b02e401ac0c7006b013c01ac569006b1eb401ac03317e500565fe8015804200565fa801583420056404801587da005601a801597ee005606a801582ca005605c801580ae00560638015847e00560d98015802a014630280a8806b2c440d0403397b6118a013c111006900760ab801d96a200760bb801d9726015200dcbcb0037068400dc5170037001c00dc89d003710bc00dc16b00372e1c00dc3370037181400dcbfd00371c1c00dcb930037236400dc36300372fa400dc119003727b400dc9f90037033400dcbe10037031404f400f97ce001e003889c80132d945c340078036001e00480078c12001e30080078c1e001e636800797fa001e3a9800789ee001e5f5800780c2001e00780079012001e2968007800e007603d801d809e0076065801d8166007646c801d97d200762b0801d8ec600760ea801d8a2e007615f801d8812007600e802781d6009e11f80278a6a009e5fa80278436009e1e78070803b0fb40474007800e00762dc838080372f4c5fb400f913a003e5fb800f97a6003e1bd800f8c1e0026004800f8ea6003e002801a8013001c004c009001f0ecc007c013001f0e04007c059001f14b4007c01d001f2fd4007c027001f1b94007c11d001d009e5fe802797ee009e50180278e56009e2a78027877e136200ec009003b0264007c00f01d10026003800997ee00260098009836200265f08009815a002600780098e5600260de80098e7600260f8800981b200265fa800989de0026004801d884600765018bf280132fdc004c0070013003c004c1bd0013004c004c1b100132f84004c0ad00131cec004c1f100130364004cbf5001313bc004c72b0013067c004c1b300130664004c1b50013204c004ca99001318cc004c37b0013002400ec657003b024c00ec06f003b2fcc00ecbeb003b2ff400ec0b500a1003e003800f97ee003e009800f8332003e1df800f803a003e409800f935e003e4da800f86f6003e004800f97ea003e5f9800f80de003e277800f801e014200ec007003b004c00ec1b3003b066400ec517003b009c00ec569003b2ff400ec8d1003b14b400ec06f003b13ac019401b803a006e5f5801b80ba006e5f0801b81e6006a02ec00700bb06c4009401b97fa006e00e801b97d6006e5fb801b8342006e404801b9026006e003801b815a006e049801b826a006e1df801b80ba006e5fa801b8376006e257801b8026006e0cc801a80bb0efc02ec00700bb13bc02ec12b00bb139402ec53300bb023402ec07b00bb15a402ec44f00bb018c0c4401d97ee00760d0801d8ea60076404801d90260076003801d8026007600e805d80ba048e0e481238362048e0d981238ad2048e091812d85ee04b65f0812d828e04b6013812d80ea04b6033812d87fa063a02ecbfd00bb04b402ec01d00bb03cc5f5401d97ee00760d0801d800e0076009801d836200765f0801d836600760cc801d90260076091801d815e007603a801d80ce007600e805d83c601765f4805d8e76017602e812f877e009a091cbf702470684091c1b102472f84091c1b302470664091c8130247048c097c021025f1f2c097cbf5025f125c097c4ef025f108c097c843059501be468806f97d601be296806f8a2e01be5fb806f82d601be5c3806f970201be037812f838604be5cc812f843a04be39d812f8eae04be1df812f961e14ba096c007025b2024096c3b3025b0684096c52d0701009e2998027804e14c2094cbed025320241bd405f908e2fda027c215009f017c027412380f600d208ec07f17c100060008718822304440e041178f1a0702086c0010219045600081148217000408b41078002048a081c0010899040641481c081fb08cc0e0400b8002002a010c001004102460008090809b01340e040b7816e070207cc83f038103b6000871881d71dc40e040e980021132070c00108d9037e000840480e701cc0e040db8002209a06cc00110190356000812e81a3202c0e040cd90560702064c00109a9031e16e81c0818b04b40e040bf80021ea2049c093038102f600083b0817310740e040ad800212fa055c6670381028e33781c0813f00043a3409b8de2070204cc67d0381025e33b81c0811331fc0e0407f8cea070203cc6b1038101de35081c080eb1aec0e040678d4e0702032c6ad0381016e37d81c0807f1bfc0e0403b80021c7201ac0010e3100b65fb802d80ee00b605d802d80ce00b6016803580f200d6057803580b600d65f38035852600d61318035807600d60e08035805a00d6356803597c200d65f380358d6200d6371803480771b043fb40358382) (ReplayFast.packedGroup 6 0x365c0800d87da00360b5800d80f600363af800d84760036388800d865e00365f0800d812e0036044800d815a00365fa800d801a007e080801f803e011605d804591fe01163c0804580a62fa2004cb8100130fb4004c00b0013002400b40238002008e44e80238036008e5c0802387da008e0b180239696008e25b82ca802f035400bc7fd008900060b58001802e00060118001803600065fb800197020006005800194120006395800180960006000804d80f601364c1804d97ea01365f3804d82560862025cbf700972e1c025c02300972824025c737009707bc025c01b009701e4025c077009701f4025c8b700972ff4025c51b009704ec5f4402382d6008e011804b802e012e025804d8e0e01f2025c02300972fdc025c16b0097005c025c077009701e4025c01b0097012c026c6e1009b2224026c737009b130c5f4404b97ce012e011804b815e012e0b5804b802e012e032804b97c2012e0d8804b8526012e131804b8666012e03b804b80f2012e5fb804b970e012e05d804b8dba012e1c1804b97d2012e139804b81fa012e45b86108047002c011c01b00472fdc011cb81004705ac011cbe70047005c011c001004701ec011ca0900471cac011c983004703045fa401b8c1e006e5fb801b82d6006e302801b97fa006e383801b97ce006e00d802380fa008e00b8023913a008e19480238116008e0398022803705ac00dc01b00972274025c8a1002d006e5fb801b9702006e1f6801b8016006e302801b97fa006e5f3801b82d6006e000801b80f6006e388801b8096006e00b801b8652006e006801b91fe006a025cbf700970fcc025ca090e19002e0058be6808b024c022c115008b1ccc011c11917c1002e5c0800b80ae002e025800b80b2002e44e800b80ba002e00580239012008e026802396a6008e1de80238342008e05d802382fa008e00c80238046011656b8045958601163f98045852a01160408045808a013e5f4804f8ec6013e15e804f856e013e194804f84b2013e5fe804f81ba013e299804f88b6013e2b4845880970174025c0190097002c025c3ff00972284025cb8100971fb4025cad700972b0c025c04f00971324025c11b00972d2c025c4c500971b7c025405d80460176005805d80ae0176003805d80b2017602e8069803201a619980698c1e01a62978069896e01a65c080698fda01a63f9806981ee04fa02ecacf1701008e1df802387fe008e5fa80238792008e5fb802397e6008e501872a8017008c005cb810017015c005c02d00170ffc005cbf500170fb4005cacf00171fd4005c8a10017191c005cbf3001712d4005402380ae008e016802387fe008e5fa802380b2008e4048023913a008e5fb80239702008e5c3802382d6008e3fa80238046017600d805d8e66017606d805d824a2d2a02cc16b002d015e5f68057913a015e5f680579012015e2178bf680ab02640484053915e1e6a028c0990075013e00c804f8252013e028804f809e014e30683fe809f2fdc027c04f00a71f7c081405180a2014e5fa8053953e014e5f980539532014e1e480538252014e25b805388fa014e026805382d6005a028cbf500a3013c028ca9900a32a7c028cbf300a312dc005c3c90017075c005cbfd00172fdc005ca090017036c005c00b0f41013e54f804f97e6013e03f804f8132013e2018bf4809b04a4026c005009b0114026c329009b007c026cbf7009b228c5fa4045800a011600d8bf680472f24011c01f0047005c011c32900350086124802197922fda009cbe70027221c009cbf300272fdc009c0230027280c009c02100272fd4009c4ef0027015c009c1d7002717cc009402397ee008e501842c8043067c010cbf3004306c4010cbe10043195c010c887004306d4010ca9f00431f0c010ca03004301a4010c2c500430114010cb4d00432fd4010cbfd0043218c010c4ef004315a4010c0a9004318142994015802a00860028021823e0e5200acbcb002b001400ac021002b152c00ac549002b02a400ac517002b0054011c199004706c4011c27900472f84011c023009b04c4026c8d1009b2fa4026c09d009b085c026c2bf009b1ba4026c0d3009b1674026c04d0159008e0028023800e008e011804f89d6013e44e804f97fa013e2fe804f8ad2013e5fb804f8186013e4178842802b001400ac0a9002b202400ac007002b008c00ac4eb002b227400ac021002b152400ac837002b08ec00ac07b002b0054027cbfd009f17f4027cbf7009f030c027c9f9009f280c027c9ed009f2fcc027c301009f02d4027c44f009f2fac027c063009f03bc0644015800a0056098801591a20052011cbd701c500565f4801597d6005612b801480432f2c010c89d004313ac010c005004302a4010c395004300bc010c81300431f94010cbe10043004c010c1b300430084011c3810047014c011c52d0047013c011cbfd00470224011c569004714cc011c3bf024100860d980218fca00865f080218a2e00860028021815e008613b8021809e00862fe802197fa0086098802191a200865f48021804600861cf802180420afa027c4eb009f2fdc027c049009f01ec027c097009f06e4027cbf5009f0efc027c3c9009f210c39540238366008e0cc80238a2e008e04e8023842e008e32e802397d2008e15f8023870200860698021836200865f08021816e))) (q (q (ReplayFast.packedGroup 6 0xd65928b56805f2fdc017c0ad005f03a4017c05b005f026c017c9a5005f26ec017c5bb005f3004014c8070299008e011802980222faa011c02100472ff4011c00f032d00865fb80219792000200ccbe7003315043f2401180222fda009cbf700232f9c008cbc900230044009cbed0027005400040118022004e01a801397c2004e05880138022004e5e480138052004e00980198176006601a801997c200660d880198002006601780198046006600c802181260086010803b830e00ee3f2803b886a00ee19c803b877e00ee2e4803b8aa600ee5f4803b8dba00ee0fe803b894200f2017c1b1005f00ec017c0b1005f1f84017c293005f098c017c2c90ea900a65e48029805e00a6306800080232f24008c1a500230644008c9ed00230044014c02f00531814014cbfd0f4100465e48011802200a65f68029802a0002008cbc900230004008c02300232f24008c013002300a4008c4b7002302ec008c9ed002300e4008c2ff00232fa4008cb25002300445aa4039834600e60c88039834a00e65fe803996ba020a014cbc9005327b4014c2cb00530fb4014c4eb0db5008e0148023817e008e5fb8023807e008e5f680239792008e02280238052008e01a80238322008e0d28023808e008e00980238176008e5f380239532008e1d98023815a008e3d080238e6e008e042802397fa008e0f3802385fe008e01180398072012e01b861080532fdc014cbc900531f9c014cbe700532fdc014cbc900532fcc014c403005300a45fa404797ee011e5f380478e0a011e4f680478126011e5f98047806a011e0288452808b2fdc022cbc9008b0004022c03f008b18345f64029813200a201fcbe7007f2fdc01fcbc9007f0054000403580fe0382011c0cf004715045aa401f8b2a007e07a837e800b007c002cbed000b0014011c3dd00471834000401f800a007e1ee801f97ce007e00a8000800b2f9c002c005003f2fd400fc023003f00d400fc001003f005400fcbed003f064c00fc1ab003f04ec00fc043003f00cc00fcbfd003f02ec00fcbeb003f2d7400fcbf7003f0f3400fc1e3003f280c00fc523003f2fcc00fc047003d00d65e48bf680472f9c011c00500472fd4011c193004706ac011cbf700472f24011c00100470054011c54900472fb4011c13b0047010c011c03300472ff4011c0bb00472fac011c1e300472dac011c523003f2f9c00fc4fb003f03c400fc73b003f2fcc00fc3f1003f100c00fc199003f07f400fc111003f02bc024401d978e0002005cbb3000100165fb80059792001600f800580460016002800b8c1a002e005801d8076007601f801d97d60076178872c8017008c005c01f00170074005c60d0017002c01ac4eb006b2fdc01ac07b006b025c01ac0f9006b2f8401ac19b006b056401ac1af006b0efc01ac319006b1cec01aca21006b2ff401ac2ff006b17e40a1401d8046007600f801d803a00d65fe803585fe00d600287fe80472fdc011cbc90001007e5fb801f97da007e00f802397a6000200fcbed003f00545f3400b97ee002e005801f97da007e028801f83e6007e464801f802a2f9a005c01f00172fdc005cbc90015007e00f80238326008e0d18023804600ce002803385e21cb2011c05517d5007e1ee801f8c1a002e0ce800b83e6002a00ec1ab003b064c00ecbf7003b26bc23a400980f6002604b800880372fcc00dc4e90289004e39680139796004e00080138e5a004e00a8be680230044009c4af00272fcc009c70500271504009c3b300270044009c655002712bc009cbf30027128c009c4970027135c009c44f00271f74009c53300270efc009c7150e55004600880138a82004e00a80138766004e00d8013802600765fe801d8e5a00765f9801d883600762c8801d8ab200762f3801d8caa007626b801d8a6e007629d801d97aa055a00dc09300371c1400dc0ad0037014400dc16f17c1004e1d980138a82004e2428013877e004e23b801397e6004e20d8013977a004e2c880138e6e004e086801397c2004e02080138542004e2d680138a5e004e089801389ae1952008ca0300232f240ad400d97922fda005c099007500263888be0800f00443cf400197ce000600480018002001e5c38007800e002e01d800b915a02a2003c009000f001c005c00100172fb4005cbf700172e04005c3ed00172e1c005c03300172274005c0eb00172fcc005c10b08a50026000800997da002644e800997d60026005800997ce0026000800997da0026003800997ee00265c0800987da00261bd80098ea6002628b8009801200360b2800d80f60036075800d8476003611f800d97ea00360d9800d83620036019800d80c200361d1800d97c200365f9800d806a00363d6800d97fa0036087800d81fe0036296800d91b20af2004c00100132fdc004cbed00130dec004c7530013062c004c51700132f9c004c00700132e04004c3ed00130824004c16b00132e1c004c00b00130024006c121001b036c006c03b001b2c34006c1f3001b06fc006c713001b1c34006c01d001b2ff4006c01301cd002603d8009811200262c7823a800f0004003cbed000f001c5f3400180020026004800d800e2f9a004c00100132fdc004c01b00132e1c004cbe70013008c004c9ed001327e4004c009001b2fac006c00d003f036c00fc12500750036005800d913a) (ReplayFast.packedGroup 6 0x2fd4007c05f001f012c007c15d001f2f8400b40078036001e5fe800797ee001e5de80078086001e01d80078066001e5f580078072001e2018007800a001e06280078066001e5f580078086001e01d800797ee001e00880079532001e01a800781aa001e0138007801e001e0708007830e001e0da8007833e001e37380078042001e3178007800e009658687c48037004400dc02517e5005e058801789ea005e020801785320412008c04d002300bc008cbfd002300fc008c03b002313ac008cbf700232ef4008c0090023008c008cbe900230014008c011002f00cc00bc035002f2fac00bc00f002f005c00dc18700370efc00dc01b008f02bc023c073008f0ce4023c1fd008f14f45f0401b8dce006e024801b9302006e03d8046801f2fac007cbfd001f2ef4007c083001f0694007400997ee00260178009803600263ef800997ea00260838009801203a2026c00b17f90116022800a8097025c025c0c5009101165fb804589d601160178045914201165048045979201161248044808f04ac5fa4045941201165e4802c803f2a6400fcbbb0045005e00b801e800f001c00f4015802a122a021c0150e5900fe021801e807b005409d403b8176007a01ac6dd003d00ce00a838a806317fc00f402f8c1a007a001c00316a500b60018b4a8057000c5a740298fca2f9a012cbc70fcd006e00f801b8c1a006e54f801a8023007c008c60d00230044012c03317d5008e0018644803312ac00c4021979e2e3200fcbed002b005400fcbdb17ed00560008015802a2f9a00cc0c70091003e07d80de80070084001cbf70007007c001cbbd0007003c001cbed0007182c001c00300332fa400cc00500330064011c07300472f9c011c023004b1504012c049004b2fd4012c75b004b01b4012c07b004b01fc012c117004b00d4012cbf3004b106c012c6b9004b13e4012c029004b1cdc012c72b004b28cc012c3bf004b00ac012c20f004b158c012c025005b1644016c217005b1ba4016c40f005b0dbc016c3ad005b050411f402b97ea00ae072802b8876029a014c02100532fdc014c01f00532ef4014c00f00532fb4014c60b0053008c014cbf500530064014c00300532fa4014c005005301cc014cbe700530124014c07f005301ec014c03500532fcc014c4f900531ae4014c11700531504014c06d00531d6c014c095005310ec014c20f00530094014c03b042d0066010801997c20062001c0210007008c001cbf5000713ec001cbe700072fdc001c01f00072ef4001c00f00072fb4001c02d0007182c001c01900072f84001c00300531cdc014c72b00530f34014c07300530124014c07b005301fc014c12b00532a6401540038042000e5fb8003803e000e5de8003801e000e5f680038032000e5f080038046000e5fa800389f6000e5f380038a82000e58e8003805a000e44580038c16000e5a280039406000e5f9800385fa000e35c80038056000e39d8003800600a60188029904200a6014802f8f2200ba018c39300632c0c018c0bb00630e0c5d84029804200a65fb8029803e00a65de8029801e00a65f68029803200a65f08029815600a60448029804600a65fa802997ce00a6501802997e600a635c8029800600a60d580298c1600a617e8029805a00a627d8029968a00a601580298e7600a64dd802982a200a64fc8029911600a641080298f2200a2001cbf700070084001c01f00072ef4001c00f00072fb4001c60b0007008c001cbf50007280c001cbf300072f9c001c4fb00071504001c095000710ec001c4f900071c4c001c0730007000c018c0490063083c018c07b006301fc018c025006300c401ec21700772fdc01dc0a5007703545f5402b97ee00ae5de802b82a200ae445802b946200ae510802b80e600ae024802b815600ae051802a80470084011cbf70047007c011cbbd0047003c011cbed0047049c011c73b00472884011c01900472f84011c0730047025c024401f8042007e275801f801e007e5f6801f97fa007e00f802397d2008e17f8332803f008c00fc021003f2fdc00fcbc9003f003c00fcbed003f00b400fc88b003f2f9c00fc541003f2ff400fc5fb003f007c01dc049007701ec01dc7e500772f8401dc09700772fd401dc03500772fcc01dc2fd00772a6401dc09f007700ec01ec093007b065c5f5403b814600ee055803b8e6e00ee3d1803b830200ae2dd802b904200ae403802b8ebe00ae0158c00806b2fdc01acbc9006b1c1401ac7e7006b04ac395403197ce00c60cc8031852200c6031823c8053027c014c88b00530084014cbe700531504014cbf7005300a4018c7130063084c018c737006328a4018c303006316ec018c807104100a604d802981a200a62dd8028803f2fdc00fc021003f2f9c00fc541003f2f2400fc00f003f2fb400fc02d003f02bc00fc64f003f116400fc1b1003f2f8400fc089003f01d400fc067003f03a400fc127003f2fd400fc031003f2a6400fc7e7003f2fcc00fc6b9003f007c01acbe9006b222c01a401f97ee007e010801f97fa007e2fd801f97ce007e2a0801f9792007e007801f97da007e002801f85fe007e2ae801f80da007e389801f8426007e00f845680630084018cbf70063003c018cbed006300c45fe403597ee00d65e4803597ce00d60d8803597c200d60158035805e00d638980358426)) (q (ReplayFast.packedGroup 3 0x2e00a800b97d6002e049800b93f2002e01e800b97d2002e011800b8a96002e275800b8bee002e09c800b8b92002e05e873a800f0014003c001000f00c4003cbf7000f0054003cbeb000f004c003c4eb000f15a4003c44f000f090c003c063000f001c005c0d517c100260008009801a0026275800880072fdc001c02b000732ac001400197ee00065e48000800b0014005c011001700bc00e40078162001e0d88292800b2ff4002c00b000b001c002c00517d1001e5fe8007803e0042002cbfd000b0114002c043000b00ec002cbf7000b0044002cbbd000b0014003c033000f2fac003c039000f006c003c007001f) (q (ReplayFast.packedGroup 2 0xe00280038002000e018800397ee000e00180078012001e00a800797d6001e0068007800e002e0d8800b97c2002e06a802c800f0064003cbe10051000e00080038b6a000e000800397ee000e0048003801a000e2d780039406000e5f98003800a000e01880038a92000e0038003905e000e001800b877a) (ReplayFast.packedGroup 0 0x17ce00060008003800a000e0188003806e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2210000010000000101002010000000000020001000000001101200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2210000010000000101002010000000000020001000000001101200002000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2210000010000000101002010000000000020001000000001101200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 48, 56, 60, 96, 113, 160, 169, 180, 188, 220, 244, 249, 253] 0x2210000010000000101002010000000000020001000000001101200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
