import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a23346584d)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcd593242)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ba354668c5)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe7dc838e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xda1ac32863)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdbdb035e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11d80a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x5)) (.fork (leaf 0x1822844f891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf75e725a)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be3746d85b)) (.fork (leaf 0x18624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb5563234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12b826)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1942a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be35c4f897)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12781e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4780f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11f88e)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda19431845) (leaf 0x12f8ae)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd159b244)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f87d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12a824)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235462855)) (.fork (leaf 0xf21d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2b44e88d)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdedb624c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11e88c)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x6604c)) (.fork (leaf 0x14e29451883) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef25c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437851) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd85a9248)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x11e23445883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb956b236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12c8a8)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1de39c578a7)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744d895) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x128820)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x120890)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x15222414809)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1005f93f0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x131832))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcf597242)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1b235c6a8d3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe9dcc252)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c440871)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdcdb2362)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc05792f0)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x5602c)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf95eb25a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f63746d85b)) (.fork (leaf 0x19224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11b806)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf15db256)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17e2ec4f89b)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4778d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe35bf24e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc758730c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x107169) (leaf 0xff5f725e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235464859)) (.fork (leaf 0x20220438861) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb355f2bc)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17e2844f897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xeddd4254)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc32835) (leaf 0x13583a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17a2d44e895)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe05b924c)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15e2444788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc3d802fe)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2102202402803004)) (.fork (leaf 0x16629c51883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfc5f13e0)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xee1d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b45588d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12581a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f636c6985b)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0xde14427847) (leaf 0xbc5712e0)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844f89d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf55e3258)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b875) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5388)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x12e25449883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xcb58f240)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1025fd260)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3446688d)) (.fork (leaf 0xda1ac3282d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a62cc49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xce595242)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f42e83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10113f) (leaf 0xde1ac33863)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdc5b1360)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbf57723a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf85e925a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc568ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de39c718c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x13224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb6565234)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf05d9256)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc39837) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15422843) (leaf 0x14227c4e89b)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe24e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc6d8623e)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfedf625e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x620bc1682b)) (.fork (leaf 0x1622a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd1d9c336)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043f861) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xecdd2254)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d439835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3345688d)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdfdb824c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc357f23c)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x6a054)) (.fork (leaf 0x16629451883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf025c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c436851) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd95ab248)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x15623445883) (leaf 0x126645274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba56d236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf45e1258)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622bc568ab)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe5dc4250)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x116a2b)) (.fork (leaf 0x1a22c448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0xca58d240)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1161a5) (leaf 0x151872))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1308b0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1da1b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0d416825)) (.fork (leaf 0x15229c52889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x122894)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x138840))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c728e3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeadce252)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f44087d)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdd5b3364)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12e8ac)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469853)) (.fork (leaf 0x108a0f) (leaf 0x133836))) (.fork (.fork (leaf 0x10813d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb8569236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf25dd256)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1da394568a5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc8589310)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xffdf825e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 18 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc35867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x123896)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a859)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb4561234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1be2844f88f) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee5d53a8)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3545a895)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe0dba24c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc4d82302)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2402803004003004)) (.fork (leaf 0x1c62ac51883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfcdf23e2)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b2354698c5)) (.fork (leaf 0xee1cc31833) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xdb5af24a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f636c6589b)) (.fork (leaf 0x1962ac45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023f460881)) (.fork (leaf 0x1822844f899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12d82a)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b839) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe75c738c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x121812)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3346588d)) (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da394718c5)) (.fork (leaf 0x1a626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcdd94242)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x102a03) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da394668c5)) (leaf 0x1de2fc578ab))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a2544681d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x129822)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xea1cc32863)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdc5b124a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11d88a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x85)) (.fork (leaf 0x1c22844f891) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf7de825a)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x18628c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb5d64234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b8a6)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee35c5b897)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe25bd24e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12223c46889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc658523e)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfe5f525e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1da1b42682d) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd1d9c244)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043f879) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12a8a4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1d439855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba3344e88d)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdf5b736c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc2d7e23c)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x6704e)) (.fork (leaf 0x15629451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfb5ef3dc)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437831) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd8daa248)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f636c698cb)) (.fork (leaf 0x13623445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf3de0258)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744d895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x19222424809)) (.fork (leaf 0x1131a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x130830)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2644a893) (leaf 0x140850))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x122814)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xea5cd252)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e440879)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b324a)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5702e)) (.fork (leaf 0x1822844e891) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12e82c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10213d) (leaf 0x1722d41c835)) (.fork (leaf 0x1762b4558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1be36c6985b)) (.fork (leaf 0x15226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x10615d) (leaf 0xf1ddc256)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c63857)) (.fork (leaf 0xee1cc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc7d8830e)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xff5f73ec)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3582f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722c454889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x123816)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xee5d5254)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba3544e895)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe05b9370)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4581300)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfcdf225c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1151d3)) (.fork (leaf 0xea1cc31833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b45582d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x12589a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbcd722e2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023f470881)) (.fork (leaf 0x14227c4e821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf5de4258)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43b859) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1722dc5a8b3)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744a81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16625449883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcbd9031e)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd3f8)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 40 1 4 (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xced96242)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c6b8c7)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe95cb252)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10613f) (leaf 0xee1cc33863)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdcdb224a)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb6d66234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf0dda256)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17a2ec4e89b)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x114a27)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc758723e)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xfedf63ea)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x10616d) (leaf 0x107607262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722a452889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd259d338)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043f841) (leaf 0x11f637270))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4b88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xed5d3254)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1cc32855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2bc4f88f)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdfdb836e)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc357f2fc)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfbdf03de)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b4558a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd9dac248)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f636c6989b)) (.fork (leaf 0x19623445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbbd702de)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf4de2258)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae34c63897)) (.fork (leaf 0x106a0b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2ec568ab)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744a88d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe65c5250)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023846f8a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xcad8e240)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1171a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x101dfc260)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xda19416825)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd0d9a244)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeb5cf252)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc4087f)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12681c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x5d03a)) (.fork (leaf 0x14227448821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfadee25c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10b13d) (leaf 0x20230440841)) (.fork (leaf 0x1762b45582b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd7da8248)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1922a444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8d6a236)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12c828)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3646b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x13683c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x120810)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b452825) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xffdf83ee)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb4d62234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1141fb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d42a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2dc4f897)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1181ed)) (.fork (leaf 0x17627c4d893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe0dba372)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e23c4580f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11f80e)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62cc51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12f82e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe618c29833) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x20238440861)) (.fork (leaf 0x15a2ac5288d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdbdb024a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f636c6585b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c460881)) (.fork (leaf 0x1c22844f899) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12d8aa)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x14685c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce39471863)) (.fork (leaf 0x16625c49883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x121892)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x102dfe3fa)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x272a217c3d3082711b4220441188e2263c4e6440991121022207c305060e083a205c3d910be1026446821a880b272c34e8a710d2d10061e483df13020fba1fcc9cd08de020c0e243f788de11021f7c7d7127a24421f2c8291056085a1f0c44105ff0c0417f820e87b3275442d81a910bd0bb617882ed041d0bce17a82f3041d0f1621483fa87870b341698218878338bc71f42a38546329a1dfc2a319490ec61518ca287470a8c65043a18546327a127c24f17750e4e1278bb8871f093c5db4383849e2ed21bac24f1765095612a8bac86e709545d5436d84aa2ea21b4c255174d0d9e12a8ba484b309645c7436384b22e321b0c25917150d7e12c8b8886bb09645c3434f80162dfa1a4c29316690cbe1498b32865b0a4c598431d85262cba18dc25f16250a2e1458b02862b0a2c580428d851a2bd214ac28d15e5095e572829504ae2b5a189c29515a509c64e08270818f2704063430d87220dfa16fc2fb041d0b6e4e5842905af17f434d42bf93a6107c14282c0857b1f5449e891285771f5449e87fa8573087c28988310a0d0a9e65c8cbb050f0a1c4e942a39936000464e428f826a272a144c9c90cce2944332426396162c3403ec51d00fa2752042c533010a273212ccb8304422e1212acba11746033e30489cb019e182c4e64253977a2efc128c105139218a44e5424f975e08945d840e396e62dc45058b4e8017002c5b08b6e80170a8c0718293166e0a44594828f16320a2c584825304a2095412c8263049e002c71e8e3b1531002e0058aa6849f093c55a426384c62afa12cc2591599095612a8adc84a30944576425385122bea071c2930522097c145828d16962d3459d8b35164a2c9c58e8b1516062bd4153825704a62b5456b8ad1158a038c56142a795ca167c57042a385260a4412f8b5d16be2d3c14b8b47166a2c9c5898b0b14022c3214bcb4f1672282459d4295852a2b0410e8ac2852b094c56242939656088c596429184be0a3c58b425f85220a4c12f825704a62b9c5748ae115aa2b5c5688ac501c22b0a149c28d15ed0a461458b04851f0a3c146828915f10a3e1458b06851b2bbc0018af085172bf410f8afe8513094412f8aea84a309541288ada84ab096412a8aca84b3098c12c8abc84c7098c1448e3b1c722a5a144c00b1549098e1278ab284bf094412b8ad884a309541288ac884ab096412a8aba84b3096412f8e391c6e2a5212fc00b154509661278ab084af09441298ac684a309541288ab884ab095412b8e371c6a2a4a12bc00b154109561278aae84a7094455b825304aa38cc7188a8e84ab002c54e4253849e2aaa128c25104a638d47198a9084a7002c54f4251955a093e4e28aa88017270454d40098012293c005424d80122934005424b8012292c0054247801229240054241801228fc0054007801228bc0054005800a27cc0034225800a27c40034223800a27bc0034003800a27b40034001800227ac0014221800227a4001421f8002279c001421d80022794001421b938e270c4ef4219938a27044ee42179386271c4ed420f938227144ec420d9366002a0fcc9b1001507d64d2800a83db268400541e9932a002a0eac9710015073e4b5800a838325a400541bd8ff2001a0ddc7f7000d06e63fa8006836b1fcc00341a98fe2001a0d3c7ef000d06963f6800683471fac003419d8fd2001a0cac7e7000d064e3e1800283231f04001418f8f7e000a0c6c7bb000505b63dc800282d31edc00141678c3e001a0b2c61d000d058e30d800682c31864003415f8c2e001a0aec615000d056e30980068293184400341478c1e001a0a2c60d000d050e2ec80028283175c00141338baa000a098c5d1000504a62a38006824f151400341258a82001a091c53f000d048629e8006823f14ec003411d8a72001a08dc537000d046629a8006822f1414001411589fe000a089c4fb0005044627c8002821f13cc00340fb89e2001a07cc4ef000d03de276800681eb13ac00340f389d2001a078c4e7000d03be272800681db138c00340eb897a000a074c4bb0005039e25c800281cb12dc00140e38966000a070c4b10005037e00384af0009037600384ad0009036e00384ab0009036600384a90009035e00384a70009035600384a50009034e00184a30001034600184a100010316001849f0001030e001849d00010306001849b000102fe0048499001502ee0048497001502e60048495001502de0048493001502d60048491001502ce2458008815f121400440ad886a0022054c3c50011029e149800481270a440024091851e0012047c28d00090236145800481170a24002408984b20002043c257000101ee12a800080eb0944004407384960022035c0e300090196070800480c7037c002406181ba001202fc0d90009017606b800480b7035400240598126001202bc09100090156047800480a30234002404981160012023c08900090116043800480870194000404180c6000201fc061000100f602f800480770174002403780ae0012018c055000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c3a2cdc59b163d17564ea87d911c2216a178c80d13a105d6050817505e10e7e4ea8399073e27443ec88628b33342c16a8d0c85e3087c17885988ba7310c3978c448ba335744478d5e8b9f272c3ce84db0d391736640823b18fd172e6288c531886311461b8a2d185d172638c89cc8b8f0df4503838685670acc4e845958f3a1d9a2b8c77b0ed110a621489d2884310841f844bf93aa10cc4ea82e507220caa09ec13d139512be445888713c5104e20989d687730ebc1c34363898e202a11dc7a3139e08ec3d489cc8313062c0c4820e869f0ee41a2c5310b490cbe25789d68637272c303847c85c71384162c2c513a50a5e10e84be852717bc4e44291868a352212fc9cd0bfe1ca438e4259906220bc10b425586ae0d4c4f0424f9a160b8c686400b86c6171c127825505162e7c12c832f0636002c12f829105262dfc5c08297069e2cec5b9857116190d3e5898b27069e2cec5b9859516390d3e59a8b2316662d245ac8b6116d50c6e18d8b43069e038c5aa432f869e038c1978b5916da002c5c045c784a62f221b1cbdb17950cb61298bc685170d8c196828d16da0a2c1978b5a865b2df41468b6116d10a361458b5716aa0a5c12b8b3e8517095c18d8b4484af0cb42e385c905160a342e282568b93098c58845c78b362c822e2c9d30b8a2b842708ade8b8b272c570805315bd001e6468007191d170e6638005199117066c483bd1b1516c64e48dd712b637622d1ce0308ba38022d0ce1f049a38821a4ce27001238a2197c31b16920d242cd829116490c6e19785a104c60c6a2d0c59b1645094e4e48bbd04a6273c3178bbe8b3f273430387990e4107c662181f11889166e58d80851639166603880668273130c2c4413593a21ffc46b84c5101501764e5813500ba04e22c9c27d04b5160626486688aff17f434c457d834a0654486450387360e44281858c8a9b153426184be8af316642c645778a96153410b457392262a1448a411f823e049c2d3454790b227520a3c9cb08fa051c34b4545939a071417bc08104310b7e17b82de839b07344e64447888e275a2a1c79d0b49023e1a3808f0699150633189c884a3094431789ce88bb11744eb411b8b52046c29fc5b5043514f63c289c88a770ffc20389e082df05bc0334539812e026c107453787ba0f6c107453593a60ef416445339036209410d452393aa217c5428860823716a408d85a485630f0c158451d90b627520e2c1c50392017c285c1d3043114262e585cd13c5141649f893b127224f410d85c50b8e278a27dcdbf1282370225dc899113e086a259c9d5043614342048860892f06b44fe81b088fb1a4c4e5447188de125a22fc5110b110f7e4e589d3097a109c24d82c1026a023402e821885871b34365813b8ffa085a01dce0908ea382a01ac7370e62278a019c69b14ae1a62017c7810ed100a62308322804f284c09d4025939200cc4e8802f007600d40018029004a009c10e84fb13ae255c242851d08f6274c163845f0586259414385e913a211f44e489d7090a11e4282895708f612cc10d84ad0bca0f7c30389cd02e211c44e8847d13ae1f1c40587fd05f20df2238c2170a22275422d850b126e11c4174844687bf12b44eb84bb07be274425d87c70322202a1efc92f042e08042a5851109f227540bb845b07be142228ec9cb004a13ec01d84bc8a17275c1ef846f089114262248471131a2732282c5b30a2e162c4ea85510701140e28b89d48a030b0c4e944ff97f2303a27ecc4303ae311227dc3b313a513e64e786250ee112c61e9841f07e10f1e43189d48403044c0998216831f0f1c258416d87a610841f8415f93a205b40c7880a828308044e74131828204c20a2c9cd139205140af872089eb17942f044f387e229041fa42db884e0b6a278c119024216aa277cdeb048e37b2276c5e5042d12264e7823709110d6e6ae835b1abd13ae6df8dc1128e252410d44858f021212274c2e9088d0e061c08a3906f9139e6978d448483364c1208d948973383425c44e585f20df2271c3d30881135e51d844889ab1c8c4e644d38792110a25ec9d3084e0b0a25dc4a9095a24ca24ac4951c2d12e624a8e14896f24ec49c89e2877b0ef44e944b58aa2162a259c7a50f3a1eac24489cc8963115c22544af8896289422044a7894e16aa256c9d1036a06ec4044203939e080c51181fe89571e042a7858a895327440ca819d1011129e52b85ac82bb2724331815d0cc110fe092843e82bf058c0af865e887f10fc10d4145828a2722252c54b0a0d11fe2f4821a88f311e4248848508fd128e22d84a182e2111a21fc9d1087e06e4404449f8d8a178224ec45b088d124e4c58492887f049421f449b9396109c21844998d421a944f1449782e2113224ace110496384a0a2c145028e197a249c6070e3112463c0854f0b1112362ab85888917181c4e54489939e060c0ff447991ae11e2098c1310cc104fe09f89ca890b273c3c78177040112063498a750d2911fe2c48a650b0d11f647388d7070111ee4e4866114ea197a23cc8df11ce2754177837e887f06a410d43a98f0210fa05fc3a9017e1052205c40b13a907fe0ff89ce88e71e743b5445f93a60b1c51a82c2858f0b1c4e94445888a275a1b7c24b06de120221fc8d70aba162221dc9cd0196073221ac9cf042205dc102443386b20d5410c44318272) (ReplayFast.packedGroup 6 0x275a38cc9d708b605f4223471593aa116c03883228947128c4eb470d8cae1dcc0c187098f362732383c9d708de11040c2c187030a083a381c079064505be041806d02dd1be601c86f7820e00b237ac55f0c151a5e34b88d3074e275234bc8d913a106360c6819112591a566b48d6b06b635446998d3c8d272754466851c8d1f273c312877b0c1d1a3640d82d513a11a2e18a8d528d1334e46a946819a723532339cd111a4d179e0038cfa8b9b339c67d45c399ce34021d0c3a10b8517166248c5e8b63312463245a386ea30ca2d0cc1d1865166e60e8c3886cf0d9c607457197a22faa129c25317c9127e5e88be489070da434b8d6286d30c5434a8d4e862b0c543498d3a862b0a9c3478d28854f0a9c3468d12854f001c2e68cfc800f0a9c18a8369000e32c2153c2a719d10c5623b83150d1631da23bc42d0d123182216c3e90d02312a1f4c3750ce630d21bac3750b8a307a1bac3670b6230421b3c35d06ea2fea1aec25306ce2f9a129c35d04a62f4a04bc103139e04242b889c880cf087c04b806f0302019a124c63111fa088430185e7093d08be124822e869310b41f4427388ee09ca064c477019108ae241822a84af095c1a4429584ae2d9414a85a116f10d7612b835d0b362d9a277c4ef0b451a6e277869a8b83170434d46f19b7a3722377cdbd1b8d1bb66dd8dc68dd736946d846e99b4a36ba373cd7b07611b7e6ad8d6e8dbb35646b746db9ab635b236ccd591ad91b4e6978d468d8734c46a246b79a0e347235acd091a391ace6838d1e8d63342468f46af871e33ca151cc6b05451aae63682a28d53310462a46a7987e31521c9cc4118ad0dce60b8c288017002c603434996ca0d7212bc34904ae2d021a4cb3d16a50cb670c83488627386470e428b85162fba005c28b00162fc2146c31317a90a2e353832d07260dcc146828b17391a9e1898bd88d3b0c4c5eb43499c360d2224ace0f0929168e6ff85a28d3737f42d145d79bf6175a34ccdf90bad13be6ea84ee8b83374c277450d9b9e14321dfcdcd077d0ec66c383b0874736141d142419b0609042e08d8c848309046cb46979a961a5669b86939a4a1a3e687868d99f217361538ce4871f32dc1c74383996a0e0a1b6ccb306d9170e6578368854f001c2e685c3195a0a9c65e45c38b86332a2e6ccd519ad0a8e63e82a286bf31ec1af431d98f20c721d0cc750629001e34583a1000e31cc2e68c82800f001c648468b98ba1a266238681986219ce60d85c5981a16c65fb837597c60d9e1298bce86bb2ddc14a42538b42094c1ba8367172a2dd41ae425384a62f022d0cb630b372cf45a8426395a2098a1e0cacf04c50d261e083490b4238921a4c3491c590f061e0859b0b42388a2cdc3491c5513be2778de90b62377a277c4ef1be514362868de70b623772286c4ef1be10efe1df8de50b62376a1dfc4ef1bdd0ec61d885c11b210ec61208d9a87470e8c2e08d8e874709046cc438f871e0e8c1538cc48747170c669438f99aa337a1c1c383071e0a9c661438f8b8633421c1ccd519b90db61b68383054e33021c1c5c3199d0db666a8cda86d30da41b682a7197d0db62e18ccc86d3335466c42a385460da42e68c8a86d3001c64c435f877e0d7c2e68c8886bf001c64b431d87620c742e68c86863b001c64a431587460c542e68c84862b001c649431386260e3c1468b9906d90c4e1298bc4852b0a541c1836906be2e5a14ac2531785098e18e859b04c60c5414a83130b8908566f084291bc504e61088215027227220e2c1c513990f864eb846f07c10e7e1ca839e8a0f087c28685068aff272c34f857e8b27087c03680668b0300042c9454d93921a8c2c04509843a153227ac22109e9141610f808300cd05be10f816e894b24e449d85090a09117e2aa845e891f087c25242438476090a181c9d706060fda15dc005057510be21789d68013108c00483b7091d15262c58a5b0b2108164e781411436081228cc51904461d0c44d8548826304c44e4409584460252338c69d1395112622489d6888311044eb444b8896275a337c721139919b638e89cc8cd31c7c4e646678e362732332c6991395198e34d89ca8cc319a44e443238646275232fc0010f89197612389728497092c4cb4487800a1fea126c24d090d19663b689ce8caf1da44e7465384461522327c86113a9191e42e89d484b7000412d464390be275227bc00309ed190640989d08c7720444e840bd844202f2190c32113a90c9619289d4864f0c9c4ea432b86562752194c32913a9188611286208c5f087c03342af855e2742016c21d005910de1238436826f04dc4e545e1844217820e3c1c7139907260e489cc8397072c4e642b7856e274215ac2b513a118a633289c88c3f197c4e4461d8cce272230dc80913a1186633089c88c2f202c4e84615849a26aa309c80f13a10b2616489d285830b044e94611801226d2307c76f139d110e22189d68c1b08144e74207840e273a305c21f0a0d18263b889ce8bef1dac4e745f58ece273a2f9c009091d0d864ab845d121d0a361b0828d16f62dc42dd8b72851b2d8414645f18efa146c2c645ef939603fc066828e8bbf133c25545dd97e61a9c5fa45db879a083a2ecc009091d0b5e4e5869f05ad051e4e58405028e1a8c10d45c58b8a2b8a146c28d16d1168e2d18e068baf168c702426384c6))) (q (ReplayFast.packedGroup 6 0x186248fc95b07e9134e4eb845709a5014e02989d29237154c2c6491993ae246c1ee89190a6d246e4eb845b0892112c0bd82f292330bcc38c490b96c2038a190c9d5064228dc19148c788b60c8a239c56708e5220e112821a8fd7275442f8646842b08546dc86f1118e1faa402c54f0c111fc610a8883100a346c6968d150fe1242610a87ea8dcf220c37343bf842a0efa120c88304811a761e0869c87431fe41d0400787821fe413180071a010db63fc836c885b0f04131842d18c90e0e3fc83828d5f1fe4357428d87820a32145c3c105150c5613187f907820c546a645e784c60f043fc85e68b470f0413185a287d30f0413183e886d3098c3fc83c106d10a9e13183c10ff20a9c693425384c60f0412944778782098c23b490784c60f042168c5e86cf0f04131836686bb0f04131835c81c70f0413180e286eb0f04131837518710dce00583728d170f043fc82630d15170610a85c089df0854277469b842a1a6a286c2150a191bae40286ea8dd3201437443a391060e8a1d8c8831afa0ec2481c8051b4124064028da2820315542ac821681fb03f4080820e8b2b16544e748f984a2272247bc10b021a083a47ac4fd18a1239e06c84db023515364e4854d09921a8c473418d8d961b344e587990c0e063410b875b01d20c6a479c6471502190a330c9c90cc2239e536854091cb109c08383f090c3234443048d9988607bc62244a193ae11bc25045bb96e616ec5b848d59672154c59d481d93aa34d41ad881c91a70a4c2f681b2919f272c3ce86709193273c0818237040d231e27d8dc49187272426188bd8f16186243ecdbf10fa370245dc26307820d7427f83670bba2f82459c2cf05a22782456ccf713a6346468d88a58b3233fc44ecce119d5226e3338a7b0b9122563cd86cd04ad224e04f8211040922461de82c0911f0a1c29a487f8fa2243a005c3c1179621fc00548059b3a23fc6cf43c197220a4c5c942639392098c26883c08ff31fe440289d0910736041d38d7e90ff0a3414547c18f8227522b2c5610a56182a025c56509ba1d42012c04b004a00b20c7c9d708d6063a43ec94d1296086a43bc3ad07111f1e3e387e10cbd215642a893490eb0e541c447dd93a223343ee48718b5603bc2d2486f80fa146c194486d8b6a132c3e1886994b2162a432c5b70b72278a431c5b30a4a16ba430c51b0a39217e52d83c690bb06e40d3864690b716cc29285aa891f14ac24748599392255c2f6847a89030bc40d38616874f120447383a713a1120647289d480ff12044e5406980fe01a242ac1a5125916fe2df85bd8b7a278a428c3b30b8d17ee4e5869f0bf619c23f8cd2b1a8635543f8463b8c76190241dc2d904311fde4e782370fed20e634f821a8b4f1f2432f4119824204642d3483397e6055c5fa482598861ce462248218bba2f8424f481d9a7a0a566a88d6484af14ac2e440e384ae038c14a48179a2a20566758cfe8d732fcc35c8bf4902736fc4a68dc086d735741b58d5e9023272c2fe893502ca198a407cda91b692036189832c9007272c18d86071005202e60c8c2090131164226473d98861cf462244bb9aba12ec6af41498cd205242e44807878e049428e47dd8fba03e20bfc17f0302083a356cbf30d5a2fd2402cca90fb632aa401c0f10cc51fc636f86950dce35dc37483a30fe118ee52a863a8eeb27343948774900309444e447fb9aaa35a2034c0690c5d1fe6654826b19551fde08181fe8feb107c1fd42818502096a3f9c39506fd03de30c80f70c391fc63768da30fd61fbe6d587ed9b6e37123f5c5c10a1a125434c831309720cb23f4c72b04351f9e11e89e08c47188c31382168983308461b4161921e058448b429789820a5a3efc9cd0bf61ca433747c58fb203e630b80f90c811f0e26585b50b1d1f06204821b0fa6193a3dfc5b30a4e16aa3dec9d702ee1eee22d84428f7327543ec89810a391ede4e884cf12ae185a3dac8df099e1ece28d878b0b111ec608183f08f5f040c3d6c42707e11eae4e686070a62262c2e447718f021dc23d4c10f01f2162a3d1c5b30a2a16323a2c7270e891e4e4e485ed12b62452397c72f1399140e1cc85b30a051e463bd84f88f1311043c3c46f13991e1604c809d041d09ae3ee826b13a91dfe46588db096d072648a872701ea03ec30f41c7838e284c0e447758bfe19ba3b8c6250ee51dbe21483f48c6b23fc31a476d93ae11bc197476b93ae11bc25145798a2215e4247476993ae11740b884468ecf17d453b86588ec7131414b4431939a074406584308eb718cc31882168c6b1c7c4e5863507e51d5e2528727099215223a9c2370411196e32d86550ae505b60b689ca8c5718b431582168e67149439986668c931924328890e8ea3131c14b416f85f602640b74081939a074c04081c68e9f26043ec89108e9b18ac27a469393aa1f64349474b8a2e16cc2c647478ace234428b85b30f0216323a2c917122a1f543a1c5eb04351cfe47d88fd042d1cee3e7865e8e6b040c4e4877b04a21822398c4030e3d1cbe292872b0e5b13545398668844f089c4f04151829605442194727927a24fc10d451f8a3e141a391c103139209440174431939a072c50281cc804f272c01384308e43116c4eb46f9813a1be238fc3f3143a0fea2edc3cb0bb51c7611a823f13c11c6e130825a85070a0c12d418f831e) (q (ReplayFast.packedGroup 6 0x111a188c31106a1288e36286c7042d287e4e68a1f12ca06544eb8a251446275c22c89531391289e1e486a8944b05dc36789ce9447275c22489c90792254a0f2c3c303ca22ca510c9d50a8e2a2c3234a1f81b203743934a1d93aa23341e3404b8ffe012a4f5c531110925be42f83b31429226620183c907f5220e4998a8712691fe607f8107081d1eae4e687a50f55120e1c6896e87830d9444c888286bf0c746268c6284c7018c10c4055864601541954241920209041e087f904c6120c6ba431d92020c72151c901072630f41518c510d5e319c35b835f09ce225436c8d03035e34643768d2d13d624221d0c9010741286e480835e8d5724043554a1992020a8a2f3c9010bcd0a9e48082a69107220c10c427984f2096a378cdb311e636dc378890909f6371250bc9cf046e07fa161c7ff0585070e0e181bf051d017e02f8218942b0e4417283889423237c26785888fdf109c27946c399d6341445686b11a5a1b0c6a086d91aaa06bc6b486ed13861fbc48448ad9a0a22b23b9c54f0efa1dca507c5d11a91202e62885cb0ba6202a3b1c4dd0ec5283620684030ae5213e4278a8d12591aee5f986bb17e9282e27e8c4c92b318944e4492f881a100c486424d88aa0932427c853109e2432496c853109e243a206c40d12b227423c8c92d151a24ba347c6bd139e1e643478a6b0f21282624088389077342c686824f1075281e338866300a610a416047c181b203743e04a058eee1e0c4f1440b88162752501c005043515be29685a4881715bc20549b793aa22244db4105939e04142444a019a1614cc68649ff87aa29443a5490198e21e3c637428b92020a2c4fe8be885170a2c60049fd97e62fd45f08a2117bd0bf669182fd1a411d8e2ac87628fe70bbc3f949f98bda1f644fbc90d13eb2a3448749f381f6086a4f8c42907e101d60d580750359184e4e8861314a619024f7c429083e24d23fac0cf0c0225aa305c53110e10a5e3ff82968abf0f4c3fa409592222a0c48a40578abe158c10b40518a22182a022c2190a1601dc0288057008a02524f6c103041127ae6a08dc51aaa36dc6b489c312d927a617283b31241279e32182fb07370e6c4e84989931218424f2c7cd04b2197a4efc79b0a9e16aa334c23b046e19a24eec54f0ee526ee6b28d670ba23524340461d93921a7c2f4861c936f1f5c3f544df89be0b024d0c4df0a0125be1cb89e08423273c108809f028124861c88386923b27443e787b69207272c3d2831a87ab145c2d9858e82ab0f541eb885e829b05340aa84328e67310c0f58c44865327541948a0306551aa64eb845908910e4e35483931886311461d8c2f145a30b2375c537088104862c581210b1107a648781e912251ba608780f30b5912de48e89cd096e1c9c49087328dcf1b9c37543b187621baa1b6c3b10dd10c7618e836c92030a2c60146eb92021baa479c9011b590e3e1208d611ae90e0e1c187f9071e33d2473c38319e122561c18cee8483090448143a39af20e8a42fc0a113751e3e3c789c887bf257c1ef480581ae26da3a9c7e113411c0e108809f02061d4a230c9d508c21c0a313c9cf0f3a2012025c62700951e5606b88e68f27153c3ca85b70b5105b6312825102d91e2620187928deb1e444e746c993ae1b2435e87888a271b1c28986f490bb13744b7450587960b9c132858085f723cc4ea41818302028417d8504837322544e641a7834e27540dc885f10b91d9e3b389ce93831174223427184d609c2137c26b138209ba136c26b138209b22b8c69d0ae1226e44d89cc93b7275c29b844293b314dc12d49c78fb227424e2c40307e5270e6bb83a2937f013c01649bd8426082c4f049bb8146083a4dcc4cf09a20aba4dbc7270bd624424dac93d0fc624c21e8c855043503be07d80ef0ce10f3e1e783d1041d13863ec87b6835f1b9c374405380a613844e54045808a011c0d749b3920635cc12049b18f0226924d7c9a90be926b614d84bc838f071c4e6405780aa01640d7405180a2015c0d749ab8b1a29442c748398d4620e24d4c6cd0d96085a4d3c97b0c2914f64e7853d134b17dc53f865693471e6c2fb49a18e7e1f2c32f42e185c2274a09dc7ff027511264eb8443147a11224b5c9cb020625aa4cfc8d111891e1e2928786931f155c28786c1131d26760538218932f273461685d3186e313245ec9c9099e22f24cac50d0fdf24043f7486190c22752285c1d10a15264e22d844c932317a448744938926273241bc835106e085a4c7c8370a5e182a2e5cc530b9630b461b497d8e4e24d24bbc9d3058a28cc2804825904a1cf410d497391ae133c2c549718d2e235c15a496f8c4e1422239c473139d25b64808daa92d7109c14747db94620c9a2b7c517043515b62b7856d042d0d2e1a68a33069509ae13587db13a125a64ea832b13fe0c92017c9cf0c5600ba4b3c79b0b910a16143828512cb24dc538893092bf274c4e5804d084e140401e849a92bb1df428d858892a724445368916929f000c1b2821885630ac44e8494d8fca197a39dc7fd0e75252e31284728d1f1a3c4e749498c4a18721d4c4cf07511a3e3cc868e928f0c9c195807104c2083a07cc64101f206e410d494193ae060c1fb493b91be0e9c4ea82e5070d24ae172809f076621d229fc5b30a7d249e2d48a5f0b5901860d58061035d248e4e485ed12b6) (ReplayFast.packedGroup 6 0xc76216831c8d7f273430286bf0cd90f3e22c83cf0885220e298898b10b616ac4388727110624dc2ff87e30a7d2bc66ab8af11a792c162378ab081cf273444d85a50c0a039c10b46538a4e194a530c53f14c2046a581c6d91aaa06bc6b489c3160336cc6d384fb0fd92bfe446864e95fb13fc2cd45c58b4613f42e2492185de248257dc4dd08f920364b68da91b6e36d46e28dc30a1a0efc406452d8a5a129a57cc7e30fae121a57bc9cd131614c43d2860711350a5614a83a294eb345c53a4af58a9e1e6c32c4af395ca31321c2c39107092bc64f48d3295df136c2d7405180a2085a576c72f0eea086a575c22510752b962e98c2e8e872b941d041e18e8615ca0efcc43188a07840ef83c289b30ecc26c4ae9855e2b9e175858895cb175c2e24ae399c627444e98cf70b322ada570cdb7074625b24a1c94310c92b7e29f84a681eb03d42c4444588c6111256eccff0a412a3e1a684fd1899293e52789d6933b275c2358a8e85bf319c50d428381460b7c14146598d7a1df432c403d807a267256dcbfd14e10a0e141885e945b0c0451645219a2a29d2283c5210a0d2b6624f84fe95af05ec0be820e808f011c02c834a95ab0be4428492d8eda27323dcc895063a00ea37dc7d9119a1ee44c086fb125a2872569cc63063a33aa247c6cd091d2b462d8803a959f13fc6114a4596c216ec1ba45d789fe16821e0cd5d1abe0dac1e044b98bae12e2339ca450ce52b366768cfe8783227c1e04acb8b42290a401cd1514ea34f216ccd0b05b234321e8c80307a12b263938932958f274c13d82cd058d29660f5800510490d466a48c3b1016319c50d8895186e313435a8d0318c6346418e8a6919d61b4c67f87f0869b308c6168997186e296217bc351069a09ec17b4ac586be33aa561cc6306392b0627f8c23186d2afe5a78b610b76168a55ec27d04b5205e2318451088d204640b8a7488ef11dc1d043d190220f4255dc36d07461fb6376896d0fda24024bfc69f0bd218a246acd3f1aa226ec46a8d648d871b0c10744d985f20e6404f8388852f136414b497992fe25e44f145138a5a144a2cac79d0b2a29f42fb45e78bce0a9c3398ab98b32338255bc5cd0ce506560d18195078d2ad644b84868d831afc3608216956707fc03981408f3f1e7c3084ab188621512557c17713ad19d633a8838955b13242da85488b4f1f842d345c7877a23bc2e3414785ae272c10d84db028d0fde17c83f6955708cc1058206955314fc2a44aa18d9a2a82553c47f0ae507160b981830cad03d607a858c811f023c0e2481799ee274c4e88ce30b32205a552c3a711a20dfa551c8d10b112a862978050953f102428b852294c7146c5314a9d85f21db254dc0cf052602f2464c9cf02d62322406c4ef0bae203254ccd5d06ca357a4a7cd5d1abe0dac4a784ba891f14442474a498fae292254bc9b708152a563e887ea83d7310c0f58c44952714fc3ca84db14c329842d74a918bfe086a547c2f9065d2a1e29f858c8f77275c17787ba9503088c10d4a7b8ab613142c44a79834624ca484c6c1091d21863e8886091eb120c43b48d586b634ca406c49509722032361c2ff0b011a6634c84b885fb0be4428403b85fa00ec36146f180761bc2120c2fd11ea235412042a385fa00ec1514215807608523f8c2fd00761fc245dc8f511aa22ea480c03b121119ce17e8672800f23d446a8901000d10b646a88f508591b4e17e86d289cf0bf4273431585fa235447a89010629179e46a88f50bcd168e46a88f50b450fa646a88f507d10da617e88f511aa24041b4425391aa094a23bc8d511ea11da483c8d511ea241a1b3c8d511ea0d9a1aec8d506b9038e46a80e289ff23d427f437591ea23541ba437391ea0dca005c8f50016305c615468b85fa23d446a89010d15125601d8494897300ec25c4a7585fa34aa539c8f5182929c647a8c1294d30bf46964a67890627841d6838694c7237c3dc4a2993ae112c514844294bf17f449f88828fd31ca43f442a791ea0bf446a8cf7054d297627e8c2c94b7288c37a4a59989e30642d04a5591ea23545e5836683cf079c4f045b18b620c721ddc3bb0be5294e3ec8a1c807700ec704898d1c1500ee01d89cc94a330f42e54151847607dc32c414d82a2053412a41ef8b1a294c2c841eb83de07ac10c4a4f82ee1aa247acc0902e6302a367c9cd185e30ec47a417993ae115c177844282e705e44e786cf02e62732404c9d705f211bc4044a4d93ae0bbc2694a2593ae28943544a2b9a161a34686411793ae06d408b480993ae28ac220467988de202233ac6750cf22152525c96d1b6d292649e8916948b1734521c5c507410bae26889c880cf020c17580668bb7176c47b83f2948324f44a94a3f833a06ec4b241bd834606f44b24a3b8952259251cc40d07e91cc61e48730946f274c21382c0946b274c21382c09463235c1d38386945f23545b085bb06b9073628581cc921723544854a0b984630dc50541b5832a06d44b244e988de13a250fc8951a0524464ea88df0a36151a3b0c4570792134c514844a878b10341e241a598b61d8462c411781ba036408b872712c9045e50f87e313a61f840d281a3050e045a099c46f05d2128a08bc17308de0ecc17c8809068e11042518911010604cc29b821d042e080408b8646945b020c1a3480987920be44044a2b9486)))) (q (q (ReplayFast.packedGroup 6 0x1e1421383b300d208ec3cd89cd02e211bc0b784310a6e041c0278025168e1512034c16700f60f2404483dd0f0a0be41d9887504de09cc20b8389073a09ac47f84b713a2255c4668567084e0c7c4e686050dee01ec1e4826b0ace059c47f82f9096e0f740448785076621d418f89cd0c0a0e244e88957119a109c45788e911e2022c3ee86170c82131c16e8053009a013c29b821f02fa01b4317806914f2021410c888f033a16bc11288230552086c4ba897b0b791bde20a88bf0fba185c32084c709a21be4388870314f2087c37b85368e070a1c16046f992ae14ac2928a790e4e0674553441593a2255c4668567084e2c14462810302760fd429584150e2202b44bb431f85f20f244e88957119a23fc381846f02de1da429b899101f2087445f87fd063e1d9a0b3c07b07ba02243c283990df2103c1d9838882b7056c0b38666863f243c100851c80f709ac17c876d139a0c7c3028a2d05f20ecc1cc83890132109c03d431f85f21db44e684270c0a0c7c17c83b307320e2404c842700f50c7e4e889570f5e159c58388af116214d418f4b0793a2233417c876d139a1e6c19784750ace09ac58288bf063e185c32088e502e605ec0be84c7041e000410b852b0a0e1c440a4853312ed2c163b382c3118901ee1fd8b41053601ec1644a8b85362682516c9d112ae0b8250ec46713c122465218ae2896f27444ab82e10bca18141b084a113990b864e88a8b1062096409d8362818f109c35e89810bda1cd448f890e80c3018406381aa85bb18144ab8567112225dc143881b0e7629e44d485070e4e086c2f48912844f23a447783bd0792255c1ee88ff084e14dc17f821f00da205c53c8287111e0b741708a2d096e254c489845d13020a4c5838075044d213e2f283608777119c1dd471180a61692380c7110e0230b46228b0e8e1311bc3b4431f93a22334135830f08921aa422e8a1d0d2603e42f4884e858b0a1c162430f863e0c3c221453582e605c4384876681232c144e6408b8116024429a48218ae22b6c4108a70969717944874b498f360d125a3c08b01220b2a5a2c95b07f52ba657482c0968709441f84b41884e239459b83f0967f151459ec04d05a625da59dc55d0f021d1c59ccaad0e4d2cde07f820e8df3013c37c4b2987660e22154c26b06320aa407c4ae980f6083c08383de909b0f241fd48458aba195a2c5cc4d14350e164e8858b0ad20e12222c4510889162e4e8884d108a0e44574455981ae17ac2f144cb899616d42c544c58ab21312396c72d13992a266a88ced16511fc627d8da71b661fc45808d49138617446b449119512244259acd190da52cce5a78b61157e16ec598ca430ba60792597c1e50b46174c52149c7938e185a596ca6b0c1d2cae41d822314011f4e3e9840a95bb274c67b859915b91f4e3e987ea965333fc4014b2782e61102570c36d1aa21bb45704b258a561692572cdf71452116458043c78b622b9418e40f9900e03e41e34a9381ae2a4a591cd6507452c8617487bc963f273c42f8488963b17141d147798ef2163257dc9cb0f3a2bea58dc8e71a052c666b383a295d72bac5004b178a6e1b0a18dc9cb0f3218cc26e831a9313266c478898894f31cfc39d8216900b23fc1e4880514f11046208849c95ff145c57f447188b60ba42384a7994f2086a58accf713a633b44f28cff19c216642904b1388ba112237fc7d11299178e35e87e90dfd17862f185e096230cbc3b68475139a181c3c8485588ba110a196c60710a90c4e189832c961f274c67b859906a12c364e786bd0f321822516c46f1459265e477888292bb265c56144c591be13144ae4a478f76291c24e4b0b948e110a57ac0e3093d2bc668c8a7292030be457a4413881e104a24ec2ef093909de6b88599143622546818d1914e61b6c0d786ed120237146db896d138635a4578852109ca33fc42f82769577355c3448aba95c324046b28ae11b892bd62358440954333844f24a8f983230842cd8a8e94d3355c6b449e58b8629d467b85cc83cb30641f48a4314ba241a0f1c1e503c622ca2aac0db01aa102a0f8c5551541079e6218c4503e2079a272c3b309c924ee2f5862081a71ff406989e48ea7235c49d4211939e05dc10846ab818a03443a943838d560e0a50cca1907051abe35586ae892b28643574313892a0c4a369ca690da52bce5348d4294e729a46a0428b851629ca50dcc69143529c65ff8a7088eb263423a89cc94c72c2c4e646eb8dd6275a386c1730e19196632c89ce902f205c4eb45958b2a273a4bfc97f13911d863b089d6826704cc4eb44e989d2275a33cc1710cf11f0606f87c08ec718cc3b1480581b62012381c16b0e0508a63c7822894172bd44e749098a1e24223a6ca6313a905462b481508d1f1a3c4e746058d9623f4302874c818f0a4c06348d595e60d322e2c8d5103914be505834c874317141d04493939a1b34297879909252c2e61786cf14161ee66338c6314361ee255dcd691aca2aea583c17d00da06aa2eac45d0ba92b4e177839506fd259e4e6853112cd269e22c844284ef3164569425b84ee096a471c8e3134d261e6fb8b06920f241c1d04197939a05c40cb81ca8f3f261c3cf4b09989a16c21c2c2ef07092bce5798a0a960f355c6b489c3076220245804af988121c9c57c821a9527036454947c985de0c32216c7c90c9d) (q (ReplayFast.packedGroup 6 0x1bda063cd7103260a8c5e583b305f2214427289e9070e242c5a78569074e20843c08aad13fe2f2c146828b0016309c1c985bb0f020e341cb83a71a6615a417c8427168637dc3b680ab026a0cbc06389cd185a36cc6d3846708ba123c61d84fb168a202c23f873f1b961ebc1fd83f1098631641ff82ad0756057416f81e719c630645b084bb152e0e0c44a88bb1a9216842978ad08bbf27344d489668b03153c3c0815d0e1d0a8e6fb8d71084e0ecc17c885109ca0e1c4858569074e1e0409a80c70eda02ac197845d08b627346d98d33054507564e887d90c2e190432d865503aa07a44f1419383260c24213813483270c2442884e50ad21e0455683b3070e0e9c4ff887d0b762d3c0348581084e2d146d3890b0d3a0a2c0058b431bee35c43b680ab065e031c4e68c2d1b66117422d879b1a660a8c2cc8bcb1042309c1c98c3b101611fc0c98dcb0f5e0fec1f88c590c120ab407f82df1352338c5b08383112a130c45d86b502ba0d3427384bb19ee09da23fc727122a292423f42a38f022ab44ff887d0766109c5a28da70d3a0a2c0058b4313a233843ec87b5099e177c30d8c1902ca14fc2998c250e0233dc50084bb000a25dc1648dcb034a01341a181eb1a920a8c1398c208edf230c10b475794921d5c2f4893f12291d5e2a7870f0436130c4ff83e510822d2a387c78115511c063cd87810a9e1ebc30446f792ae27e236fc9d1119a255c1b18a7880d301a44eb463b8f02277224bc497035a01f450845c582060ff20a7c14f043105962f4890d02ca19aa1b1c9d10ffe0d8a2dec6af0f7107664fa892e825b0764459412b939a061c095812d07f1077e2cc8cf70a02340c0ef8ac51a3229cc67b8da715ba33fc69e8d570dbe06bc3f8459382062cb439a45458f0a0e641c444c78ace0eaa252c2510fdd0eae35e879b0e690c663cd8608861f041c59b42a98c76274213ac53707f909ce4108bca84e32ba407f83de848f372c286422f9046278a106c781130217b4200851b0bc503ee264854901f619820b3c757094a145c4d5415b88ca14ea043c17d0b2501a62138069026a021c1e48301168104d622c83c90a9e1e04063ca29088627343cd807a817f130c39f406985f201a2057c5e9127e244a045c53108121f8c4c5888480d301a4045854f0f0209ac21383b3167604d447f895308ba25d44bd84a1139a1e6c30280c7091e02bc48f8951020609442fb899b117e22c443285490986085c32f8287053228da057c08b00d202ac59d826b084e04d447f895308ba12844e68605018e123c1ee80890e8e153c3c08aad0ae617a410d80af0c0a1e6c2a7878102ee14d403688bf117218b4355815a815f02bc4578272815f109c2a78781155a0ecc3a38b3b04d6254c22e844708ea15cc2f480b11a92086c51580050976234425089cd0c0a031c247826d185a2d3c485869d0516260460c8c251876002c1c985bb1bee02fc6e58bcb1042202c0b380050ae609ac4a9898108ba0c64152827107ea09d4081822f015d059e1c4885f16c2316412388bb05be01341a685a1070607ac5618a4311ce33b435a88ad0da61b6413740bf967615cc135895308ba12844e6854f0f361c443c08aad0e8e17a410d860516760ecc13580bf0712217c0b3848f04190a66029892684e71aac3158217098614242ce854884df369c56e8af31aaa35a41b68b01074635942e28d5115c634f450888571a65031e46882591092031a136c9d102761eda123c54f0f022ab43a385e9043618143cd8b3b02ce123c106c7810a9e059c1d988d1084e25dc51a868d050e121c4298491098618fc10b85f7117e197a0b3c8b9105e20c431585f682b7123c10b41358766153c3c0826b168a1db44e6879b00f621544a988fb0f5e0fc41fd82510c1217dc4d488bf026a2a2c28440ab87a62672045c0690a9e1e04556826b011623fc05589cd076611bc1c38769074e254c3a58726818f130c24840ab8156022c1e984fb07ba022447f8d711b4e01a4485869d0516002c2a78781155a37dc13584270f36031c60c8c2507260ecc2728817070e217c1d38c590e961c9c4a9845d12ea25ec223898d08ce059c4ab891f12a2274467182511b960a6424a8bcb0c1217dc4108c2102b608340fc88650b5e014c25e420d8f36153c38884bc82cf23fc13583d30a9e1e0455683a70e961c9c4a9897b12ea117418c808907ba217c3cd80c7084e244c14985e9043600141388275045e02bc05f816705320f4c47f8427111e140449b8053009e08342d7853710ca00fc12380750905059e4e884cf0bbe186c2548819126e0834432415b9b6614c438040af8f36153c3c080af054a0a640ad82870591056e49b89310e1e1824128876e815f0a4c2a7878113a2284403e8075035602bc11440bf874e09ac2138711017e0a6428040bf93a2133c30d868d097902c610d834315f21a3416440ab811623fc034854f0f022ab4135842702fa14dc083804f123e0fd41d98387074e0a943a589d10e4e133c489861b0bd214cc4bb408b865e02ac21380690a9e1e043cd807b061e110c42a845501160ecc1c340ab88de2732045cb45155a09ac1d3874b0e4e24342f4821b07f60014152826d04e60eac20b80be80f701b412883f080db05cc0bb860880d301a456a40618bd2056c486402d809e00b405580b100c101a603d83dd0112) (ReplayFast.packedGroup 6 0x1c3c4e68471034d03262a789d111be1e04267845f12ae1f640af81930c56059438784ad12a623fc0358303139901ae2a7878100761e6c3d785f6805b032c10c402593ae0ecc17c81d507b60f743c2887503c6059c4e887d90076159c116802503c6159c1d982f903aa0f6c1ee878510ea23fc4e887d912ae02bc0b388cd0f36181412581d50c0a1e6c01d81e30ace08b417c83b307b60f743c28389073a27444ab816711fe21d437d88cd08ba25ec223846700d622bc09d8b05082a087c08184170a6e0324016406b8c0a1e6c01d8567045a23fc4e88957119a1f641b1842700d6190446282dd11e2013c113424b92a603e440386930e4e22bc09d811110e100961ed83dd0f0a0ecc21389cd02de0c7c18785370476013c012809104f60b02116c1770a6907564eb806905f22af40f1822d02ce159c03482f9157a109c5a189d112ae23343ec836300761e6c3d78b41160a17dc10f88af11e223a43c187770e7e0752116c9cd02de2d020b3c9d112ae23343ec836310621cfc0b341ed8bca04ea0f1cad513ad077e366876683b70fe44f080cb03b60f0a0e7c6b90d76086a0e0c5e9127e15ca0cdc23f0775066611987e682cf275c18489d10fb212da09bc6ab042d03ee13d82c881570b8407c407b8a422c5416c824f03d6290a030c8fb0dfd00ee01d89d6808f1a8c314403b85f201841e483d307b623fc01d88b9115222fc535899b133201a4213804700c20f741ed807b12ae27441d9854480f701841ee83db0f0a0f2447f803b117222a445888bf14d6109c1d9854510ea274403587d9055202bc07c845d0942273430289d10fb202bc1b1879b0df21c44381873b0dbe25dc4d4851f0a65011e3c0816703361034536891f12ae2544128830f0766087c3c08a6b01f622fc06388b9115222c44cd899913fe011c4ff878102ce181405582170fa2197c4a9828712ea0b044328298808f27342378083030e270422381c707de086c112804713fe1e0407d816700f60ddc0cc862e808f011c1e182b705660ddc26881370c5d066e1e488ff084e0ecc039413780fa1242055c4c30a1212ac26f8865050e26144ba893107de2a4203dc78113720adc255866105aa16dc4328af9095e25d44c18163049501ce2b985e50bd2031c3c08aad13fe11fc10d845d150a1aac25089cd091e18ac10b84c30a1212444d084df10a60b54143848680d71f144e84061807622e445488bf14d6266c4cc8427168601ac1fd88e507e21fe4030878103361cc420380fb03822d0410f8707139a0ecc2138b430f02066c3fc89ff0f3601ec055832f0f762c4c222847508ce11fc39f84c310ba142425585810922198430c805313421f5c0ca807d1166078c3f5815311a6225c0398865026e073c06787908383109c1f887f900d22af20cdc9d11422133c4b9851702ba150424089f282872b5c4d340618076109c1f887f901fe239403588b9115222fc03483b3157a1b0c38387850a8a273443a89d10f361f641978ad7010e11d43548b13010a018407c40c793a2237c27089d080d710341fd403b9ae2109c6fb80c707a60f241ed83dd07660be442884e512162d3c2b4885f16c21a742dd8c59051609cc0058c27072601ac4ab891f13a2338c6e5830f0b3227a424a8bcb1a6622ec6118c3d0b960b7c44a86b509ce00ec063806b12ae27444f48d3307b60f74272885f18b20be4485869d0516002c4288b4f0b762d841398c270726338c24a8599084e2f2c45d8c23187a172c16f88950d6a139c48f830f0082010c6e587810ad22ab41e98df71ae217440a185d107920f4c27d8da71b660f741ed820d151e33dc13b4143939a30bc237852f088e071c5618ceb09fa22b453986db130e34f429085c3148616840cd8c18807735240a18ce313a21e0455683c907a613ec6d38db3084e08345478ac300762cf41e04143939a30bc0958c3703bd01ae0a182f912161a74145800b10a22d3c2dd80c707ba0f6c5b08273184e0e4c1e9878109ca15a455683c907660e1c1d389ff0e4e217c62c84fb1b4e36cc47f8df71ae2109c23f857308ba2a144c0897503da0a4c2f48c190976086c2508c21000a27346168c3d0b961e6c16f838300d6086c3938af90fc6022c4c585310d1a24dc0fc81c110ca0a8c280406b9a920d344f483971a66372c5e588bb151e2b0c473803b19c6133c50882a1055a01f41fa810704a22b5c2a089c1102e125c03a81ab08ce299c1148159045a10dc1a4806b07cd0d365158005084e274467084cf1b96186c67b868d06a2140402681ea8547014c2d7414385f2242c34e828b001621445a785bb018e0f741ed8b6104e6309c1c983d30f0213942b48aad07920ecc1c383a713fe1c9c42f8c5909f6369c6d988ff1bee35c40348427069a10344ab891f070a338c6e58251061e34cc24a8bcb008622ec6118c3d0b960b7c44a86170f0221ec43c82a312621814067814307560fe230bcd490c2e357c01d8a63158608345474617907a20fc4a943ab847618221a6c781155a31642dd8b4f09f6369c6d98df7075611fc6a4845d1302212441f884b183228446af8d33179612846108ce3117630f42e58495069a0b7c56188951b9600ea1d5c2a30bca1e042a78aad0eae15cc42189ff0e4d0a8e3c0854f155a0f9426185490b661c9c0c98953108e210424841939092210c24841359302))) (q (ReplayFast.packedGroup 6 0x14fc26484aa806f274c0d388ff01ca273c03e88bf06f60de41bb856b084e00944ea8263035601d40d6832706461e0402c826b0112024c3c289d7088e134c5238475033a00dc13587ff0ffa0aac29a83f5040204aa01bc03707da0944018853d0a16273201bc9d3084e00dc05981b7048609141fa822b080e08a20cec0e5139e22fc453856b13a21ffc3fe84cf12e6255c29a861b015e080429f81510e460f140ce405f939e1e044d24037806e257c02f43c5819e00da131c72113a9069e4e9806b13ad03964e981a710be03944e5806b13ad00de09e803704c5069e07289cb034e0f6c4eb41a78f5e274a075c8f707e10396280837b0b0e22d445f85430ac6140404f89d30142028c457837b114e15ac288851713ae1ef419783cf01d6064439f8a8d0c46137407287af0b021e94481892712c2258c49283c5059225fc08d88650fae069c55a40eb816220e42b189d3115e1ebc20b84dd01d610143d2846f1399161e3de89d48b0311bc4e64417816220e42c0840d088a0f1420b88f7028e000452b82170c0619922c0c0b1107211fc0e08795155a1324387823b0f1e081c47c88f70c520004276456382ee275a2a1c37b08ba140455784428a6b255c15e8973015e14fa280c0a1014614dc4eb42c98f1a1852014c9d504d200a213cc2c913a5097612e827885931ebc4e7802513910ac614d82c88063274c4e8801900360b4c15880310a0114be3c787810c19147e3c788c88a13037427044ff84d60c8a270c53f0436149c2d6428f89ba158c2a1415784c20c8a0a9c1530511013610c8157051100b6013813d009a00b201bc13d006e0a3a26fc5f714fa17d2139c07706b20c9a02ac273139100f602a803d065512de4e487810c4a1532256c9c90c4a18720e6c1cd1399056e234815a892f03fc1ee83f0890f100c1e4871e88bf276410742bf93a60ecc15f4445881a0fca21bc45d1451105e47c83f2882b2f7c4e589c91796177456c43f988ea11021f7c7cf12990f9e21488988583235c436427f93a6107c13f82c0878f0c7456143ab91b2053a1cec07d00f20ea21cdc12110710e1601289d283770c8c157807d15cd06760ce81bb126103f607e89be86a327543ed8324869b30843678c3d10150c4628d88d10b190c2e18583108693154c1be431f91c20e6a18ec90b0d3a2fa456d8c2306ea235414c42b39b8a143415942e1899e255c33542dd88360fd216cc3e9078d0b16617890685671a6c34c8312855329cc36d8aba8547003417980710c5d053e5f98bf5139217744e58833029d05fe4e7885f02fe285a150cc19139a30bc27e8aca8533242c34e8be915b6127c27f8a8f18320fa418e8a5d0b6109de0b981770ecd09be2668660849f27444ab89c6804b00944eb422f91be133c2c3422d886201a459f42278a222842106c81f045d00ee3ce8770804b009401d87ee83c72b8c340403b81fe041c17f8025007611640b983c9088500ee012803b094a18ec3cd86791399077e1db84690bb10236280808d0581074e3c088448257157439140fb8fa21922058c7d71481023e1d78388804b00944eb40738a7e26aa034c2cd01f500960e983db11fe00ec03480b1025608b43c08aad004a109c1d982f903be023c012806907660be40ef81d311fe1e040958aad084e089c128891f08fe1c246168b6119ee00942cc8069169e242c34e828b0f0202c40958aad03a6083460c8c250b7609cc6108c3d0b96002c1c98427167a296461b8c4d14360e0c35b83c11a9223fc1ed83dd07a636cc0f188d10c0a0ecc17c81df0e4e37dc11382510c5a189448f82591b962f8423f8573091e01cc5e58a550c6e18fc09d85a117ea162467185b108ee215c44a8ceb1a6622b4125826e811f2734237870908fe247c0818251061e17dc041823b167a023a125c4e70db1089e01d8069025608b417c8817004a1e0455681d311fe0f6c1ee879b0766077c21385f70206217c48f838908fe0e3422e844708ce0fd429d8233041608220f1c90b0d3a0a2c0058c19184a0e4c3cd82f9076613ec6d3803b084e35c427289e9070e217c6998b6118b217dc6fb82510c4a09cc48f83f51b962f8461081c1055a295461e85cb0976338c54785bc83a700ec095842716861e0417c876d0f62268c4e6412b8ad2157427240b1807601a43c081d5004a109c2a78aad045a0ecc17c81df044e23fc1e983db0e4e02c44a8891f14da040c1288723061e17dc11d8a7f0f4210c44e6812b07f211bc04180cf0ed2071c1f781d303ae086c1e18621058a194449881e30a9102c60e0847f08ba02c4223422785f224b401d854f084e2d0c3c0879b0f5e17da0f1c98310c9077e2a787810e8e140c1c341d592aa238a0c9c5370ed901a6012806907b60f740b34069804a01a41d982f907320e2455e80991681059e1d982f90a8905962f288fd121d057e4b08a0480d7004c00b806a81931e6c0ef406b87ba2d02012c9d7004a242c34e828b001627442a787b5183230941c9878111be255c3ec84cf0c361ea4090887d08be00ec6708da7084e08b41d9806b11fe0f4c1ed83dd1b6637dc23f8727015e11742b9870f0a660a4c2f2800512ee0b2424b826d009a142c6b884e505f22734616885f088e09cc62c8343184212541a6406b804a00ec2a7822d019227444ab87d911be133c30d8781084e2d0c589816500d6) (q (ReplayFast.packedGroup 6 0x151a239c799135d118e23584e288772b5c1ed832e823b19bc08e85c880b3135402c866686cf040c3f74293852611ea052c09f014a1ed2117c7b50f16146c532822e83bf100c42641d992b6076209fc9c9099e2162060c0c102760d9a07ec9cb09b61a8c202409b8472108c0ef4039813600e407e413d939604f44fd813e886f14c4477879b0ace16aa20bc6b91502053a20ac17711250fbe4a989c887d720dc0b443d7883610944f043cf93a223344e343c785de10da1e2c025139100d601a862086f3033c303896a86ef0d6c6b243678c5a1d4218ec9d71616111a17bc9d70792293a175c47508d61e4216cc79909f10b562a787b485a700944e442c987ae0fc2157c9d707a62672154c59105d50a8e2318a1c854311bc17b427991a21444039427392161052138c8bb1391098e4d389d6848b279c13582ae848713f439e89cc845b154447784a6845704ec42889d284531e3c3be814084030a2c1468bca83e308b44e941d587a62012055c0ab13a9074e57289d6805b00b44e541bb85b20a620dbc9d511be1f4a0d6c367063903f600880fc834f0d9c1e3407b80f6274a0a1c14313ad067606f855883231e0428f418982fa0a8a0b4c8fb07dd01a603489d28077153c01d415b967a274a0abc7a11311054624e89d68297291c4eb412b95fe2752092c90113ad046e4b1879e822b03742aa40e588b61752069ca5313a903264eb84d70881031626f89ce817b1e340ea40b3905607c2057c82b0a2502a606280d280ef01dc1a84091803a00640a7401f8046007c0a740758b6e1de202ac72704361f8c4b2403180522722015c17308ba110a014c02b0142028c4eb85370062229c014837b116a01d4048805501522742048c02b0142028c4eb8031002e0242054c4430f7a117434940918a6e1b0c4e94075805605dc4eb405584d6098428e817710a900c6018845d0056217c05088f7013e229c014856b135616e42d985b5014622fc457837b116a0de402a89d70a6e06241f884450dd610a4164847508d61c9c03a81910152117422283f10852229c4d585b50b661c9c03a81910b720a4c048845d114e22d43dd83d90a7e17fc3b689cc81231e442be853f050e0a4c45388bf08ba111416483f10852275c45788b50f761a4c4e88941139a02444e5806b13a502a605e80cf0f220a1c4a089cd0f761a4c28e83d913a2241429f8091139601ac4e9409190721e9414486210c22188c01a8565022a19742d289d300a60b5416340898f0212b203ac915153624d202ac3e30bb500f64b18864806f0fc43d7848b13dd00c601580a101460dec4eb85370312110a017c15713a900ae4eb802f139a273c014837b114e0ddc2b5803104a2189453b89cb00ea0ea44d5803701ea16244e884d10c8a1cc404488ff00aa0724393845d122615cc13589d503760c8c19582b507d600fc05485370056009c01e814b02b6128a044c9cf006218944e58b43084e274a03ac9cf006218944e5809d013214dc5a1842713a500c64e78029114e15ac018805f013a026429b802f139a0dec3b6405f8f0203d2018c56b114e00a40188055005e27341bd846f065d01660b98475088101561ed83dd0f0a16cc4d5403193a600bc4e689cf117e0dec02a8031004a275402c837b0ec2273c47f872703a6254c0b9845d09d1016622d8a28806322fc01889ca80ab00bc4e78029117e229c1bb856b04d60154135809d013214dc02c806b0d8501664e589cf117e1e0423940558752074c3c089d102e617dc2c484d1056a0b4c16680550476024202ac031139500be4e788bf0ad601544e78029117e229c2b582510c4a29dc4e58059000205a40c889d3094a109c48f89d700d61e144d580370b6603d40174059939e15ac064862a80ab1e044d240438bd20a22020c97512f6278a01bc63d0c7e1622014c8bf01ca00a44e58031939e18943c08472805f1c9c4894029917e039401781730052273c018842713a500c65a181d2805f00a413c87bb13a900a601786e3005100be07289cf00521dec2b588bf0cae094447f88a70a1e1454017800102d2274c21384a507ea10342f689d7122601ac3c280af127a0164393402981ca273c45f80290c4a1e042394029834e00a42b580e5117e05cc3b3823b139e01f41bd837906ee010a014c1a701ca273c03e837b06f20ddc2b5803700be00040b487fd0f0a27444e98427004a098c1938323005200c4020830f041e0fd401589ac8063338c62c8b4f121601545b08be10b7629545478ac319d6306434e828b184a0d3416f8895115a273c4e980251a6a274456e8d3d11fe22fc45788a700620f4c4eb4031812627444e98427139e1e046e58293006226943cd825107ea247c14d8913015e12f449e8053023500c627d8db3139e274c0128d3519ee27442cc8c5919c630641b9890b0d3a0a2c6128393092a1adc2738da70f02109c14982a115c601d44e689cf13a600944ea8427081a247c01882510a1617dc11d843b086501d648980af127a14fc25584c90e4e13c4092823b1abe0aa459e80911be9017e07289cf00be275c22d89d5004a274a02fc1a701ca273c03e88bf06f60de41bb805f14ee18ac10f811302a2274c213802513aa0c8c044820f005609cc138405f8ad622fc072805f139a0dec25040438086274c01289d50e420c8c044830f041e00ac13983de80b3) (ReplayFast.packedGroup 6 0x804612463f8402309a005c20100150a2e1458c248c7b0a2c613459b8516002a138c2710b35168613885a08b2709c46114571921615c22c7c90b0d39038e0718570895b103421483fa80ef01dc4ea41ad835a12b2084c1090b251586362858e88e711cc4e742798ac209e2306ca5b139d10ee21d89d6837706b40dd45cb8c1a273a1fbc3f713ad10ae2e589ce833710ac0cd40c3944e275a060c0c30181061e4eb846f030e0c04223453591fa14d2030c82900c118ee12a834a82d31ff441a816882f30e4c0bc463785be28620bcc179143118c6071869c8c5f273461685d306891866395829285d70a2c0058c2707250b9e17382ea8c2f00944e442c587d20b120c4c01303110b1659882c48c2b20e450346118d1226ea307cd49103918362b385628acb26042b245ff8c1e29ac30443779a6a275434483768bf323fc1f84121899e04822fac9cd0d7a1e6c39745f384a20fd22f0c9d705f2111a186c013001a0bb41864185802e003c00989d70a6e0612226c45b07a611322e6ca7519ee17322edca430b3b024435d8a58805f27540178ad68b1f18c43b94097812e1eb22a4c0251395150647783288a27262c4f544f78f9e085a10acda71b520852252c03716510d9e0818366874b0f4c1d2442f939e15744d843a582ee0e9220ac8690b1d0fe64ab81c083af1ce40eb89cc874b0ba4252439b8612110a0e9cdcb13ae05c46fb842f16020f240e9431788121faa159ccf713a6175435b8ab9112909ce4b682b2805f0e940174219882a273a0fec4db09ed07ee3ff8762839b272c5ef85dd0b5905e61a682de82ab0e6c2a040fb874e0dfa01bc219139218943c081cd02aa07f44f882730f3a027c0bc8037077a07ec2b489d708920b6c1f983f905f211744e689d5050e1104303831b0c0a240c50384750b3a06e42a4851301f6085a139c1cd0f5d08660e687af139501de21980770431074613985a0839b275c1ed83dd10bd06ce02080b0836310ac1dd405b939a006c0e881cd00b606c418b81b282c3237c3ec874b0996058410d415582aa07f420f83f08bb32724261866085eb275417a87148bab1ac467b8d02893f242c24f419d8efa146c4c0819c8b97157432c45bd93aa09643a645b78faa24f426b45b1904e267a2d6cbe915b5015e02b8b25042d169616f817718b1168e4eb82ef088d163647f83d312c9161e4a589ce8b0310a415a457d80de18ba25ac53f096908e6118823913c115ae47f89408acb23ec43f4563939e1e7427c418593ae06141fb4345987631420c7c9d705d2063a194c7a5068900de4eb803707ba0f6c42f403793ae0ca40fe81fb0ad20b6c17c89cd08821e74303885b08ea1e540dc8727006e144c4e94037806e274a1e8c73f07a1105e35d84168ab32754174845b06a1155629b87ae80d30ecc034453d983213f423b432993ae272c05180a10a6e1ebc4e9429f853e0ca2285c831091d038629f80e0894b11ac4c9446388c6275a1fcc9d705f227c458843f39642275a064c9d7128228f406442eb84fa1c6a16dc3f713ad08861758440816702cc4eb89cd0a1607ec1fb41f78fc606f451f82ba81c31df425240b381c2275416d850b03f615a405180b30a6207dc1f989d307f214fc4ef8b130a7a15641fc83b30aaa275c3cd8221081e0e1c1d38a9715261ebc4e54559842e219c54a453d89ba1ebc4e543f9962626da1f9c79b14c22c4c4db41f78f3603844ea80b305b6142c0bc81fd03f615a4416885507e603844ea882d0a1607ec1fc879b016607f40fb856900a614f428587af13a514f64e584dd13a60f942a185130fea27c43c8887311050fce53089d307e6144c2068a4885ab0b544e440e181c214f43d589cb0a161ebc4e945558a7e10da2a1c41f07e114f60fd850b13ae11bc064452984361fa4294872483e70ef4477892081c315a416d87550e9214f44ea809f0d9607cc1f280e103f6142c4e9882d07f221544eb86cd03fa1ebc2588513022e272a0f9c56903f6142c16d875513aa027c3a485550ad207ec28582db13aa027c3e8854303e6102458987ea8aab26a40708b13136d038629f8a6101c215222a1cb13136d14f628581fb13ae116c224451d8f96086a0a4c9cd0f3614c40a442db93a614744e6850b03fa1e6c298898b0bfe0524333875d02c60b6c1f844138826275a29ac5f90bc1147e52f89ca8a3b142c4eb81fb0a3a11bc064451d93a6142c0fe83f313aa10341e280891395144e0fe87af07e210a418d873e811302244e4450b93ae0f6c1ee885e8a03103414443eb842e04ec1f544f18bd20b820f9c5b501ae1d543a481f314c10a4e28b829282b311a421585f282a7054c4f081590511047e166811e89c7262c2ef402f93aa01e422d802e89bf16e447585aa89af245c537891289ab109c48f44d18f3a2a4a256c5a309fa16c2248c40d0f121d144e843cd899e12421e5c9d508660d420bcc17907960f3442f44a58a2a07ba1fec9c90c560f8e4ab85ed117900b60a6802c86cf100c21383fc83570ecc3a94179835627540fd817885ab133c30c42938b66223432941f381da15220d5c09f03fa07ec2b481f307e6111420189c913a21e0450889d306ce272c03e89c913a20b54267878105260f8c0d5449d87660e1a245c9591396109c5a189c8856b20041f842b39b6e1bbc159411f84ce0ad208cc11f0232))))) (q (q (q (ReplayFast.packedGroup 6 0x26042f180b10fae076431a41c39bee275469a81c307c100b601689d2838704cc4ae402d805a27243478025139a04cc4ea402d93ae272401289d5005a04cc4e6402d898e2f844e484d30c0a157416780c11796127c2138df70d7a372c01289d505d20f7c3be8c5907e210841fa840707fe1e6c2ff8325055600b4156846f046900b620389d505d2109c0d882ad08de00b41a580830386013c29b42ad93aa0d6c6a48d350b1e0f7c31e8a510b360e4c16f838319c6195427386d91b6613ec6d3895d19d610cc6aa8add08c90aae4ea83a905560ab403e845b06410f8621984e707c103062ae89d10752235c060850f09ee09b2269c9c9004a275428283c905d2134c4728ad6825b04b41e1414f8d721aec0a74235846a08fc0df863a81c3153c06d80e0897f352425f44f38766285225fc69508d63552252cd490dba1b646aa835b1a6610ca235c5a70cb911966a48d3d0d2a2b820ebcc4503ae310a22bc02300421c0a227c0dd01be1c1a00dc01900361c0a1f0cda71a920d6c58142d58c2e1cd416a89d487bf2f2c2b8421587e228e427988ff0b6d063e32089d0829f280c0a7402f93aa05ec179802e81e737dc4ea860f136623cc378818f042903b607980ed0c350dbe4e18df70fd90b562b48ad280b3149402c42d18b7e16aa167c06300a60afa139c475023906f612c81bc80c7274c03180251391076e1d9838080c7018c4eb41ad872a1e14594406380c6275435e81331399042638482d480c7274c03185690aba1392031c4570e6a274c2138063035a04242fa89cd0efa27244ab85ed01e21c9c0ed89130b6e1f3c3f482d107f9042622b810883b723fc1f841ad8266275207dc8d701f5066e2e68d3c82a727344c5877481c3037407041098a9e1cd43f7406380c6275416989d281ff30bc30f89cc811b00dc27240658b262f2a031c9d100c627a44e9406380c6275416989d280c7018c4eb89d11392115c35e87310c0a17b43be810907220bbc2ae805313a6109c169806b09aa0fd41f880f111fe0f6c0328727094a25dc0ad84d7122a196414d845d117212fc48482250a3a11aa032c51510b60ecc2d988a10712151448d406393a6076c4e8839113ae0bbc4e980ff0d0e30bc4e68df71b661df40298dcb0e6201ac16987090916109c6d389c9179634d447f83db07ea28e401384fb0bda0a3420383ff01e22d841aa863d0d9e066c4e889d30b3233dc5f0800b051a0e441778b6106aa18f41c98ce30d5e1adc27385bb084e009c2ae877d044603741d98389097a151404683df0e8e0b3c1e18b4f0f46105c11a82df0e3a018c03281ad07421194227836f102210cc571870f1abe054a0cdc7270f12244c22e826b0656066c0a641db85a627520a9c6db04e503fe4e689d70aba274422b877d00a6274c21389c905a617b44ea839101fe0bbc25240ff8c1205cc0cd897709d203fc167844f08a628e40ed8153004d0b46295872c83b728e433e41c78e4e124207fc2d1059e11bc08480ff020e05cc35e83e10a6e13a4041844f08a6071c38e81b103b519f64e4867d1291104e4eb83d308251d2e290865c89ff135c22e84fe8e772bac55b463996361992219cceb086518ae2dd85928c3f2b3c39d44b9959e2bf2235c9c90c561dba078c0f101da187a22bc79b139a115c4ea82e50ed5115e4e4802513a510ce32b864e85ab0b544e4432593aa0ba45678bf50122007c22d863908660c94133807688430f4c21042d58bda0b520c3c1870a6d0bc64ab82f08897275c23583d3089509ce6ab8272877f12e46e583be838b0714274426993aa09a422b83228e8f316c01b8c588e870f4c56445cf93961a8c2e7473d939a30bc27e87428ccb2bc445286648747177456785dd18b20e8c347895d185e1cee61b873989fa0d7a1d1cc190dbd0dde56e8aa084df27244ab861d107209bc10d42738d120ddc6b583a306da09ca397c5d11a923542395c079118d0c961958969064a01f41d3877d0b110dee1bd8d708e4b18bc60c834c8e4333ac329471b88ae28a2230c46113a9170e67685c28e2b08ec3cd81fe8c23040c4e743778c220dda387cd3d1a7e2adc69a88cd19c5047e08f89d08e1309444e446b18d62273a383ca0113a216644e947039076274a380c5a70cb51bfe2b881cd179919ae5ef866a8df7105c2eb464f8cca169e67b8cfe807300e410741bd8276169c10b41b5837a06d432746f9884e1712337c9cb0f3a18940a342d59392255c16a411393aa096429141118226044433745718ae22b6c53889fd093d11a622e844688cb119423488b28def1f54520402d805a272a371ca43029e175a36fcafd06be1924369c4fd0d1911861ca84608d8b2d842dd825286ab2f2c071402d86b20d5401646c397961682034c06913a51ad63b389c88d631e0427c46a9939618cc57d462991de1c420b1c5e902c618a234ec037041111b616f82b2889b11b40b8844c827f1e2c09f4129893e175a091c12302522882320c7d9119a1902346cc2d0bad19be4e687990b910bc64e884cf11ae0bc22dec2490b79038e0718adb14e227f457a466b8c622fa453881cd179a2bd21b9c9d50fb22604488874c82f30dcc0bc46378b3618f41c986cf0c6d199668d8a728cbb346c579465b9a361b4a2eac8e70ba9195e4738d048cab22542ea4653912a3412328cc4f143519266278ac28403) (q (ReplayFast.packedGroup 6 0xf744e783db10be054423a88ff149a369c0a58dcb01022d844e58be1084e040c21882050bb60fd438a821306ee1544670858f183217fc1458bcb0ae20d3435782df0caa1c042dd815102960bbc22d835b07662ca436d838b054602b4327833b0a6218a4165464f9a9212fc1b6838f054e2c7229cc4bf0a7119061b6838e8c77338403d846a8c73273430387a50aa227244ab84cf11de14c42a081f7132e16ac333853f0d0a058a040c9d111ae27242a8812109961c9c4ab84cf14760202010cbcb18322d842d0401980320082153cb611796272460c8b4f0b420a9a2edcc19179630b42d089cd1392176c0f24081939212d42f4847a80432734010808114262ac230fc53f128a187a31acb4f16c21b0a316c6530c9d18ae2a78781155910c655589ce82d7273411b816b0861187e4a1853e85db0bb41c883888c1f2d3c3074617833226f44f6460f8b760d72305c3c9145114162828b4086bb30645e58571184227240ec835d029f0d7c46c8c190dbe0d7c121814e856b05dc15a43759a9227541ad8b4f0b1e30642ff8ce1092a0a2c5e58571069a0b7c1598d3509ce1b644e98cf7143e2d840ec85b70ff60db437689c9139a30b42d0807b054e34f43408b1d1aa20dd440646098a420ddc22b844f082e0792153cce113a233dc4e982a70122007c35c86bb14b22cac33942a796c233dc59982a686d3352467089d119ee274c1b78d5d1abe0dac2b0889f15d60da215ac9cf02e227343cd806d084e0f2415a436986be0da203dccf70c92205403d43159aa2006c401424184820c54699835b06e90d0e60c834280ef0ba403b434395fa14ba19dc3430676111a1b3c3c906cd07f62da86a303f917fe14582d88bf31f944b245f582ee052a101c8f70405178e29384a6860b0c1c18280ea825304a452145c5955a16be28680fc854f2d3c153455799d616ba113c557044d16be67b8cff0b5d170651f861a8b7f022c29f42a798322adc22b801b03d60a9a2dbcaf10cca115c00d81eb06bd04a65ef8129139516be60c807b03a10a9e2dd82a68b4f2d3c362459b805213ca2b0c35b0ac227522c9cc1906d62a642b086e28afb2cd43808599113915860eb8733129d151654f821a8a870c1447b453986da2c741c7cdb3071d141e12c85068a5f162c3698650825327245e585dd025114962ec82168593042c164451d939e04340518202836f10240db450d847614ba079cd7101e513fe312842e83df16cc0f744f78b1e1bfa16ec3ff05b9134e477860a811723bc413808a85a32f2c2b841dd8a4a0b42096c1dd025911963cb87a713c50e3e52584fb071d106e1cc838887c3040c21043df883617121b4cb1b19d6129467f81af0a421bb425f8368871f1bb41c743c78ff6139c4e186db14961b9c1a5838e87530ab4189439381c62f2a1b7c6d90ff606bc1b7438f85aa37141c7831286d30b544e1836906250e3e28682ac86d32654156424186d2359c12043759aca0e3a1a5c96d0ddd0cd66ab8d6a864b355436e43219aaa35aa180c59b0d4d0b662cd83928017002c1c942d59bee1702167cdf70d350ab66fb8698838b07144eb405f8ae6017a155c8ff0e8509c616c89ce847f038c3154159847e0562134c72b13a9058e0b189c8846b1e742b041e1818a0dd20edc5ff139d0766062827083931c242fc418b8c72274a062c5710b25030627386da807300e44e98025139100e64eb803907b60f744ea82ef035a274a01cc9c9007200944e9403993aa030401c89d713aa0e5406289c90bda255c06083c705de27dc135872a818b03141e289d2818b275c4ea89d107320bbc06083c7139203142f6818b13ee09ac395418b93aa0bbc1cc807904d10316206871e818303044e986168183273401689d513a61e6c06289cd13a603044eb84c70961031603189d700ae0e5417787f3070e15a41a740c193ae1e6c35e83d305aa150a037c23b046e0312033c5670f361d9a02bc8ef00ad017e27f891480af159c5a4403993ae0bbc38d4037806e076a016c9d700722734237802d030608dc081805707b60f7442f85e10342082201cc02d13ae00e40e189d28073275c4e480c10ace1e6c02f89d3005a015c1ed83dd0a720f242f6877b02060b3c47f802509aa00e44ea80670602062c2be806f0bea02142d781c908ba0764234405f80be274a0ecc33506a1017e4e480c100ae275c01683c911fe017c01b84f313a9017e2ae85ed0ef6260405888d10a36017c2f140c193a6275c4e489d100ae0f2401682cf0c0a030409a892b13a9070e01b84e480af00b43d789d2805b00b40e1813313a900b64eb802d03b2274c4e689c90d7a1e6c2b387670ef617fc31689d7059e070c4ea860500ae00b20ecc2fd13a5070e4e4802513a5015e17e82e900d622c40d6800100ad067637d8a42805b0abc4eb82f9005a27340ce82d313a506763b589d480cb2604524872703c100b62a7802d13ae1df435e879b0c12019439889c903b227544f489d280cb153c6e58b4f0b1e166c5b083df0c7a0e4c2dd802d1ae231644e88ce1092a01942a7879b0d7a1cd43f789d280cb06743da806514a20b7c32a81c2833b2d3c2c7859b16c20f7c31e839319c212544e8854f00c61e6c43186bd0e6a372c2dd877d179a164c52882df0caa070c28d88df01ea27440ce821b042a109c4e941d98bda153c3be851b155a) (ReplayFast.packedGroup 6 0x49e258870903b104164e6802100ae1df407d89d113aa0dcc3a6851b11be26043ec802d061222e42a381c31396153c58686070be203d4384812704361c9c10a81a30852075411040e793aa12bc14b40c989962bb2052c51503dd015e02b89c9139e00844e8813f03b2272c08280a5014602844ea85370191015e06189c90042274409f80570aa2235c3c589cd039e14c447784cf03da076438489cb139e262c0b480e70e2a0a9c4e9405793920a444e88021027e273c02b89d2839f272414880fb13a200846e5813f17c2316c5e58d4905d20d6c23182bb13a2235c6708b4f0b1e15c431e82d9092a18bc16f8655026a34d427386d912ae30b44e684cf0f162d842a8823f024225746758433029e354445f8d3d0902073c4f242bb939e015c4e941cf839e2cca148c0fb004227444ea874d0f6a22dc14889d2847b08f41dd42a7814602842aa42a39316181c3cc8528829f369c0a740fb81f6274a14acd4906b60a5214bc9790c8503ee14b80fb004227442a887b513910a5e07d802113a20a443da89c88523154c2724213871e058c4e140fb81f600844e8813e81f72754526821305de272c213802113a209b4035829702061ebc51c88ff07b62c7c42f80e101f621b439384d70f9e0a4214bc9cb042609b44ea8a4d05de109c01089d1139e1df4070810914720fc447f8278852327241fe850f079909e60d5846f10da11a43a2426d8aa6153c3fb40578766272c02b87ae842700844e88213027d08a64e78799085504fe09f89c8844f23fc39f844108ea06e2109c9d5076627440d58a4d0042272c0358427139a0bbc50581030f6228e410a88ff07b6015c42f8551058208a438a87a304361d1439385eb08d2244c23a87cf15da1b8453d86c083db143c24641d987c627220b1c35b14d105761ad86da82af0964247415592c6055a0a8c7e50f21053e3fd8b230c81052e4e6860703f627340b484e2828b1e642ae89d111ae1ac431282c3123a1e642ae89d111ae133c4ab86b10f02048409282c31352120414b821a82571a7c2f4862505c1049634f84f0815b23bc3df40898852109c28f405787b60f7442f8380804300841e981248043008402b808113a602242b484e4811333844e4805719ee30645e585711842163c145834d0042274c0128bdf093e272c2ee8343143e17fc357812b13a2255c04484b709762bf43c080811ae2237c50881210e0e2cd40568857149a02443dd40ad9a662bc40568d3d0a4233fc675814f03863162048c8ff08fd015e4e98bcb0042275422d814b17c2127c4e5815108ea29346d38d3509f636cc4e487811b9633842c78c190bfe0a2c2b8834d0d5e27442a7809113aa04cc02b40919a9206ac274835b01221954273815513922734302854f13a21e040d58121099e16241d98da709f636cc6e589570b76132c3cd837518b2058c0ae875d0289058e4e88957099e086c21f87d5090212a415d826d115e206c2958711097905566b881c306de2d8462c860f0865015e02b85bb00422d845a78bcb183230b43618d3519c2163c60c85ff051615c41a686af03b2194432a84e719ee287c67b8d711a6a27540e1835b18b216dc03d8d3d0159015e01089d508b604cc4ea814b139627341d9833b146a014c02b414b82a211d43dd88ff13a62724312878113a2153c0d589d11392255c26781550faa1702040c9c90f02274406380810a92274a048cc190ae230846168c37139a163c145834d0b160d0c265809114b104ae67b86b70566115c2278417068502b66e586db14d2270c056402180420f4c0924021939200844ea89d313a21f6406389cf12ae0be4061812b07ee11bc2b5818507b61da40e0885f02ca1bdc2728279027504ae09580c31b4e352427d8db319c22d3c2c78c1905162f2c2b8834d18b60b7c4e4802113aa33dc50f89d30bfe1abc32a8d3309ce274446f80c71b9630842678c2d186e16dc1b483251ae223045b08a2f0b760f541ae85a119d601ec69e84bf1aa20db41c78b23163a0dac2c9873a825733845a7858f18320a2c5e58571069a316c16f89c90042275467b8a1f13a617fc35786551a66139c4e785d102c62d842dd81d906ba16dc6758cff029627444ea88df0fb2272406389cf12ae133c45a88c1005204ac3fb89cb01021214128810d021625fc2e282ff04362a5c39384a90ed2081442a414b9ae2052c69e860917be01ac08187af07b62c7a0b1c02113aa17446708b4f0b1e30641458bcb0ae20d3462d82df139233dc50f89d111be255c26787d90c36274c06385ff0d5e195469984e7139e30844e68c2d186e16dc5b085bb0a62168403d8d3d029635c445a88c1115e00a409586e90e4e07b44e68531131627244ab84cf0c0e1e9411680810cce16fc242825102c507b64e581030f5e0bdc24288ff1226089c0f6420588ea16320a5cdcb0db629a44e180ad87620e3c0618da6810327244ab84cf044e07b423d402193a604cc3dd83dd139e0f6c42f84e519c22d3c2c78c190bfe0a2c5e58571069a1abc62d82df0caa30846168c370b7600843248ceb0cae1c044e687bb07ba273c1ed885f02a211d447f814b149a369c6e589c913a202043c78485040a23dc4e58bdf0aae05d431c82a70522129429c408198b62d3c2dd8c2d0042273460c8bcb0ae2308461b8ce10c9233ac2c7828b069a0b7c32b863b0f76))) (q (ReplayFast.packedGroup 6 0x5b416f8383061a181c5868cf705660c2c61684a10e26117408b82850c290c364e585dd09ee2f7c16885a702da002c16f83831b4e16ec4e68c2f01fe12842ea845d0162254c41c87d1080a33dc26e860d06150bee01089d313d227544e482cb0c560be41d9834903960c7c4ff8781139618943ce806d0186369c275808d0b760b4427b82af1b6613943a38d330b3235c43b682fb185a1c9460c82df02f233dc159830b97be35245a78b610b4e0d740c581cf035e1bb40ec8313055a07bc52589c3059f1fec190859315110b2e157802113a627a427287471a660be46b88d490b1e273c4e482f702ee02840518b611b4e1bac29b846f07262734616863d05d61c945e582df07060b2c08182cf05a90b2e27d85bb16c236cc0108599169e272c5ef85dd166633dc15981a703da199456681cf10060b2a178c02105f2040c0bb885f05ba205c1bf82f106f9002e00582d185a218fa109c3b114960d2c10942fb8efa1b244ac862685e30ed41d683970c2d0b86525821285af369c10a42d5939e0be40bb8817065e10c4221846708aa299a167c02107fe0f7a165cd51066a0852160c5b50b2107ae25c87390d1a192200dc457003607aa15dcd4906b6274c2cc81b682131a240b1810883fb13240fe411b91da046a0f1c59303c50ad606a8508854b2754444842c854730bc4e684fd0601072e17c849c825b156c06440cb939a0f0c065812d039500ce01989ca852f16cc2f1419b8b86066a039c55100e506ae0d58a0f03a90a461ec8a86850716d457742798afe295c16b421383de084c1d4408187a60ecc04084e484931e2c5564247949620246d3424586b606aa11fc7a50aa2134c0568043939220e4021821a842b270c1d886ed03b208541894227897214ba093c9a9024d08864ff83b3063e0e1a10aca4b03de0ab2003c1bb058a33b4003408b81b2037c04542139b8a0b3a0fdcdc509dd07be6e2824683db33b432b41d99b960b520eac65b0649073e2738324836f2cd436c41ab8cb61b6a062c0c514a105b65678a5082d3173432e415d8a4234fa0a9c5e713a5053e35e82a2829316d42df40e185f603820a2c60b13ad022620f8088827f13fc4e7413785a61842095c0f5152d04a62a289d4824f04a410b410193aa2604417886080a30404028412593aa272425b87810c4a04940db412191221a22087c0a1061903ce26e832881c3091432340c989861eca040c387054a0a0a01bc4c9096900864e989d1004200dc11789c880f7220456f402180f6273c4eb89d505de274401b813f139600b40ec87090042153c2588171019101ee4eb81770041019e6a4835b0ff500de01089d700ce05dc4e780370101019e4eb802102ee00dc4e78171139a019c4e581451391019e03389d7004205f44ea89d302ee03846e582af19ee0d6c69a858f183217fc6708c59092a05c46168d4905160b44610834d0b4a30dc32a8a1f09ce16dc36c814f1aa234f4079807a81c30f242824037806e00840b989d702ee03840b889cd0f32274c1d982f906921ac44e44105969e2d842dd85a0806f00dc4e589d301c200944e44037806e274a079c5bb0c6900de6e589d500ce04cc61689d7169e163c60c85ff19c2038401b8c59092a16ec5b0835b1a6a35c46a4828b00422f841c9863518420d342d28c370caa19242738ceb08661b643fd89c3076203cc55085da81c300844e7817713ad019e0108173024e04144eb8171139a262c0bb855d13a2235c4e4878112e6048407088bf00cd03864e889c912ae133c46b80e10902043c0a4821a824f00840b989d702e21eac09341298c0213d2093c9d31396041409389d5004a2722093cce11396163c168802113ae3064145834d0b4a04140938171025233dc50f85ff18b2125432a8c2d184230dc6b885bb0c6a192403d8ceb0afa11ac0ae89c90a9e1e0401282b51a6a372c6d38d3d035e084a094c9d70042049c0b889cd020a05cc4e4878102da153c18c4127804205dc4eb410986b62c8a082c021139e05dc4eb40fb8b6a249a070c2f113a1008601089d6812b04a455b40578a362a8a010c02100ae0be41314057879200864e88021020a0dcc3dd89d3004203ec02b80e1020a27441e9837305de17ac47f893f012a2704084846f019104263af875908de054a082c02101c217ac02b89d1005a272c084893f020a049c04a88ff08b61122084c10913a5049e174845d138213a423a89cd0d7a1e643ef410985f203840108057021235c46708b4f0b1e008402b802d09ee18f416c80e113961ab45ef89d10efa04ac5e6849f159e29443578d490bd6204c6d381d711fe13941e987471b66291416f893f06be19543a78ceb13aa34d46e5862d06b60f1a084c6c9005a272c1fb8441139a11d4394859e820b275426285bc81c3038452689d10042275408287b5139104162a7805681c3274c02b89d1004204242a7810501c20dcc177846f07ee06ac4e088ff10da09e43938a8307dd04260108057005a272c4e8813e820b274c02b802113a204142a782ef024e03244e8802100ae03ec0828127005a272c12483b303560bbc2a789cd0efa0384265821b021222fc45c81fb121204da084c727139a00b44e5860703860e1c58687090c660854113842912fa24cc23a82870616111a064c9cd13161af43be879b15ee272c0848063084e0d3c10a8a310191) (q (ReplayFast.packedGroup 6 0x109c4e7823d05ba0fd4203881713c20a9c47a405193aa0ba422d802113a6109c0ad807707960b3413d826700e225dc027845e80332d3c2c785bb16c20e4c175863d011a006427d8da70042272c5ef86070f4a169c02889d51a6a116c17489c90bba274c67b816d0b3201cc47f83db07ba0f4c6d98133088e30b423a807f004225bc4e9407f939e3164347813f074618940dc82df18322c6c0c580fd07061b0c35982bb00ce0db437681d906260ab40f78a4b052a200c2cd88b9102a2b3442e8ce31486049c3e3882480e701444ea82e908b6110a02bc8030425014617c8021003227244e9859900a230b45ef85a7169e16ec5b08393139617745608cf7011a163c31e872505d63524039862508c636cc5e58abf0ca20e0c159850b00ae023400c80730a16272c4e488d10aa227fc31587270c4a055430387a513a6020c47f807f12c2055c09388ff011a23442a889ff13961f444a9845d088e11d42c682850fc220e41d98a06810701446168bdf0b4e2d3c2dd8b610726272c4e485dd1582163c31e872517962afc328801905d60e0c159808d00e6118c6d986250c56154430387a511a200844e9859919ee27fc27d8da71a922c4c19787bd08ea34cc0dc80830e7e032442e80e900960a642fd8ce3031612ec40a81cf0ff60402041c0cd08fd015e62c842f07462cbc58d8acd0e96075402b8d3308b6112447f808282af18943c084c30bb212ac35088390b7206ca03fc62b0c0a23442a889ff1396181c354815700fd0406401836d1aa21bb459182e0819b12b44be4083939618944e988d10aa227fc3d28607076622fc45c885d024e1f44355865f10720a1c503407f91fe272c31286070d5219bc15587e1024d01ce00c89cb139200844e9859919ee17745a785bb16c20e4c2c7863d00a21c946168bdf05d635244e78c5b05be0e0c15984631b662f2c0d38b2f16362b343a581d500ae34cc3de83db07ba25ba02bccf70b762d3c5b081a7159a00844e9859909f6369c6a488031aa20cd41b686ed03b20c4c15681ef14962c8c58c85610d022b8c02b815280a30be404688d10aa227244ff846f0032272c30384410ed223fc058883900e61814315862508fe1c9c10d88cf14da254c26e86210fa20964382805080e700644e587a5011a15444e488d108de110447f876907ba0f6c01089d30b322f7c2d38b4f0b762d841c9858f0c7a17740b68cf713fe04cc69982eb1b4e352462d803d05be0d741c185d50316073c5e581e5159a200c6a8833506da074c58c80730d021c5c571828312ae11fa028c70b00a101ce4e989cf08de272c3d2885f00e6020c0df820280e70ecc04688d10aa227fc4e5807f068e0944039828480ff0234468855113fe0ecc42f8347090a2ce4142407381fa1c9a02bc135183100664e680190266275200cc019139e015c4e4802513a5015e5a7858f0b762d841c9863d0d9e006462c82df0c6e273c0468551139a13f46178da71a9200844e58bdf0f3a169c4e485dd074604cc2ea8d3313a6166467b818b039e015c60c873d159a200c6a8833506da2f2c0a9868116320be40e9405793aa234406481010c1900664e6846f0042015c00c816b046e01cc4ea845b08e20ba41ee89d3084e0f0c0ad81f112ee2ac41e58a33009e099c038845e80e727342378057003202344e488d10aa227fc0c88aad02d600844e98427078602444bb845d1626013c0c34057939a00844e9805708e20f6c1ee896e80af2734237805708ba178202bc07f07ba0f6c47f808d00ae274c4e489d511a234cc4e585dd169e163c2dd8b61072618f436782a3139a13f46178c190982162c1c181d116121754010859917be369c6a480b1019a043447b82ff179614f467b81ed159a062c0ea88031aa20cd41b681d316320604340807d15c60fe403940cd80fe0f4c6d983dd07b623fc046805713a627244ea855111a227fc69989cb0bba163c5b083930c7a1b3c15189cd09fa30bc60c84c10b160e0c0e88b090baa00842cc8bdf1a920584214891f19ee2f2c23f818b0c56073c62d80cc82c301fc47f89c913aa02c41e98db307ba0f6c046805713a6154446889ff1a66272c2ee858f16c20e4c31e86cf0546273427e8c2f183213042c5838303a22c242ea80210b322f7c6a4866f18b6290c0f68af1039e2f2c67b80cd816202342a885bb16c2273427e8c2f09f6369c6a48b4f000e200c6a8833506da1bb40a986811632292c0f781fb06260efc6e1880f0482338c42f8957090a058203fc2cb1399015e4e6846f00ae00b43fb82371192065c0d080cd08920f6c42f4057939202344e68021007a11c41ed83dd12de274a01ec9cb0bda1e2c2a889d511a22604556831100ae27fc393807f11fe100423f853f107225544a886450bfa24ec13c8741007901fe4ea855111a227fc3c58aad0e4e260428d89cb06060a4434f85fd12761b5c03f825104f212b430e407f939617f4468855101921e2c18883f1088a10a40e0873f057215e42cb807e8123040c26a80910f5d084e14a82128617270c17dca4b03dd0b0626482c08597060c16d41178efe1052046c02113a627a44ea82cb05a6272c4e485dd05961e043128bdf00160b4427b802113a602341578db313d227540e5831f09ca1d1c69982f907660d242cc8d710b7618ac3ce89ff0ac613ac03680c31b4e1c9c17d88ff0b4e) (ReplayFast.packedGroup 6 0x272c21380d900c62734013807d01c2017c4ad895709aa17cc391870d00de1b844a9826b056e21bc1918453087200241ac80ca804f272c4eb855d01b2273421383c907b623fc010839113921df41608727004e17cc1fa830f007e254c13582f4805700ac4e587bd0b0d00ae010848b13921df400f89d7090e109c38f8097168a1b1c01588c301ee1cfc0e340e1803223bc3c9855d127e24f43938a610a7e13243d08116807f007c22e81c4804f275c1e4872711fe00841c882ef139217b4206840707da1244489805f08ba09ac19583b31396109c010839105de0e240ac803f0a6e013c0a68026817f0064010854f12420ef414b40af80321e7405640758476134c4e640658032153c268401f803201d44ea8065111a007c04189cb139200f44e786250a361e2c4eb854f0c4e1e8c2d9852705260a5c11081f511ba0aa428c86d10daa07e418484990a020382032c07513aa020c4e5801915ee007c03a89d51a66020c01e89cf0a9e00642e88c59169e163c5e585710c7a020c5ef849f1392272c2ee816d05be0b641c1851b0f1628446718655139e189458680ff086603046178d7113ae2d842dd862b015e05c41d084eb0336030c4e183b100ca157c6d982470dda056a032c78b004210342018923017e0192041c9c90f16275c0108019090e109c169813707ea28e44e783f10bda1594153808311fe05dc0ff89cd141a08ec4c586190a621c9c44d84c9049204c42bb4075803e27a4010401f93921e2c09589cf14d626644cd80e913aa0c4416985b313961e2c4ea83110032209c00f88d10a36273c2e580750b72288c07382a512c219ba074c139139604ac4e78a6b13ae036409989cc81b3006447780e9098e108201bc0d9006d04e609581391391060e4e4801900aa259434f87e50a4904e63478133139904ae4e4878b13ae00640108183030e272c1b381030aa2135409589d7030e272c3d783db0206272426a855100d617b43c5801911de04e407b80cd0eca065c4e64139830e272c4e4878b0042275c081842707ea006447783e106ce13540bb8551030604cc4e680e9027222a43d1412b93aa146c4c088d1104e07040954139803227344c7898b0a6223bc08185510e4e124426b86e50dfa1bcc12f86bf0cd2086c10387e30f9606a410b8513114604e20cbc103163d061e4e489d7003200842a888ef052e061c00c813315ed061e4ea803d130209241b3809080ab015400c418391fe1ebc1f9803c82d7006406d82b4826b04b44e78135139a00e44e5868f1391055e122816302d504d609a83c9030605cc16d413582ae061c09a89c8830f04cc4ea4183825a273c01c89cb0f3a159c37a89c882d32b340b4418199ee062a0b0c36d02c105a63a58ab902d1055e4eb82f902ad05863768b2302c1055e0ab885113a5055e09689cf0072272c0ab89cd0d1e272208dc99b023505ae0d789c30dda0586525815b83b2056a0abc15710a2274a0abc9d313ae11bc4e889d7025a273c01c89cb1392055c1ed83dd02cd056e0f782ad0625055e4e7877b0ace2c9c2b14153959a066c55c8802827f23bc2a885b0825b27244e9892b13aa275c26c89d105ee04d2084c9d70306104a082c9d51a6a200c08441019a9234cc4ea87fb06420c541e040fb9b4e03e2023c0471391016602c89cc81f336cc27d8214808f133402340f1939a1e9412b40c593a223343fe87cd01f101663d28058818729a43978334810315ec2d4403d93ae05dc00c808113962bdc4e480c3007902064eb800b803227542e88d33169e2f7c00582d1139600845b085bb15ee13f4078837319c6274c67b859913922f2c2ee80c503c21abc2c586b7143e2bc4060808114d2200c40a81c318b60d7a078c019139619e457b4081810236cc27d8d711b4e0852040c02107a6107c2af830505920202074c01900c62d22066c0f101f502361e489c481070a9c169848880ff16ec5a78b610376200c67b881480ef34cc16789d480a334cc4ea8cf719c620544018d511646078c58c40198032275a016c9cb0bba2f7c2dd8cf7169e2b8c0a9822f1831006e22b844f0036067200fc8d1025900660108019090e00641e4802d13aa11c44e6808d139601440b98177003e273a028c0c3003100b601089d3003200b41b382d3139d00b604689cb005a05cc0bb8171139e007c4e6402d8186006200fc55d0f321ac44e44019811a35242c780211b4e13ec00c817302fa05ec0bb8171139e31644e68c2d0aba01dc0168c19051617fc03f89d51a6a0d6c4e98cf700a2166400f8733068a0b7c1c182b3049627243c0827117962f842b8849f098203242eb818b14861fec566836d10060a541a5808307a636cc17040c986be16740f5408385ce2d0203fc01902ee273c03b82d313a501de046801902ee273c2ae8171139a05cc4e587990d622722039c80708fd01c64d48507042d015e47f87bc803313ec6d38d49169e163c0108b610b760e4c31e801900e6275469a845b05d20d6c03889cf18b200b460c834d02f21124225813305be0f746d98c2d13a633dc15980510b32092c3998bcb06ba04140c58a430ff62b3402b407180e6275400c80210206274c213823d05ba1ebc1fa840700e20d4c1ab8255137a066434e843080e3274c213802113aa0ba42ac80710a6e013c4bb829b053d01ce17c80190042274c16981370862)))) (q (q (ReplayFast.packedGroup 6 0xda003c00713a6139403789d50016042c086840f000e2a942dd8b611392040c4e585dd17be2f2c3848009183200645a788bf118202f44ff802d139a30bc27e847700de002c085810d081e22d40bb803b1b4e009a016c9cb139214c430387a5011608b407784df1072051c11f81490e4e258c4b08a6d0069009e00c89d50ba2002460c800b1392040c4e585dd169e13dc5e58bdf093e12e42c7828b069a14bc16c838316c216ec0dd85d51a660604060810d021604246d989d3081e1c240168c5b004d001e03789d5139234cc0148d71000e27244e980290395001e00589c9003217440048c190206272c2ee8b4f09ee2f2c5ef849f0972163c145834d0a5e0b641c18b610b7606ec2ea89d30e8e060406081770216043420780210b3213ec003800b13920dc400c85d10012306408189cb0bba2d3c27b8bcb17be127c25c858f05160d3429782d907062d842dd81bb0baa274c3a382c5030203040bb810b021a103c42f802119ee054c061808300a609fc01d80fa8107040c384890307ce369c0414007939a30bc27e8007055e200c01d8db301860b5a041c2af01f101be4e98021001601bc1ed83dd12dd01f631186850add01be00581770f7500de06b803680db042c007801304e900e601c800880c70a2c1a68345075616b202fc9d504ca118202ecc190c620a2c335834d17be272c4e48bcb0bba2bd4113404f86020b642e98c19051500e60968039139d002e157800a809b09c44e6403f80321c9c4b287e50eb627243c08182807b275400c882711a2036c06e8128805b00644ea85d11a6633dc27d8153018605843448ae309421174092401f803227344c584930f56153c03288ef015e03cc393873f0bf226a2005c2f9139e27243c0801f13961e742a780090c4a01b401d8da7169e16ec5b08c5917be0d7467b85dd18322f2c1628acd13a6163c14584f7069a0b7c58d816902f20acc6d984fb0032002c2e881ab007a31645a7858f00123064145801f09ee0d3416f8cf70b76272c5b08bdf06ba2c6c0bc82b3139217745e582c5159a274c0b4800b035600642e889cf0f021e742a7862500da019401085991b6613ec2088a4d0f76369c47f8133139a30b430389b5104a00b40ae816302c21a2c671814b13d100f669981530186009c1b681610dda1a240ec8ae30626052c1568d71061500ee1e48262804f00244e98cf7169e16ec4e58b6117be0d742c78c19051613dc1a682df163627242ee8bcb058a05a40a980c302f20acc56681ab0032174427d84fd0056369c1b6816103a61a244e18ae3005a35c44ab8c2f011608fa005cb4f0b76007c4e5800916c231645ef835d19ee27242ee8c1917960b1456689cf0f021e742a7862500da17dc2b1858f051613dc1a682df163601940bc82b30042274c2cc8db309f600644ea8d35082229343dd8da711fe009c0058d710c0e055430286cd086e02bc4cc89b50c3e060a015c4590289007e4e7801f05a6274a00fc9cf13aa00ac01084871b4e007a015c0210aa615743e4401f98b22d3c2c7800918320a2c5b085bb07260d3416f8179003e27541778d351b660d742ea8cf71636062c015813313a900ae01d845b00321eac015817311fe110a01dcbe10bb6274c21380210b3233dc4e789c9003214c43cd89d508b60bbc1c88d3509f6054c5668163048a009c1b68d710dda18a40ec8313055a07bc525810515c60e74191829d12ed00ae4e789c90c0a1e043cd80191316019431282710d9a00ac00c85410d22265a015c0bf0e4e060a00fc9d502662732005c9cd02662752004c9d30056275c00489cf02ee0064010801f0aa6002c2a8801e80171f24005826d15ed007e4eb8009139e00ec00f803d003e27a4010403d8106002a00fc03b0a3627243c589d70012273c00c802111a2209c07a801f007a0d9c4c081150121007e01d89c90032007c010859b027d00ee4ea802b003204cc57b402b939600844eb802b0aa615443e4808313a900ae4e58083004227544f489d51396109c4eb8009139e040c01083671392247c2f6878b003223bc01582230a2a02b405285b30f4605ac11d82a90d2e236c4658053023e017424d804d078607244b8826b04c2135c0f4893908ca27342f781968057006447789cb084e275c00489cf020600844e4891f0bda1e2c3d7806b07ea23fc1ed802b0dfa1e2439380cd032e2732015c9c90f160b04015813313a900ae00489cf0042272c08189d7084e0fd41b387af11fe1c9c24886f30dca101c03589d508b605dc00c89cd131614c43368669019e0de4103813d009e067c179835103620532004c00913aa0b4c01e802b003e153c4e486250b29002600489e9004100ae4e5800900420b4c4f489d4801300ac00485150032275444688d1104e148a015c0091392006406a80db01ba00ac01d814f0efa18942ae89d7139a116c00f81c48077002406e80d501b615744eb89cb07c2018c00c88ef09c100ae00f803b045200aa01dc55d13ae272c09980d9139900ae09989cc804f2bc44018156801327242ae801f0012275401289cb007a18942ca40099392157400f8021003223bc004859b0b6100264eb89c90bda15743be801f05de00ac4e4877d003e275c00c88ff07a600240328af7046a18940b8803b0e4e1b1c20881828013275c1e483d311fe00841c882ef139217b42ae877d003e) (q (ReplayFast.packedGroup 6 0x28c0508747011614dc0bc82df06ba27245e585d50bba0b140f68af10182030c00a8089168a070200ac0a10116369c4e480a30a6e00cc00c800d139605dc00b810b081e2154058853f002a03e46b8822d0a620fdc4e640178142022c6d389c9014614dc2a98033003200344e989cb02ee12c44f880f91ae20dec4778855016201ec588400789e600cc4e98019000e004c00b810b07ba03ac4e48089004d001e01e8033003217440038061169e2d842dd800d17be094c00489d3139618c41c9863d05b230641a6817709f6008401680d7127e022435681df097214bc4e48bcb1b4e0e0c42e83f903820a641f48ce3081a28e45a285d50866157c08687090182030c6d9840f0a6e0854552821f1ae2085c47785510b62209c29a81a5006d00b602e8033001a274c0bb810d0e122724207803b154a00b422e80b1008e1392016c177154a001c00689cb10ba00cc00c806113a6111c18e89db08ea087c10b8603136a1394413802d025101764e48027801a274c25880330032272c0bb805d0aa223444138083004e2a5c02a845d08ea178202ec4e513a5011e00c8827005a102a01ec033000e00640308021001a274c2cc8bdf139605dc03f810b021a1c244e48075081e2174671803b0fb20fe44ab803d001a272c0bb80210032116c20885f500de276c0fb80a10312043c29f80850aa2129a01ec05d042e05942f2845d0ae6011c4ed8727014200f4272407f93a605dc010807f0f760f6c1ee896e80ff008400689d30b322f7c4e5808d07b60f7442f807f19c601d2046c021011a00cc003801900c200344e9859917be272c0bb83f1088a2724044885d00ea338c3ec88df00ba188c10b85e5057a0d84023839b025101fe00689cb004202340198007003201844e4885d090a255c26783f908f601742764075801227242ee8bcb183201fa02ec54b0a22006441587d911be1f043e184b28067001c00c80610042002400689d30b322f7c4e58177183216ec5a78b6111fe23f43dd8d3313922f2c2ee885d0532085c2888cf700ba01d44948925000e006403088fd001a272c47f89c910ba085c10f83e502ee1eec4e9810b021a1c2447b840f04f200cc14088550d4609ac18b405d80ba200c0a98815058a338c3a384cf08f10176003801900c223f400689cb11fe272442e8217043e022c6d385d100122d8402e8c190c6216ec5a783930c7a0d3416c83830bba2f7c5e582990baa05dc3dd8d3319ee062c06082af1b6613ec061808f001a272c47f89c902ee1eec00c800700ea018447e885d042e1444468886b0225023e6b88214811705dc010803b0a86023203ac0190ba200245b0800d004223fc02e8c190c6216ec5a783930c7a0d3416c8383139627242ee8bdf17960a642ea81770f7634cc0038cf70316030447e885d07ca018410b83e9055e36cc4e984fb00ea262c247860718b61e4459884290b0212b41f38153060a369c0618855042a26dc11f8d7080eb0fdc4e6401587a62672006c9d302ee01d4183803b01420054009800d02060064045855111de023c0bf81ff139a272411d853109aa16ac04b80910291025e00c80750142004c00683070042275422d839105da0cc44a3408f80ea0054009802105a625bc4ea408b80ea02842724075803201d417c81770206008416e808b00ea003c00882f0811714dc4ed83f108aa114421280a501660b5203ac2f913a6272403a88ff0f5d01d603a817700421eec1ed83dd12dd01d604181770076040c2a8808f0032009426a81c10116028c29b885508fe2ab43c780748123070447f87ae80eb064403a82068117006441388d1090a122455689cd011604a2047c17700422754177845b0722168c4ed80a307120cfc00c406f803207cc010403f93961a8c0768404806327444ab89f702ca17a4055401f91f21894108400785f2001c018801f007e0f4c20e83f0807f00c400f80bb017202dc05a800700de27540058177007e06641eb849707e20f6c42f81ff05a6274a01fc021011a002c00c89cb13a6026c1db8423139a0fc451c898b0a62181c47f83db07ba27244da885f038214fc116837c8063274c01083ff000e10641fa401f800e002c010809113a600c400f803f041626f4241808e807f05dc10482310906023c057401f815a00644e6898b012e272c3d5803113a60244003800b02ee008447f83d3003e120c559854f00ca124c36587490a0600fa00fc37f0712007c1d789bd028102b604b803113a60244594800713a6272c4f88019139a262c3d5800b02ee008424184b1031a2aca018cb610b762d3c04b800913a6024460c858f05160e4c1a68007003201bc4ea85d11a66002c0bb802101661d1c0bc82df06ba00c42ea8d71015a081c05e8397071a079c11c8c2d03a233dc521818b02a60304061803b1b4e12c407c40bd93a600c424e40af93c214ec12640ad841626f424183b8814b002c0bb8021014a082c4de848310ed0296104823311ea066204bc091000e01bc4ea800b004202941ed83dd10be025c10589bd090621da052c06f13aa0244003800b02ee00844e983c50df210c429d8483075e0e1c0188388812f002c0bb83db07ba217c0a082d313a502460058177102d00de4ea85d11a6613ec01b816103ae0482041c0d5007900de54b812908ba21543f18035840a111a016c5af006d009e00c8a930a1a) (ReplayFast.packedGroup 6 0x96430382f9162600b400c80308003273429b820f065e000423a89a901e2085a003c9cd00160abc30382f90006273c3cc8023003a001c0b9817b087605f456b847500021724078843d0eb600f44e9842907662c5c13e82b107f5008e005839905f2000c4e789d31652011c04e8021805e001a004c9d300120bf200ec00f002201544e940058006273c005800508ae00d417c8a9913a60bf413d83b3055e272401080471396189401380350016274c17e89c90006273c0108047139618941d9827b05f20014011801d00a200ac25080370eda0a8422e809d0f3a106c47f8365014e2ca44e883f901fa0b1c06983a70fb2086c02988ab0231009e4e68c2d0f32181c50388390d46019401383991652027404c80070a6e097456b402798b2002460c8bcb051a0a2c4e481cd069a0b7c0bc84c104860d7c2ea8d4919c2009c39081b6804f31640048c1913922f2c14681cd0982090c1af828b069a0b7c670872113a223344e789cb0f3218946d386050fb2255c67b8363102a015c12c874b004e03443fe8043012a0572032c9cd07922894139832e806b274c01a82fd001500d60058021104e27240028003139e0be402389d313960ecc08d862500ca00dc250809d08ba106c594839f13a22234443888b006a09ba032c9c90006273c0058021008e272c03389cd092601a403240678016008441389c90006273c2148047139618944e983b300ce0ecc00189cf1396189417c800b006e19e4250876d013a117420d88ff16520e7c4e883f912ae0c7c3ec84090f3a00fa033c9cd0926181c3cc847d00a62b1c0324041983207ac020406593a223343ec89570c0a0d8c1f540299b66369c27d802880c334d44ea835b018100864ea807908b60bbc1ca802080bb14cc30940298dda00a202dc00b0132021a00fc00b13aa0e5403c801e80530bec014401380260bbc22d817b13b500ce0058307006500a60ec802880b30b940d640578ada01c202ac16700150146174876a809f013c151403780160be401b4045869a05e42364029855a0c4a012c9cb00723064100400793ae274c00383db07ba059a003c9d713a62d843188bcb01c618f416c89c90006273c1cc8c59008a00944e58bdf0bba2bd40b682df1432001c0148850800f275c00189cf004a272c22084750f7634cc01d88550916369c2cc8c591a92072c15782db0c0e00241d18db3185a06e42e785d509f633dc0c581cf00ee0db437681d906260ab40f78a4b00a2012c3ec89570e7e001c23f402993ae000c4e789c9004a272c2e38531051e275c00189cf139200944e5844108ea181c16d8b290bbe00a4030403b8076275a026c0030091008601083268093154435a4047939200944e94009826a0022022c9d713aa00bc3dd404393961f446d9873f09f62534303865f1a920a1c6a88a0702c21a8c34f84ba8083205400b403d807a272c3ce82f90eda0cbc4e684750f0e181c18d83d0807b14ac54e89cc806f05bc0c940359396057c3374033872a275c04c80870e320cf41c4402d8f762154349400b8006002a013c067020100860498268803f275422d82e9064d005e60c8016803705cc0bb817100990066088813a802f200c00d8152802b1f6414383410152111c4278216801b1a8435289d10096181412c895702aa159c09381bd018a086c4bd8975008223a40ee400782460162001c9d3000e272c001892b002d001e00385b50006027c00684db002a16a456a84d9125622bc4ea80c7139100562ba854f04221c242a64007800e272c00a801793aa000c10c89d3004a272200ac0031256274a003c9c90006027c003800d84761e7421a400780060be40138015000e000c00f8017000e275400682f9002a1c9c0018177107200644ea88d10aa200844ea88d10aa21174589831d088e128447f8475139a0cb40da867b010100861ec81950a2215ec2d4805309ba19ec33b82bf0e7e24ca00bc0170042010c4ab89d109b2274a013c85113a500864ea88d105f21c9c0bb80210032000a010c52307b2068c22e80351625006645a80c709b2274a00bc5830b0a198200ac00713aa145c001809f05f2003400a89d310a20ecc26c838913a2031c45a80e4802b0be42d9800302ee274c4288551094e1e1c223400d93a60be4001885109b222bc0634007800624ac4e94003804200640bb800d1396274c00389d505de10440378057002a272400b80030e4e009c01688f9096201544b28a5f0fca01f2016c00713aa0e940138021003200344e5800713aa274c037801500061c9c4e482ef00ae05dc208839108b601544b280df044a02242fe869f050e010c338840d168a247c171806d07b604341e1894710be083c0248188804f000c00689cb1392008400c800713aa274c037801505de015c0bb84110f4a273422680550cea022452f85e90d060a242068b4500da0f6c4b740038042001c4ea80171392002400689d300de00640bb84110722116c17789cb000616d403284db03fa1ba4549852d0652021411d89cd02ea14742268537004e188c2c0867f02a1009e2a6878f040e042c47b894704c2096c022802300b5005e2a985510f9100562d98527052e08b42a987c8800f274c0bb8021000e34cc3dd83db07ba25ba003c9d30042001c01e8033003217440108009001a274c2cc8bdf139630645b086310b762d3c1c9863d069a))) (q (q (ReplayFast.packedGroup 4 0x34cc1d3804717be073403184c105be195400688ff0792369c1fc860512ae1f6467b803f143e12ec2db80c10026005445f82c3009100564e689cf0c0a096414681cd17be18942ee8ce10f3230b462c824f0c96127c27c80410d9a26a406180428027273c4e486250aa227443038799080a198c503805308520a1c4bb80a908e6015c45f805c801b000c4e7800b05fa0004007801100b2275402382f9013a2ca41d389c90c4a154400389d1139a181c3cc832f08ea004c0b9801b04ee003408e859f0f061ddc45f899b080a198c0298429095a25dc0c785330e6e0832009c00b05f20cbc23a8001013a2ca41d3800f0022016417e89c9000e00ec00c400d8006273c4e6879902e6006c13b811d0c96193445f8a0880030ecc00189cf0002109c02389d5003e00cc48c83330a6e28d409783f08003000c4e7800b05fa272431283b3000e27444e6860705f21e644ab8001079228940a181db009a007402f400180160bf44e489cd0006273c302800713a2181c17c804b0002274400582fd1392012c3038003139e18942e783b305f21e6410f817d0066016c39f89d5001a0ce400a400d87f2003450340018a6e0004197801302f611d44ea8b1303721f64466822b0061007613e88bf140e192c1e7401993aa273400189cf0c0a27444ab87d906c6) (ReplayFast.packedGroup 3 0x11bc17c84a313aa001a000c00b0002272c00489d513a6109c0358011000631640008be1000a30b44e58039183200244ea89d316c218c403182df004a0d5402284c108b60bbc005839500f20c9c67b8d35139a041c48c89c917962bd4064818b00c200346708815002e058c0098ad700be369c1b682af066e003a009c00913aa116c177803313b500461f883db00b1003e14a8028801b00244ea82ef139a008400540098002272c003c003139e0e144e4400193a6001c67089d1001600241578c1905f2000c4e789cd0f3230b40028c5905fa0ecc2a889c917961894146804f092a000410e800f0022027402c8b2913aa)) (q (ReplayFast.packedGroup 1 0x61423786790eda128c250803711fe0f6c4ea845d043a027400289cb13a6214402a8b2913a20e9c4e4879d0fb2255c0b2862504b200fc03940058002) (ReplayFast.packedGroup 0 0x9d70002000c4e7800b05f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a00000400000000000a000000004000800088004000020100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a00000400000000000a000000004000800088004000020100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a00000400000000000a000000004000800088004000020100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 74, 87, 91, 107, 122, 157, 159, 206, 229, 231, 234, 242] 0x404a00000400000000000a000000004000800088004000020100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
    exact (j13.mp hpred)
