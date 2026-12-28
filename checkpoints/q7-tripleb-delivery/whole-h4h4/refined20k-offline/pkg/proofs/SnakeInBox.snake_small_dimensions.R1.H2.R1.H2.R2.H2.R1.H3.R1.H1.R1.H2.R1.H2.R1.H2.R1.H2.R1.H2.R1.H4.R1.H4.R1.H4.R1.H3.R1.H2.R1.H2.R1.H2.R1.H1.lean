import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21842c857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de33c5788f)) (.fork (leaf 0x16629c51883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d432835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc4d82302)) (leaf 0x1de2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f4768bd)) (.fork (leaf 0x13e2644b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb4561234)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a22c448889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c6a859)) (.fork (leaf 0x1da1b42682d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8c5)) (leaf 0x1161a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d633c6588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x14227c1081f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x121812)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842e851) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644b889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbd5732e4)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635469893)) (.fork (leaf 0x1d21e434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb215c2a853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c4768b1)) (.fork (leaf 0x13224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xdb5af24a)) (leaf 0x17e2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae34c63857)) (.fork (leaf 0xda1ac2682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a232463889)) (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc8589310)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x4f01e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb8569236)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda19426845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2022043c871) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742d855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16a2744a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728e3)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de37c678c7)) (.fork (leaf 0xd219c23827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x122894)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c631c61883)) (.fork (leaf 0x1c619c32863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc157b2f4)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee1cc33863)) (.fork (leaf 0x1822844f899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e638c69873)) (.fork (leaf 0x19623445883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdd5b3364)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca19431825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea1541a815)) (.fork (leaf 0x17627c4d893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc217c2d81f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb6565234)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd5da4246)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ba36c6a8d3)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be344678c7)) (.fork (leaf 0xde1a433863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e88d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e42c839) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xce595242)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619c32863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11620c05803)) (.fork (leaf 0x1722644a889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbf57723a)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61b435863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19226444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdc5b1360)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722d454839)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14224446889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca19422825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xca58d240)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x6a054)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xba56d236)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee19c2b847)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de33c5786f)) (.fork (leaf 0x18622c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd95ab248)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6589b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb255d2b8)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2744681d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd1d9c336)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619431843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc357f23c)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023f44087d)) (.fork (leaf 0x14227448821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdf5b736c)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1942a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11f88e)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae2644b893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c437831) (leaf 0x11f637270))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb5563234)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd4da2246)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be36c678cb)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d636c6588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda19416825)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xcd593242)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045f8b1)) (.fork (leaf 0x1021842c821) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3d479873)) (.fork (leaf 0x19224444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdbdb035e)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b61742d81b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16224447889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b43282d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b232462889)) (.fork (leaf 0xea1b432825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e63ac71863)) (.fork (leaf 0xee1cc2b837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120890)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b817) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb956b236)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbe15c27847)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac678af)) (.fork (leaf 0x12622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1742d84d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb155b2b4)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1be33c6384f)) (.fork (leaf 0xce18c23827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd159b244)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619431843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d88b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11e88c)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e899) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdedb624c)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43584d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1151c7)) (.fork (leaf 0xda1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5789f)) (.fork (leaf 0xc217c2b81f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x7)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11b806)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e234467851)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20230440841)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2022043f879) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742d81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16a2644a893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de33c6584f)) (.fork (leaf 0xde1a433847) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2f45089d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcf597242)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c631461883)) (.fork (leaf 0xce19431843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x1b22844c889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc05792f0)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61b43582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x10613f) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x11e23445883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdcdb2362)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x128820))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16228448889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x13683c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c678cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf616c1d81b)) (.fork (leaf 0x1422744d88d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcb58f240)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10aa13) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2102202402803004)) (.fork (leaf 0x117197) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbc5712e0)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4778d1)) (.fork (leaf 0x18624c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12581a)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b634c4d85b)) (.fork (leaf 0x10c16f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb355f2bc)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc3583b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd2d9e33a)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe61ac33863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d42a835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc3d802fe)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1c22844e821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744888d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdfdb836e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642b849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c62cc51883) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f80e)) (leaf 0x15e29c4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2644b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb4d62234)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x104a07) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b616c2981b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625c49883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be35c678c7)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d636c658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x13a26c4681d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x106a0b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x121892)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x118a2f)) (.fork (leaf 0x1021842c851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644b889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbdd742e6)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15224444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdbdb024a)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43284d) (leaf 0x114621440))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ca2b452825) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x120810)) (leaf 0x3b85f0b015e2a85308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb8d6a236)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x10e1d1)) (.fork (leaf 0xe21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043c861) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1aa2744a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1be3746d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb0d5a2b2)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1bc33863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2744a88d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd0d9a244)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844f899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e638c59873)) (.fork (leaf 0x13623c45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12681c)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c63857)) (.fork (leaf 0xda1ac3282d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10d1c7)) (.fork (leaf 0xea1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2b84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x85)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61d439853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb6d66234)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c234467851)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2844f81f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1da3945686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0xc21742d84d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a2644a893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be3446788f)) (.fork (leaf 0xee1bc34867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d638c6586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xced96242)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19631461883)) (.fork (leaf 0xe619c32863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x1722844c889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439835) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x20238440861)) (.fork (leaf 0x1822844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1922a444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16224446889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1942682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xee19c2b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcad8e240)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x114197) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbbd702de)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xa213c2684b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x114a27)) (.fork (leaf 0x14624c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd9dac248)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45689d)) (.fork (leaf 0xc21742681d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b634c6585b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x138840))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb2d5e2ba)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd259d338)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619431823) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0xf21d432835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc357f2fc)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec3584b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a2344580d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0x12781e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c4f897)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e31c61847)) (.fork (leaf 0x1c61cc33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc658523e)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2d857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4c897) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb5d64234)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4d897) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3785f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd55a3246)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b616c2581b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16626c49883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de3ac678cb)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021e434839) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xcdd94242)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045e8b1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422644a889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4e899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15226444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdc5b124a)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822e45a899)) (.fork (leaf 0x1b617c2d853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da39471865)) (.fork (leaf 0xfe1dc33857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc9d8c240)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x6604c)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a433829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14622c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2744c895) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6985b)) (.fork (leaf 0xde19c2782f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb1d5c2b6)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de37c6788f)) (.fork (leaf 0xde19c23827) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c244)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x19222424809)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc2d7e23c)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e440879)) (.fork (leaf 0x1422744c821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2444688b) (leaf 0x144681286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdf5b724c)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45b839)) (.fork (leaf 0x105159) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1181c7)) (.fork (leaf 0xea1a432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xbe16c2b84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x87)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb7d68236)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x17e27c4d81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc678af)) (.fork (leaf 0x2022043e879) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1181f7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1de1bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac728e3)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1a433827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2844e81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x122814)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a631c61883)) (.fork (leaf 0xce19431823) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x18620c21803)) (.fork (leaf 0x1b22e44c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439855) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10b13f) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623445883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdd5b324a)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b616c2984b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a228448889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b42682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1131a7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b633c6588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcbd9031e)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1021842f851) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x610a212422843084)) (.fork (leaf 0x13225c4a889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbcd722e2)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4768d1)) (.fork (leaf 0x18628c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12589a)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1aa2744a815) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11a804)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x123816)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10f1c5)) (.fork (leaf 0xd619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62744d893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d432855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc4581300)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x291a0b7cec702de3b22199cac3054d0cc670483fd1c1502c61d18560815f02bc0588a50864737746f8416d9ca205b4729431f93aa26f218ecee906390be641b86770e820be4416417182e23bca18ec1711de10c061808a5886130aa455f82a4860f1d044dc43058ce618a2181c5710ac10c061e88ad307a50bfe4ea89b485fb3a542678e9685f73b742c38ede82e33bb40b88eee85ef0bdc52842f98fa21f3c09b42ed91e20bb217bc6d916161b6a17aca2714cd0bce3e687cb026d0bc633f86bc85df1cdc4de42ed91de04da175c67912da250a0e1c75703850b5e5108a2514cd0b562508ad309450b3647a87cd0cfe18a2163c4bf15b21302162c8eb12ce2522161c8f3026d0afe2b08a5a85770d2c1a28134856f12742528085099604e2141c35705050a860b387c10e0e1c1214bc1f3055d0a461578ac505510a3e1fd83f702710a364fd8a5a851711ac2b44283869e04d213eca5504c22abc12e4279875a0ea409a4273870a0e2c09c426f9e1e3c7a0ddc1bb1aa909560dd8d5284a306ec6a8424f8376353a125c1bb1a9905d60ba8c6a848705d4634423d82ea319a11dc17518c908de0ba8c62831b063462e4233831a316a118c18d18b108be0c68c56844f063462a4199833230fa112c1991879088e0cc8c3a8443066461c421f833230da10ac00b185d084e0d78bd8841b06bc5eb4205835e2f52101c1af17a507e607b8bb6835706ac5d341f183562e92001c003173106f60018b9683272e240de819316f507ae0de8b76839f293c44441cb949e196202cca4d00b107264a08b251289071e4ac8967128907164758967127d070e3c88b010f1d07061db8134821f043c52841bb9a9200046a5402b94a2042c0158110835b26444c981368077295c1b6803b06e9069e1d083f7063a0fba0d2cbaf1762026604c8a58816319540588a54833330cc0b38c34831b314462981658e36059452a417d98822a9c621417998da31bc0bbc18d0e72294a0bacc5f02d63182080cc1f183a2a7c5f940fb980e0404604400b801630646038c09020a002c0cd81af183203ec5e48bd917d6002c0d780f7183203ec60d8bff18022fcc5f38bd703822f1a082cbdd15362f7a07dcc09180e2efc5478bc08017070c07d81af17b6066c5e681ad177a06ac5d6810502ee05e40be819902ea002c78e8f1b1679002e0058b4a82eb05d45ac4199834a2d8a0bec19916e105e60be8b8082ef05dc5c84105834e2e7a07dc1af033603dc0d5800317de2fc45ee8bdf17b22f245e58bbf17822ee45d38b99020a064c0bc8b7916f62dd45b480fb16cd04165c48b83170a04140dd41c3835e066c07b8c03180a2fcc0df8beb17b22f2c0e0cbb7175e2a1c5d841bf97e62f7454b8bde837b06f45b2815716cd06f60bc8b6883771b3452841af979e05a45e8419b81ee06b45dd40f7835e06ec0cd819302f22e2c5c68b8516f22dec5ba8b6901ee2d9a0ddc003173506be0d58ba8835b06b400181a7173906b60d58baa80072e4c0018b9483572e840ae8ba2834f05dc0cd8b8e82ef05f40bb8b7e82fb06640be8b6e833306940cc8b60834b06940d38f1b1e322cea0d3c00b169106960ba8b56833705dc0c98b7c82ef05f40bb8b6c82fb06640be8b5e833306640cd8f191e2e2ce20cdc00b168d06660ba8b54832705dc0bc8b6a82ef05f40bb8b5c82fb05f40c98f171e2a2cda0c9c00b168905f60ba8b5282f305dc5ad817902fa3c4c7888b3282fb002c5a0417982ea2d3a0bbc17702f23c547898b3482f3002c5a1417796a205d65268b4c8017292459f400980122bec005417380122be4005417180122bdc005416f80122bd4005416d80122bac005400780122b340054005800a29dc003416b800a29d40034169800a29cc0034003800a29c40034001800229bc0014167800229b4001415d800229ac0014157800229a4001413b949e292c5314139949a292453041379496293c52f41359492293452e413392fa002a098c891000d04a64388002824f21bc00141218e52001a08fc723000d047638080028237198400341198c46000a08bc621000d045630f800681fb185c00340fb8bde000a07bc5ed000503d600385eb0009039600385e90009037600385e70009036600385e10009034e00185df0001033e00185dd0001033600185db0001032600185d90001031e00185d70001031600185d50001030e2d480088183118c00440bf867e001205ec33d000902ee19c800481730cdc00240b7866a001205ac333000902ce184800081370c04000409385fa0002048c179000902360bb8004811705d4002408582e60012040c171000901fe0b7800480fb05b4002407b82d6001203cc169000901de0b3800480eb04ec0004073826e0002038c0c9000901be062800480db030c002406b81820012034c0bf0009019e05e800480cb02ec002406381720012030c0b70009017e03f800080bb01d4000405580e20012025c06f000901060368004807701ac002403980d2001201ac067000900ce0328004805b018c002402b80c20012014c05f0009009e0168000804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x11646c441bb837608bc2388d38845f001c6a3422184aa08842388d368443001c6a2420384a2080c2388d348407001c6a141f1849e07c42388d3283e3001c6a041eb83d608f406a8c49046107ae0bc8c74837b06f411d822f0442311a0dec17918e506961018433034a07c40de81eb08bd0c2e4bc845b14a102d60008a5706ea00ec05a830a823f06641e081370c16047a1d8c3b114a9029e0ae80a70785104e15c814f048d10460008412827b059c237814502790f26529879908210f1e133814907920f1a181ca5b074615c41818ac50acd14560ab811e873713341cd450d80020c3c236830a8a0f059c0c8815f027900260048a46866b002419a42cd82ba0b321acc35106b20712282ca5b141e26344fb450387da2b641f7442b81c2057405483a503fa10aa280c06d00c20faa21ac3f1151a0faa0dac941161e25220b9c43502e614342d785c48367294c0d98aa3036913f6430800913ae25dc52340cb82d2032a27dc56514b513e62ae8a5a89eb1dd452943cd879a2962279c00110e913c60b985c489df000418541cb815e072a275c16702790f2e1e58a58879f0f3c52c43d187a229621eac3d514b10f4e1e98a5881070574041436d86da295a274c157005d0dae1b58a56868700141a1417b82d605ea0dcc1b914a5139e0d98a5289cb06d452941b7836e294a271c1670e09096e12d8a5484bb097452a425984b2295212fc25f14a913861ba8a5686e70dcc52b436f86de295a26ec9fb14b5136e4fa8a5a89af27f452d44d593f2296a269c9f714b504360868a508217042c52844d18abe296a267c6df14a113160ae862889531b8c52843638db22942111c6e114a1081636e8a50835700242e540d5844603546138101183a307c61486ef14a230246068bf703562f740768bde820b2f7434a8bde81ab12a41028c09180e04141028c07095203540d58bf917c2080c21981a503e206f422f81eb16e629ec5ba410597e62fdc08281aa81ab2f7406a8bde856307cc16d82b0836306c4529435d86ba0d8c09a44b799421e7465144b588ee04d2088c11114a1117e22f8b86840b081460842fb85f63b8a258c2fb1dc112a61028c12834b06945d9443388662f0a02aca57007a01541b7435586a20d544ea89b08933295405682e904ad125e07781fd091d12564df89c305e9124e1228aa90491124629a852514c9123e0ae83ad0855122e679880d19e91226679880f19e911ee30789cf0f0d02ee52b836d01760dba23cc7ab03de04ec239c005027111c6697818d1a59119e6808d0319e633d46738ac919bd0dc61b88a5688cb0c641e6446394aa097c12b84c100ca0ef2230ca59051e0f8e52c839f085e0f52173c161109e295216fca0b140a299a10aca5b05ea299c50289f8841b27541e089b083f30c642c2849c837f0c5426584a0835f2954056819b8b36095a0ccc73d0e8604da0c6c2df05ce295442f8a5082fb062c15341758ea21d4c09b40ff8a6e0f8a07dc1570be902ce3a68747026d01d603a80b3026903de1fc83f514c9002e0be846102ea06340c98c4f033208340fc800b01ee066c0d78c2f183a30c45ee81bf01f62f7c60f869b176103ee5db8bcb01f62f7c5ee8c1f183a2efc5e080ff0d8e294207dcbd9178e2f5c5f68bff01f630520fcc1f917ce08540808bfa841b0854080820d17fe305c0058c3088c305e463c417d991a322c2308c7b02fa31f2230c193189608cc121822582f231da0c9c22508c2081460b8193041a3002230cc2d040a30446038c091856307c5508c1c840b064c5fe8bfb037e06ae0018be28327000c0fc8be88007081423084630356000c22f819288c706945da446188662f1222fcb830c222e12003cd3b000e34f222ecd75000a35da22ccd83114e3612226c44d14a2391422d8e42889b390c4bc8e4488933ad41d58eb6888b3bfc0b98f0084273c1c0048f08841b07e45f682130866066c5e441f9841a11140d281f8888b10cc5e344439ad20cbc6b3443b812a296212bc25714a910e61618137113224fa21bc469056d0a06679828119e910ce5df80af178110b660e8c1f0df21bdc09d442b811e020a20bca5b13f627f447982f288270c9c1ae830a882317f43ba440f80020d34187830a881b26e459389b2823f19d42fc85f4822f1e2c08f81170275047e3c3811f0f1510261ce83930271101e42b87190f0d101652b852100750ede52a859b076e100e52a83b10803029409c43b794aa056c1db41c187660702130c26114a90ff64d98b1913750f962b18a5a816f0f9c05b83ec87c70cb425c43e194a6062c28881b287b726244c5813687b3294436e811b07af1ba409d40bf94ae0dd401d84a5093a02fc0428138816b02d409c43c99512091a1e3c267029209221e2c16104ad0f0e0fb80828783226c4508136877f142c23a849c877b132c26681388777035c06d81348237294436e811b0db10ee62b884730ad10ede133825e8763095c12e807b075f09a409c43ab8a3a295a1cdc14b05a90e06266814b09410dfe19284cb09862ab425e430387460c0a1bdc96112d6299a1b3c8f50d2e24fa161c8f5058500c60188a56868319fc47a894085f70bec52c433f9dca167477343378a560cda17cc85305f10cf62c283cc866b25bc19a433b994e32f219cccf304da33d219bc32d0705044e0898a5085eb288c17a433590c2)) (q (ReplayFast.packedGroup 6 0xc743374193889e0e7c1f3400b8ce6090c0f58c8f0d1e064c00541eb83d6002a347c1d918f519d672f84871cc119ce6208151188509be4ea8ebe834b19cc0d285ff04dd19ce5298a5704de010c0d246719c6a1104719466f9dfa084a0c9c19301a919b6345864d098919ae0c586698a5613fa333c96d0c91199625b8c7c8b330cb429584b88093012401884e883a307442cc4447888e10a2329c0af0ca60faa331c13701661986347860901f5197e19283f708691976196844f07e1196e345868f026d196604c83d28caf19342f146558dd61bb4533464b94a21b9c32384a88c0b294409d860507b119264ea860f0166045a267ca510dce191c26740478062011c27446438a5a13fa004ca270011190617083088c7f146c1d58a53033226d231dc3110c7518f64ea860f117918ee19484ee888329642208a568c7300dc274463794a2194c17b46358f2a04ea319c7970f1518be17e8e9e8c5b0d4c1a686128c530e741b546279d123a6a163c159099a0b1a312ccf3102233d2311c4b7195515fe28b81bd8afe13c2080cde91bfa384a001c003020206f2310cca10f5e328a0eccca103b2328a30fca51015a042a30ecca10f56328a30dc59d0b22135230cccc919a1185e679881319e900264e880088bd70b4c17285ea8c2b0d841ad81348c27081c10481348c0707ec0fe81348c03230459188c28bfb355c18d8d588bd713242f545fb8c1e29422fbc4e3026d17d652882e1021517ce7008e168be3220c46245ef9382271c53345ed9cf63a3474f45eb898e2992171c2e314c917a616d8a508bcf1cc439a81368bcb29444b98a510ca6183c1b145e38c6213122f0c2a515660aaa2edc8370bb5126652a859b02c612622efca5101d60b6c08545dd8b22167426d45db8e6620b22d5c5710b55176652984e7154a06e22ebc6470dce1b922eac03b051d174e3a48745026d17460c381348b9f02bc0568362822f22f44608131022d173639f873b026d172e237846d0269121e4ca848714b517263a589d51361101601d84051396294a2d0c8330e8220b22c3c5870ae213520efc5950b42136a0edc1db03be0a3a2e3ca0f09a5171652c8319093a129404284608b87294c0ea803d036516ee2bb85ab8b0e134a2d4c741138a26f225ac4750969169e0a7851b063207e42d2caed0935168e057864f07d5167e18684ee8b33052c0db420f94b6165427c8211041e04d22cbca57006e1602242c31109dd120e24284830269164e0e881d50271163604b83cc8b1703ac22984288b03295c18c851b06d915ee0a181b08aeb12042b2456f931a263c09b456d931a2214279456b94ae110452c431b8636295a2b3ce171c320cc46fe8ddf1bd115962cd81610971158e7398e8a849f399471c824e8a47383c71145219bca37fa28ecde51bf111e66df8dd488b336546d4424b84961162238ccf91a19117e67c8d12846f08dc671445d999a338a22dcccd19d1089e1138cbc8887320464c405380a6324a117cc81192507c600384711b81001e003845d1b55001e22181f1045e001c6af44438886365a0f8c45b03e2148c692445b889214846874449888a147467d4445846e117c6724237846e116c6674237844e112465f422782f208dc654417980a6089c64a4053843e05e4641402f801e00340ab8053057600ba219c7a303ce11e2182c8f10c6205743e1864f06090bee431865c846728ec469405b8b86016a001c003046506f60018c0d037a1114612421f8006087c2198c0e82df05bc17d452f82de14ba293c5270a5d15867498ea28abf3a44751455d9cda39fa2adce2f04a915667028e1c8a9f381c70d454b9c0a386a2a3cdb51b9515166db8dca8a8736dc6e64541847a36820ddcd19037514fe68d81ba8a7b33c4682453b99e2341a29cccc519b114ce6638cda8017002c65a4243801632ca119cc0d043d000e119800317c908ce5f08bf884273bdc10942259dee3bea06ac0d5193907ae06a8c9a801703540058c9e832707ac64240d58a660894121823301aa064c626453383d63222298c1eb190d084e77c821282e33bac0b842fb9db60bea297ced905f512c676b84b08a533b54258416f9d6605ba293ceb102dd0f0e75783c2889b3ab41e143759d520dd212ace4104a9094671f825082db38f40b6844d1c9505b60b68e5888e3369c22ec4431b2508f66b2823c8477358c11d42319ac208c222ccd5d045d110e003845908ba356c2218d6a88bb11746bc445988b2361a0ddcd2b0375088669482208407349c101424b9a4607c2003c5230496001c69084711a61001e0038d3e8a47342c290ccf70a3b338422fcccb08b732ec224cca5046f3244113c17918fd087e61181bc82f311140bc8237044e3114610821e82f305e46384445981610ce5f08bf4834b2dd40d2426f96e60692109c26f04261114782421384263c32137c26f08661114781443384263c2a0b7c16f1d8a112475e416f82de3b3a1e1c3c31d86112475d43c382de3b321bac3751d82112475c437582de3b2a12ac255089a393a12ac16d1cb90946128844d1c9909460b68e5a849f093c2268e48849f05b472b423d847a093c2218d72849f11746c0423d88b2363a11dc23b047a110c6b8423d88ba35fa11dc4591b1908c6118823b088635ba11dc45d1af908c622c8d8a845f08bc11884431ad908c622e8d7a845f) (ReplayFast.packedGroup 6 0x2841d8426584d6099453247838e9e1cdc36782b914a5097e52a826702b6097a3c0c7c10f8604da3bfc63709b51df6056845307cd17f668f82cb1a3903562fe80d50ef6325a06ac0d5195d1dee6508ca31576323a346cdd11b9e0e9c52c45f78ade17da158c2b901d6062c15845498b12152426e468983ea120436541d794b6280412141d38d121a3409b407183ae074c532406182720ebc04a806900e20184065477993762c5c4d8433394a2114c01540ff81fe14dc1968aed097500ee52b842f063200ea154c33305511dd61d18a588ee70ae430182a683cf294c0a481e7036d1dc634a82c3127d1dbe05987868edb19dc416476b8c6e0c2c57287208eb31d6407d4637874e29620ccc0c9033114561e0871288ff11fc240870483c329444b9863683bb07740f0828e8333066428a475b94b20f4c54483d48eb3010c52b46cf854e2a64156453d94b615cc268453b8a7a14ec6798cf519d6337c5648cdc8abb296c2698b1f09ad141e0a3850684ab045407e8222846309542ae4203840608c22fec0d5196108f63678e7c82db05b47078e28847708ec2fe823d1b451c6e11d8d9e8da308ec6ce416d82da1b42128ce2d04a11c1607787588cf703b433d8a508d2b03b434a8a5085970b2c4218a528d2703b43498a5087b70f6c3ad44f381a626441e0831b09e50d761ae8135096a1c6a0cac677032918fe284863e8c770d6c1d4863a8b1b29642c2858c83a3074452942438486296a36bc5090a360eac5298741081915fe18d8999029e162424e456d91de15b2242c46d065612121a7c34f08fe1b5a2a0c6090e0911d64648409119e1502208c47507420c44208443d887a15fa207c46d07660cac2074177840205dc41582a48c47188c221c5310885044652880a102211da61cf865c8e8b1d1452a4113914a228c09b410d94a2044c54c810c8ecf28a426a476588fe120409a47638d0a1d8642787c90bb51d7e71582508ebb183c3c3451f8a3e13c2159c2bd056629923adc13701661c643da870a8eb303c409a47578bfe0db2385c70b09c51d5631e88850c911d263cc878c8e8b0b6c13e437581de020a122c0e101ce04d2113c3db07f907661ba855c80cb05e4113833b03b2323a030c06100ca09123a1ce130e7b1b44713816c80e301b4038824480d301a403782448763007400a8a5505b60ec239dc7990c691ce6428882c8e6b307c60e81250d362942397c89d12da24fa291c89d0e410e5e6dd8db9072e295a27dcdb915be36ea127c523049d134652d84d115ce13ea396c4090e5725b4394c60f118117c64b385f08e4f29444b683628373294c0dc8a7d036d1a1e3438bdf00063024603869b01a22fcc10f472594a20b6c088471f8cfe18c43db871e8e4706140c481348cdf02cc4d8406b848201ac12345ed94aa33742458ce719f9151e0d28d150a8e0884191823b0a9636741ba8db10aba371c2af8ddb0a4e37b40b88e010cde385c18e8e2b0a52094422686cf0bd90b160e28b0d05891c864a48b0d127d13060d688a309e50ebe13383ae897315dc2b440b9897202e4260471f91da1944262448999e633d4244881514cd1c762c28317086d119e681846719ba339a1dcc3a30b2a0ee238dc327074212122c7ca5505b609ac2c780ad04b91c4e30687118e6a1c3e2fc80fa8c4b189430b813a8e0b1cd428a43c594aa166c1e246af99e61abc67a446594ae0dc4567836e83db15ac52b846514b107a60f481ed14c9015605d805502711c0e3678e7a8e030c4c09c46ff959e0f4237ec32f08691bee1f68ad507d51bd618b81388de7295c18c80be84bf295412f8a8b04b51bc60f481ed01ed1bbe020803509c91ba60a584cd094d1b8e04a83d080c7043c031810a8dc336946e28d9108b107be6508ca303ce07bc09c43d78dce0f5a36fca57063214241b6407f836201fc27346dd94a2081458282228db7295c18984e08db3059425e41558c1e081209fc13f02aa13aa36bc3a10656167a36ac89d0ab51b4e28481f88d430c5424d467594a6053c339c037031206c2116c22d04521272338ca590ce20f2a04bca59012e1a842c2867195c20f322adc96d0d2224fa2a0c16b02750dd6338855a849f19d4338824e84df09bc1ba416d8ce205b2298c6730a61092e2fe824a846317f4118423b8bfa08ea0d2c5fd0a81035633980d4800f19cc2fe81a5000d08de33981a5046d111633981a5088907c60d286730bfa07c46ea4053834a19cc0294449834a19cc2248d0c844f19cc0d2822682f319cc0d28178843f19cc0d2821e800719cc0d280028a73002c29c4533801614ca293c26f0a4d05be137816e8a5f09bc29743c384de0f0a226c26f0899157633a855c84a319c412842558ce238c412a46d18cea39a2367c6751cd51b3633e868103591b2e0b084ea8d8f13b41d589b48d871a2c47a893e832b20d43544039836200e40db41918322065409a46bb94b20c64217839f07991ae61568a9d055d1ade0ce819f02691ad63a7820c8d670ce468046b1937e270c53346af9036206409d46a990a61d2c416430194b20e7c14783008d4b33cc13f8cf48d470d341a981348d43296404b858507951a7e52d87c90d3b28a426d469b983e1bbc60e410194b2378419881008d3329542cd816304b11a5e0cb82d905591a3e0d2867302f212dc19d4243930e135a0f5c1710a52))) (q (q (ReplayFast.packedGroup 6 0x1cba05dc0bb07cd03261cd816a81772b841f4405585720a5a014c99107fa17244ea8779019e034c35a805514a200a406480ba87a701bc09c431b87a6136a102c28f040a04e2064c2db0756294c00080c901a60ae40f982af0d2a1dc412281c50616050c01c81b7015a29640b0859b04c6022c1d7828f040b0c941f440bb80520154528899107fa27543bc8a530b92033c06986b501760ae40ff86cf0aa2155c2aa88f30e420b141858a5903fe294c15c8a5707560004215820502d6053c01c420594a601fc09f80370269075e529803d0de206ca0bbc1010e7905ae147865f07da028c09c40bb932227543bc83fd14aa23cc4c8855d0b12295c52980bb0b4e296205dca55133a1572014c05514a226441fe83ab13aa1de452985c9019e034c35a89b111e6000452b80290b7e11ac2b4402982d60ae40338a550aba00a41d5855d145226640eb40298b12266401485010cea180a033c2db006707cc35c402994a2114c18d8a570756294c47989910002296421780290176019c2ae858913320f8c1ef84c108c200f4019836a80cf295c2178a5108a603ac52a82db015a1ef41b785df06da01ec01086128053264452b842f073e294422980eb14a623cc00080bb02ee019c1f883e70a0a0fd40548029040a04d2019c0330a7f012c08644c18296133424d42058d46165a0b5ca5711e6264400080c9019e1304442853f02d505de07587b914aa0b6c056820502ed14fe52b8a53057219d20b5ca5114a614fc0b58a588a7f0ae430186b905b629542ae858914b210ac09a8143007206dc035824701161c04230450194a60ae40a78413007206dc035808b077a1a8409c416b81762944229832f01d60e7c37e80670efa0f9c1fa8a550152157409a8a0f0051043e0a2849c80db0f3403683d480532944529800f028a11bc3dd816b05aa00e416085eb021e00b401484e4827b058409e42038bfa080a125c5fd049508862fe822087a317f429f41bb8bfa06ea003c5fd000d07c62fe81f086df2944229839f066b02b4281802b051d088e2c2814f09362bb424e41d78636135c2c4857f029e16920b5ca530f7604d40a286ee8177177458e87d480ab25b447980550ad61f8a02ac1d700aa27544c8877914a6295c02183fd0c1e25b406780d30d6a172447980010fc2221433c894b0d5602ec05782230dca02b419a40bb94b20cbc52b83ab14a62754280816b01760dbc39682b900fd0cd642b8a5483af25b4479872080ab27544c883fd0b921de406780d30d6a075c02a4205883610841f341d7815e183c4b68a5311e6264400089d50e4219e452c894b14ae15ac4ab87e1065e22141cf85010f8e00dc3b9859d0b22075c26b83fb0b1202541e841d78cf202bc1d58a530b3a17742c8859b066a080426b8a550b12191c42b87e50572169c24b86b9137e075c09a8655028608140db82e10f891dce390839f07ce107420d87728f8f0eac52989d502d6295c52980bb06de1cb415c807e8f8b10cc3c4450186a61094213877287a72c7426b416b873e0fec1f784190b0103e6500865480ab25b447980550ad61f8a02ac96d132217241fe88f300aa1f1c07c8a5912da0eac4798991002a006c33c87c514ae1f5c442839f08c20fec2c483d3065e1f5428040f98fc22214307896d13aa1de4529832f11021f744408a590c1e25b44ea877914a6033c06986b50002026407c867914ae00dc01e87db07ae05ac09c828f06260f8c2c4809914b2295c01f803d0cf22a24230816b07ae088c37286c501d6063416582910fb21ae23edc6e50d8a063442b82cb0fb61ae23eeca59073e19e452b803d0fba05ac1eb82230dca215c3ef8a548f8f25b4479872080ab25b447987210c1e25b44c883fd0756033c06986b513aa1de42e488f30cf2295c02a8a5714b2183c4b688f31322275400a801b0f8a0db41a3841f083222f4197888500ce11842ce85910f8d01563f38a570cf2183c4b680011102015452b8a5306a61094213877280ab02ec1b7872d02d60f5c372818d10ae295452982b900a91f9e31e88c709e60e341b547e38cf2252a3f0c3ab019e13cc3eb47df8b361df23eeca5902720a3c18983d28fb7184c52a47d98402134a3ebca570c1e275431e88c7068e0e3427047d58b3a164426b47d3878a081c52a47bb826a05143dd472d82720e2c39647c78b12135a3e2c60f11e6033c279832f110a0fec1cf87c514aa215c393845301460fba3e2c59b014a0faa3dec4250c5a0a9202aca5714a6139c03f86b90c5a01523ddc5cb077a0b523d8c0cd132619ba3d7c9d5016626f23d6c56b113a0baa3d4c4b50a1213fa38ac2d9054903a6074805109d1048638a84e302421e4a2f2c0eb0cf617923d3c96d022d19be4ea866e874f0e9c52c45478bfa335c29d8ceb037618642a3406787e2019c1f347a58b22167426e47a1885e0e7c214479f8586059c1ae479d873e0e9c0e445f594a2015c2fa479b829e0ae4301808f04811dbe06980cd0c1e1dba385c98b0e15128e0a684cd094518666808467091618622b4c5730b220ed40ff85688f33161412047918756265c243849c8e93181c3a4478f99421ec465145e58bca215c528478d913e183445e47858c0e1e643c54257800a04ea03dca5505b6097403d82568e13099c123464f810a12922fbc64f06c50ec606380cd0e621c2438c85f684d7) (ReplayFast.packedGroup 6 0x3b615a86b880b3184402c406588ea03b4032453988ea03b434744798d1a11e2191c68d064508de0768475046d111607684750889014e0768052889303b423a844882f303b40bc400381da000a19dc4750675077623a8538801711d40058cc519b505c60ee8170863b077418e45698d1a37622aec4751985155623a8cc0813f1a346ed4087813e021c1ba44e992e6182c45e4045808a13a22a8c037005d151e220836c81d300dc07443bb92e618f20a9c15309d507c6342882c800f11d434680ed000e11e423381f083d7077429781ea874f0ce466e430f94a605240dc808b048d03ce1478a5881bf183c08d811681b7276429689b081af25b444e8942807f03cc01f40d18c1e27543c5403f81ae036c2e5829b0546037c29e80d701b6172c0688a5105360a1c14f869314ae0c3c1dd803f028e1b2c52a87c9106e1aa206fc0df01a2294436a83a70b19117e22f82028a6705943c3403f94a600fc0a2451f861625a41f4414594a6051428d81b089f31354598877e82ab29444b6815489cf19341e644d782361e9a1b5ca570a360daa250c14f0f31119e27d8da483bb3b942ce8ee683b733b423340f783b6077407b427f8ba6214c416427b84fe09ec09c448383fe14f223accb7040232e221fca5519be33ac359422394b60ed42ca82228483031c30682408447296c11184f8883b129455484a0883700f41c5846487df16fc26b43df8e063a321e6c899113e04da1e2c04306d90dde0c785d084930f1c124433f88e2092a172c03108c9010e2ff804314a50b4e18c84e0852f1a0c44f871284930ebc09c809504910a461f78a9107e109861a48a5684b70b6c07585e0812f10fc04b42418782180210fc3af04c1041610f80ed97ba2f7c08280ed14a108fe3688db0845304d405583e684472bbc1f2421f843e000c34d8c0883d31c1422787a080970ae40ff817c806b00d40258370812f296418c809683af02bc05682cd14a902de09c8317056d026637a828f016e04e2014c02d130e00a43d889d50d2a026447a82c314b202cc30689b507561c4452b8a530632088a0d9c3fb0146140a061ca57063216041bb836a816f0ef41a140998052026405986950f6204dc306871114a6295c4ea89b5075600b44c38a590632088a04cca590d0e14c406a80290f6200b4243898713aa02dc39b89b50756075c65c8cc30a66295c18c83311b2203140d9869505fa3a0c737833f0d1a37d47538585044607e42518c7b028e188c0618cc107421214207832b068a387c14b877103923694528830b03da378403680990452086426280af07ce1d142cd85910ec233747688d090a8e077e6dc84091b75075e52b80c505e629540fc859b028e030c207832b052e1dc4528830b027f02b405d40b7805a294c4c38a570a360c6411140b5840633f468840419b7211d46dd402d80521ec44ea83fd0ef226c4337874f0e9a010405a8a5505e623d42ee869503ae02bc3268a5101d6039c3b8830b14ae296405d832b048a16ec47a85dd01760cac528815d14a60eac01686030286169c05b8a0f09a60e8c241813f02d5075e52c86950bc61774529814f0b7602da05ac0290cde19fc05a41b38d2a15ac20a81c88187091438280c2816b27544d8874d0052010452a82f30cde23d43a7877914a617241fe85dd14b216ec05a814f016d069e1d0813481870a5c52840b794a60ae41d58039036206dc05b82b9061625b452880c3015e131404c8241047e022c0b583a1034e180a061c30b057202ec192832b14ae00dc301806b0186091a05bc93f12960e7c2b58a57006e02dc04c824103660f3205bc39f098a19b40578a5108a602da0d9c30d0c05069e01b8a568187022c09c40b781760cac15c816b0116091c301803714ad02d647a8a590b76294c15c85dd0756195c2f18a51015e02d40a78a52816b00e40db80b5057207fc1d1809305221b3c49f82e505a616b4185850302d6079407b40b589a6283c2d38a5681370e8c0b5409383fe16fc3674041805219bc47a89d513621d3c3bc8a530b921ec40208a510cb60a5c05a81f307fa00a433788f5008229444b687b113aa26c42e48a5714b2196c4a5829701e2108c20e8a9d0ad6183c3a7877914a60eac04982b90b760ab408c809a816b23d4528896d0c1e0ae402a82a9031a108420d87270b9e04640ef83e7065e0cb431e409b831a1c9a049ca5102ba294c15c82ad0a3e063416e82f70b9e046432681df01760fb405b832b07f6075c1d781350272054c12d404193aa1de4014866f11ea26c43a6874f0b920ff41d580410d2a03ac0e4856b14b2024c3e182f30402161452982b914b203ac49f830b015a0b6c0a7841300720ebc0d383c50489024e52c8a5701d624fc18580ad02ba294c1d581df0176026c0568a5901d624fc18581df01760b6c52983ab0126077c075893f061602b416d8a530bc6283c26989ff04160e8c3fb825d07da01ec06183f5051e00f40f482b90d9d024e15c81f30b760ab40498a5303e60ae41e383a30b5a16d405b83ed03ae0182049c4db012602b416d832b048a1fdc1e24093898a026412086710286024c122409b8b56026c07385ca8083172416d89d513621d3c3bc805514a500b6529803d036600b4020810c8137295c52c8319093a052c0a282450742026c03680b483d3294c14285ad0b6a07a427342978cb6)) (q (ReplayFast.packedGroup 6 0xd542dd87470e9e1c74152871514a2063433c811a866729440568332897f053c25f44c38c56131225fc51b03f105ce15e817281f3281c07c438b899e0e2a1dfca5906320cf2188c58506220efa0f5ce9b1da207aa18bc4c3155e12fa13ac31704e913c62348139077a0c5c109447f910622fc46484e0817b296418986db017a1d6a0cbc1970b8211fc32144b18b5e13c21afc4690b820d7c258457d94b215f420586e28e3b0b6c38bc613054913a645084e88d831444232469f8d3e296a286c32b0a19087e10f8a548d3f1b04598869e871f19dc1c785f908710e3e1c783cd11e603ea169ca570a120b4a194c3290a191c0647683d88de70cc470b43c783e60ae41e346558616114c4a1438b991e294c63d84b70ca9083e52b838b041d19b62d38a56873320f42d243918f9a19b215bc139062a0ada1c7c3cd0ab50b9652b828305ca04d2134c2830de5099e1338269071e0e441cc8138887715ac52c828f0dfe0f5421d870085d3058c17482628e271b543a8875305851c4628582b68e1701b405f43bf829e0efa37fca590dfe0f3a30cccd1087e33b430c46f594a2215c33c86f18c1e1c9a322c3c101f5060666f8180898b191426246df94b60b0c26941ef811e020a048c1ef096e294a03ec09100fa096228cca57085e1b7a0dec519037919ae2d985b914c9193e11a821d0d9d12c6285866a86ef0ddc28884fe893f0534266849e833729540b1819a893b214c2ed43b38c9e12721adc851096105ce2c1817285c70ecc1ad42d185a20b8a377c8370ed91b861748a548d83296c3e487668d7b065c2e084fe809f04e4139804f0705189e74182fd0c4d11c66fa81010ace1cf412884708d6b113c21446b38d22035a357ccfd04411a8624389b085030cfc14083948a0f1b442834281850204b213bc27702f51a3e082868e872b0cfc24583948d2f296c2358591057d08de1ca823709160cfa312ca530a161892347c4430ce5189652982b90d1d13be31289b086b70d6c277468f829e06da009c6170d4a004a0f1c1e302f5198e3a585c9106a1b342914629909e1d2c3144653937626d43a681ac8c770ae430186ce8bf717ec39342138a16053c2c284a6815302a4281417182e2084a09dc1d3027518a641a81f0825b04b460f460785b200ca275c10104a1135e528885312da135a156c71b1b61061e0c384ea84cb0fd41324143830e050a025c18b00962a6415646018c0e233c3004085810a1392273ca5109ce1c9a2f6c5ed04051656001822e8a0f36c4219cdc70ab90786528860f10ae07821d3ce031c2d05be74d816e872b3324222833f074e06021c7c265072a0e3a009c43319410036009800d0f350ec606987cb07610f4623781fb0a0d08ee1e8823a837706ec11d41a587a20692112c1bb034905c60b88224813f027c6f7455d813e37b206ac0d50ab9088668b82208aab32b42aa41e9868e07a228ac1130cc502c60588a5a818f031c28a441b8836295a27cc4f914b509060628240856317041584199818a0662279c3fb0b360e7c22780a5065a0fca067c0cf09e515fe00e80190e3915463da857e890b11b431d444987421212097c189025d03a61a980e8814f023c053424b807a18a20c0c449049503a60c080e8871b0e341b94523909e12c63d9882c88bf33f422f438f871e0eba019c2b9006511ce33f8683026d0f664b38522855b0ae40ff82ac86c729441eb836307b10cee19d845a88e31c0c73b8e8d1d123a7c74d844d02dd0ed63a58594839f0cbc0e7436b92da18f218ec8570d1d0a9e1f380af0cf21c9a137c43507e2194c18582f68257307c0958c1c82df05bc13781710962089418e821284eb1294552849e825f039c2a8412d983a04b4097422388e2092a108c723054d083e01e836a80eb296c1da8223041e084403a427199e633d4357827504e211ca34ac89d0cdd15a602186bc88e3181423844fb8ad213ec370468f8e321dba241ca5b08d6120c52d468d8e2e1e22344c1e314c91a1e68a82208ceb17dc2e5402d913a261c016467399561552337c9b5165e26c2114c185027907060e0822889670e1436d44ab896612ac20e40b18aee02c2219c4331945195e6e18568871f0e3c1324655845e0cea1a1c3850685190619d8cd28c4b1e444da462390a61d72209c1f30825181619d845c8bff0e7c1f6c28f07d906e652982b902fe06e22fec27b000a18922fbca53057219d22f8c67314a5100601b81b087db0fc41f683210801080e68882028ba302b403d412f825e29921b9c37314ad16ee44e802c89df0c9c277437389c229f41b945a981d61902049c2b9012511e64c385a883a723242f840fb83a604dc30580fa8237294408d860f12e617da22cc45908f116d63da87b7026d0286050813887ff028c09183ff019512be25781ae8b5b055c08f44e38e32138a28ac0c50a29169652987950e1a13d22cac84f1059133e64784ce8b1b08043e482b9054d15fe3a387190e15133e02984ce8a8f183407d41eb878607aa294c1f30d2d133e19d866500c912a62678604823b1e8c3d5813a8233294408c811d0edd050e0a18688861f0b2c41b830e84f733cc13d8cf486c72c1c254411994a225cc30783630232046e1e0811a89d7050c275411b8c1e25cc08d8754808b151c36040318062011201acc1d0e6a00d409c44758c1a1d6215ac5290639) (ReplayFast.packedGroup 6 0xac60c580eb0b1a0ac452a42a7859e0b7453242a393aa22744da429f94b61644235830280870d24021429b93aa1a52149cceb1a010a4609585fc8517296c2bb81ff07461a5a143c8e9016509ae05786f483e3266c27141d593aa1d720e8c44b07ea0a42037c39f00dd06fe45286de836f18c40df41b584e60e0a0d8c3a314b106be1478313068505d62c884b882a70c9c2cf414594b20e7c21780748117020404581b682270eac28889b881f709ac52a405f906e1d040f8405d803e006c52981490b2606e201fc89d0b9100f62678a5a8003000401e846b08da11bc52d82450e0a1f3c3e88a510226051401e800108d6296c3df803f08da11bc1228a510d261c143e7882100be017407d41458b96055c4b6877081f7295c0ae811314b20efc2c2800d0882294c0da8943058606642fc86c90d7d00e60a7803881c3053438440db889e17fa062c59d0a9100f6000803d14a2039c07085ca807b000401e846b14b500f61528a5314ae146c52b8001054a294c14d828705d219d40a7805d0f322962000c28705360a7c151800114ae00f452880eb01b62964070829301f6296c52c88a70d26031452d87bf0d26168441a814505060b9c1c881ae828b296c34988a70052296c45381c4818b031414181c5005103ee3ba811e81b71a4c14d82a30002295c01e8a5101d6229c29e80e1038a036c141802881b70a1c349829b053e0a8c0008a57007a294407588a714b214f40e285e3028e2954014876115ba294c01c8462807b00040a28a57007a0a7c14d828714b2036c45383470a820a943e7896d0ee1036e52980c50576017417484a0807b295c0008427114e05144b68693128615ac2ad88f30c6e1b0c14f829b05260a1c01e855b11e625b436185cd071e1f3c152403d94a6146c38980fb02ea1f3c529851b03a2264c06d815303aa00f20a9ca5906320a3c23183d5106a0d6c2c487a502a505d6429860f13aa101c15384d681f70b0c07d814f036100f601e85d8828b0a6c151853c8283183c26b411f8ae20a2a000ca590b0a0002021c5090cd1000652c8a570632000452880eb0086296c44e82c501c2039c151829f05360a4c349828708920914062883713aa00a41c884790a121ea425784a4818b294c0a2813d007a295413e846280872964151829b07460a2a011c3ab0a1226e2000ca5905460a6c0008a5b0ae21342000ca5914ae0c6414f829b004610bc06286d700760db402182f9023e1f3c3e4817514aa161400087050282118208fc28705360a7c52b80230d26047a17cc28705360a7c0118a570d261f4408fc30f0d51031652c828705360a7c52b8987094e296401180f114ae10bc4c98991023e031417c44a794a6146c17484a6823f295c0ba811f0af1008e52b8a590daa1c4c3d6896d11ea23cc0118993071e15e40ba40238daa23cc47a863714ae1eb452c83190dae0db4011804302ea059c286813500ba0efa2bcca5300861602187ca590632161441b830f14a6146c0a7803908c1102e52c857908160f2a022c4190089129e2508585029e025401c827488c7146c18c84a10b0a053c04a83bd094d06c62fc80430361054e52a816308c505060a081528bc7051c36543938726295a2f0c0af015a16be52888530d2217ea2b2ca570a220d2420d420f94ae0c6410745398bce138a200ca530a2212d40a78400812f025c52c453387460a3c1f9428b8b220a2a025c5bd0095063e0c783570c71066e16c819a8a331f2439c4515913a1cdc4ea84ee899f261c26743f7864a0fdc1f541cb8dba072a26ec5910746197a269c3a309a5133e507826284eb0e6c13a437786a20dda262c3510d790c7e44e831e851b2804146427582720ef413a449d94ae0d4401d448f94ae0d4428c44198d8a010c52b43e794ae0d5c2cb43d38b1215c436f43c5865a15921daca55003a00541d7c1f3076d0e2e082838a80cb14e40328a5281e7006c00a863701e61bea1ccc4a315a2127a1c8c7c9076901fe529803700fd0dfe19c861714a90d4e52b834907890d36308860f0bd2042a194c4530f4105d60ba8644817b02f452b430f906a0c3a02dc1f700b50ba63df8194859b0e6452942a58cee127213ec7b30c51098e52d84dd165a134a0e6c345065106fe47a83908347295c21785968343025437f416180320054048407b8b360fa203aca5906260fdc3ad407391ea178a02cc05906a2295a037c28f0521016e055848e80b3295c1a68353084a01d452b862d068e27541a683530832109421388a7098a121c4c3859b054a294405682db0bbe1c94199861100b202b42cd81cd0599016602c805b03460ba44da837f075601cc427807b04fa01bc1de8139062a1072039c2e905b602b42cd8987090e1c742f081a102c201cc13181bf075d0dfe056859b13aa1e1c0b2826300de0ef436c8325075d0ba63a7874b0e390b361bf82e9058e0f4a153c4990a6606ba152ca57098a264c4c8862d068e106420f88a7054a1d2c42982a6854b295c1a38a59114e0dac19784c51326264432d860f0b36261c243862d13aa0d341a98419084a107c21382a50e9e1b1c153818d0bc2294c08f815d0d4601cc0fc42a786d60cbc32d896d0c1e166c4ea85cf07ce23ac48b894b0de21b9435586a70dce14541668499022d0a9638e82a50e2a063408d82a6898b18b41a3834d06a6109421388a70b92)))) (q (q (q (ReplayFast.packedGroup 6 0x5ba27dc7970f2513e64e283ab0e1511be0ec84f8874f0cc42a783a7046211ba27cc5f308dd13b66c8844288df157c3af846f07be05c474f844d056905b6709816c847b08f42b044e5847a3a3a271c7030ac1134e70085588017002c29d446f9da2149a1a2ced10a5d0ad676882b4826724fc099894084eb09d452c41d5873e0fca07ac68303a9037607a80dc81a7226427140738cfe01ca066c0cd01a614e2021c469008507de34084d282cb07dc0b2406585ce0192164c50f059107d623781f482a70d140a942e7820a0b9a1cec39d14ad133e234852d099d138e4b38885118d137e1ca804102f1135e028818e89a71cfc38744d192820d0447985d2899f142426244998dc21262260c24b051d0246310878f0121027e6fa809e88b7113c1a387a0813f159c04f8e00853f37d42ac854b1c020cc46ef82e2813f116c14f809e897b307c37c8c1c85ff1d2c17f424b8496295a25cc74b0a4512ce31b84d288db1304230426d9b3636b423640e9881e03a200bccf504da33ca00ac015002e077a251cd9105c5095e52d87bf0079024612b8090891b0cec1c2439599be0e5452a427580da09d2233c89d0589119652b834702791116310842c85c7366417143958c820e5207fc59b01fd08de11b86570e6a077a171c44505c511764e689c11369112e2e0844a88a70c2c229872087e70d44217858a878b369428343b98d82295a187c3bd0961038e647830f00a6038a111ca5519be0ce4111439599ce0e1619c80b48707128c05b4371851e0e7c1f942938526332430c42d185a20c220d3c28f0cb101e61d281a680ef01e403b84e48557171c52d421f855e2adc15540a194aa028410f418394a6060c28885c283bf077c52b4317899a0c5a167c105059e31f218bc15b097504fe196859b08ae04fa18ac1350b96051c0fc430f991e0e52171c43308ba0a7e2338dac8073294c15c803880572944056802a83df295c28482d308ca15ac2b440a594ae142405241d5914a1d620b2c0ab074a07ba052ca57070a0c541b8404d865a14ac1c18469062e02941de804d096617042cd859902ca03fc1e2829f13aa0754311818d061e13b424682e30e0a0ee438b430f94b20cb42958469062e02941de8383009a00ec259404d94a2115c02680ad061d12ce1c1832d08d202942cd843514ae09cc3d682d314b10ee60cf804887070d2452b435f809a0e0a105c20b07710a7e39b835f14a5038e320866505cd0296052801508d2166c196843514b213cc2598a5909e611a42cd832d086a005414780a50a3e0a7c071889d0e4112ce52884570a6602ec44e82c514b50976153825c896311a420e449994aa02b424c8abd0d31041608286730aaa1dec11744af8936137c159448b867602d410183390915129e5288c070d36014a250c17f0c0d0c5e29583168163296c2c880b0887f0fac21f409b8616259c04d448b99ba181223eca5519be0ce467386ae8283294434881408007000c33985550ef616521cac395192e15541678c7d0b290d0e5298c7b096e1a3a0eec1dd068506ee00583eb0a760a4c0dd447980160fac29d843f037504060808a5888bb37242ae409f9b92027a22dcdc7013d0be638d82f8888b1c6c6d944438da20be2110ccff0441080e67f820281ab035466a43eb81aa335a005c0d500150196032845a87ab019422e42e780ca334a082c1050885095608285308007000c22140dd81ba11120e5c67905cd06860d08a58827b0f5452b413787d6296a08ac723027903f62da813681b303f406c8115039609521b5c733108e20bc41642a18e620a82193c67906d50ac62e082b08643006c19341f583ea178a08fc4b314ad03ce1d1811e81c723ac07940a781c6029a18dc31b14b500c60738357033e00c215fc2bf14b5006619080188283050452844458e761c343bb43f193aa1caa1a1c53b068506ee34381ba86870d0c0dd43a18e960a6a1c7c2a50e6625b41f887d1071d06664508198872b000c29841998c16066207fc16301fd0a4e52a8cdd09160a4a0a9c3a102a506062228180814f0eb40534181872a06021baca59073e01d204ec089013a0eb4104837488e31cec27a446d89f6195a1dcc5bd077104de09b87070a7106ae29a81aa88c72944345864d0bf50f8652982b907c10cf652c808f06790b262c182c9086212c2225c0010d69112623e85bd02e90d961b28448886b056c26684bc827b184c09e813487e31f3c42986ee82eb07fc0ba43eb94520bcc26d43e58f0a2c4c3a44041983e307439a86f700810a8638c82a084db20441368a5482eb0e8c0ba43d58a36296418c810f085e068c13c870a81d303a409a43bf888210bc06b438b932206b44c985ac87031d34452866086d7215c307896d0bad0d6e44e836a85bb227416e42cf991e12dc16743438c321a1a108c2b904210afe1f28af3057d091e2348380829325b4361408b94a605240458246864f005400e806083430a3c0d0813886270e2c22e430f8a7e0e0a181c8f304fd0be62a1854508ce36c204dc591013508be082822e85cf183c42b896d113a175c08b42dd86d62754098872a859f325c339426f8ba229520d7c0af0c9a194452884570175007e2ce86370aa613e200cc01f003206ba128c3f107d6094421a826f14a1094618585cf14a904066fa8de11bd2380c379823102020944381856108e1) (ReplayFast.packedGroup 6 0x1a1c6688a53096e323c63d822f0916369415680070b820a5c70f85b70b62295c2848a59063207742768323007e39bc52a8cdd0f9a1f2c30283cd05860bf425884c7058a1c844b68a5118123644140826d1bd23a0c04f400794ae29642c285a714ae001c04d80c0800f295c0038a5314ae295404181d5046103be7378e8305fa0e9a066c2b902f900fe52c828b14b2161452b80ef14b2295c18c803f0b0a03344ea8737113a26d43508029058a0eac20a842708461c2a077c5a714a5033601f8a570136030644e850914b20c6433d858508d2127c1a786d3028e091452887ad07e21cbc17586710c6e10ec047839d05c9026e52c842f01e203bc18c85850a120d4425a81f9028e09e4385405f870a004a01fc03f00a7296c2358a5b03fe02c452c403f94ae0334029809b00be030452a82a514a21cdc52c8a570632161401f82970546227416d8487035a0a7414483ab00c20d9c190830b00560e0a066ca5914a616142d340c18e6e275442787610cfa1b341068307019a1c640e1409b81822fcc12a8cc901aa0b3c30c8d090d0e017c029800b1b22069439b84b713aa3a9c52c8a57063216147378cd1191e0bf42d38c7b045e122c14b851505462274741814d13621a844c981ad00c20b0c0a48e1f04621c8452883c30616026c16d802a818329546f08bf304aa332406a82cf0c32002c02f80531b220694684868709da0c8c39b84b713aa3a9c52c8a57063216147378da519a2323c17e85a718f608bc24584a31b3236b428a82a3113a072c741814d0d42302411b80611c3e08c414f810080c329642178421084a13e2029ca5714b216140ba8a570a12017c52c83190b0a33245f982cf19a2095406a86190016323c25b80c1054a2944604876314aa337c23e833919ce08ec14e82890b8216c42db832102a2163c030845f0c0a08bc0298c7b025604b40a78173049101866f084ed064601820bac5a714a505ce26c849a82a31a14284846911d60d640e380be8183295c52c85850182169c63d40c19bc22fcc12a8cc901aa0b3c68481dd0c321a1c276832300be12dc52b8cd1191e08bc24580c102a201866d282ad0b8216dc2848a590632161427b83b3094a36446cc8dad1b22387c52c85851cde378417e857f098e132400a86571bd23a0c04f401583e60e5c00a82b300c105466478bf3045e12dc6648cdd0c0a2954684825501aa0b3c30c86870b8237840ee84ed0646334424580c11b4a0ab470f89d50e6e0f940e58d9114a2302419f826d1bc237a452c8e6f05fa3a0c04f40c18b8208c202fca5714b2161410580c102e61d2c4ea8a5714b2017c25f889d0d41017e6f08bf304aa332406a82cf0c32002c0608d91034a334452c8a5702e61d8c23e84ed0646295419c8cdf096e1d2c4ea8c8f18f608bc19d860508be128c0b6876314aa0a9452888370e96275418c8585085e029c342803f052e227402f85150546264c0d6818d02a205340a383ab05860dbc35184e103a6130c0ba420b8b4e294a0bac75708e105ce52c8a570b0a169c6f08bf304aa332406a82cf1a12077430c868709da0c8c06089d514b2295c18c858519a2323c5298c7b096e1cdc117848b094605b42178169113a26d427786a1028e1a8c1cf84f882db3a9c7378e1f0462227474186a105fa05d416a416994b20eb419e40c194ae29642c285a714ae2964529820b02d220dc399816d14a629641a88329018105b63428763105a0e3c0c68a51046205942f087d305060ea20b4c20b000e295a060c2a514a1001e6f08c8f17e631ec1178cc9059e334452984b70676095406a861906721abc684848b09463694005823b09da0c8c2848a590632161423483990afe07e40a38007018208c2003cdf501060cc40b28cdf044617cc141826d0752301c6c88035000e05b2060ca590632142425884c7099211a40f98a530b0a0d442178173045a0d445298a5906321424217875708d21cdc4ea817303f205442bf8585073207cc4b3803b018202fc0308a5102d20b2c30783c909ea11fc31a422d8d760f8c1cf87a10b36111c041822d07ba0972105ca5314aa295c0418a57041608c2041c50914b211a41a781f9028e0fa41ab828300f2180c047842b04d6020a1f4c9d50e6e0ea4528860f10ae19e4193896d080e139c08b43a994b20d3c18c8509096215fc2348585073210ac35b8315113a13fc01884ab095a10dc0d0828f01461dac1f4423191d60f62105c50914b216141a8803b08d21712060c4e114b200ec2c28469096210dc3858095075a0ea41e586b70182082a0eac1e103aa2962105c5eb061105b66f08de90a423a0c17e8e6f14b237d414f8331041613ac28e823102d90cfe664833f0522060204fcd991bea0a7c04f8331089237f40ec875f08dd05b60b683df08990e9e1d38a5889d30b0c34e85ba802733746738a55016a004c24542cf84aa0b3a1e1cde114b213b41e140fd852e03f2271ca5b11e61412237c3df0e86113674f8e771d1207aa1e1c4a3068b0c8c16a41eb89c607aa16acdf50662113215aca5b14520bb418d4097812e295a0b8ce771d3e189c1a283c3056a05c2163ca5b14520b52027c2ed122213a200cc32d0a6e0b1c02784cb00310b5652d88eb0635020604082d4889b152c237423d860a0e2a11bccdd14aa08dc136416f87be3a7c226854f0e86076473b823d1d12)) (q (ReplayFast.packedGroup 6 0x27543bc889b114204dc52a81f314a211540758a57068e296418c842f00be294c39b802309c20e241c3804314b202542058068808709cc0a684af01c100be06a800a804b007427b8a5714b20c642c2801d156e1424003834914a21b4c1d9841d028e115c20880a1048a00c40178021051e0ef419b809506d20f2a00dc01b02710076003801d14b2037c52b8025008606740cf8a57063201e41ae87ad0679037e003801d14b2294452b8043033a067c050402594ae0c6401280c1885e05a2050c42b06b900962428a57091e010c284802481270dec45d88490c6501a652882db0222048c1598068803b0074060408b94a6053c15c851b012500960128314803b00740458007046229642428a570632161428a814703d100765298a59017a295a00dca5505b607cc00d801d01f62abc05040cb97e6129a060ca5b08d607fc29e40bd8b0a169a045c483113a001c2dd8029011629642c28a5708b6169c0a4838b14a5022e2dd8993113a27540038cc917e60b3c668825501aa18640058a51181229646f0813f14aa3374673808b047602f40608d0901be0a5c39b845d1b220b0c15184430e42271c191896112d61224065816c81bf29642c28a530b4e295a065c0b505c503062c287630cda294a05ec00714b22274014845b14ad005600a82a4811733245f982cf19a2339c12a80d50c321abc110808b0625027e34285da81271c8c2f886030a01022e25e829080f7294416d80eb066501ae207811480bf295c2c283190826099c1b9401f9cde0bf40b84009835a04da003c007003e00244ea874b0d29002652c800914b60e8c2bb859103fe0afa004c01f000e00244ea874b0d29002600f805f113a002202fc89d13aa1d2c0a040098012295416d81f314ae007c52c805f14ae007c3428a590096071202fc34f085617842cd87d304be04d40188403051e0c941fb807b0c6e114a01cc0950ce1002600f876314a61f244278a570d0a001c52c844900722274003801f14b2112402f894f001100e652885af02aa118c3078039015e1bb437580930116227c44c84e70ade09fc2e98719107211ec035408b92da1a144a1855b0d5a0c0a035c0f905ea105a02dc79d0caa140a004c7c9109e1a143a583911062016c4b5800880bf296452b8007003e012c22487c9109e1a142688943105a25ac4b0883100b727544c389bd092a0a34358404b873e17041f94039944e13f2019c18b05721614285808b00d5007e00f8a5914b607fc23580b0803f001c52c8a57017a007c01c802d009600cc52a403994b2001c52b80bd003e294402f80a714aa0d3c0a1805b0cf21cbc31b80390b0a003202dc1f30b821c1402d40338066027a02fc007017a007c528867912da029c0c58625113a017a049ca59073e125c01cc51103160ae452c85850632100401c82130dd2132c0d040678572019a03fc57b0269019e0f982db0286091410f401f800e295c05e801f00ce2964053802d069e144403f85f70c0501fe05e8007014e007c52b8067005a13dc2888a590b0a0c64374806b83160ae40a7803900d613c2033c04b14aa019c118401f94b202f452b8007012600b405382b903161b3c0fd82010a220d3c31d8245031e00c403f85f10612040c0838109051e085c10c85030196007c10240938096024c52a403394a219e411880330b820a6a04fca510cf2012c52a89d5130e08c4019829b02260d540c5809e80cf1704033409383e6096c118404b91d6030451481e111d622744ea89870462179402589b10e9e1d1c3a680930b1a13a2060ca2903c2261c118809b0097012c15884da817b001c52980a793aa261c44e89c505dd016e02d821080bf294430788570c96275431e8729026212a408e868c80671d3c3a38033031a046a009c01300be12343328064813f2754528860f057210bc0f0897314aa0aa4019867b031a046c08c81670e8e04843828363061a11fa033c9870572296421781f3014e019c3a78189030a1c8c20683550a3609e418680bd06da10140d48248813716fc4c38a2901361d1c3a682ed07de136c09b87cd113615b44cc82268137261c4ea866f081a228444d813705e60bb40f882628107037c5284053885a0f5201fc1470d45001e0298a590b0a295c2d3803f000e1f3c52b8a53002a294c14b82c30a121a1452c83190b0a11a436981470106296423485090b0a12742e2408383921104338808f012a09a201ac60d03ed005639987cf0fa21a1410680c70359001e52c858514ae169c00389d51d4e296452b83191bc22fcc12a8cc901aa0b3c68481dd0c321a1c2768323007e16146d28cd1191e294c63d84b70e6e08bc24584a3113a0a5c4da89b109de1a841d589f3132206b40a382f302ba088c1368de901de387c351803b0b89001e52c8a570b0a169c00385b70b62295c2848a59063200fc1008585010612c4263801502ca023c1d282850dfe09942494015800e170470f8de117e6095466480d5059e1864684868719a2294c25b8c8f18f608bc24584a314b20774276832314ae020c04d83311bea17cc3af8e6f09a6076455b85b70b7a142418c85851b4a11a417e83990afe12c426484c703ea005414189d50e6e00d46c88d991b5a195c6f48dfd0e8639dc272862f03d6158c127851d08b2088c0c081cb1811026e2e08230810737845f982551992035416786191a12) (ReplayFast.packedGroup 6 0x1424234852b0b8213fc0ce81e88023296c016805f0022013452a405f94a2017c33c80430022295452d898706b60b744ea889d0e5e035c4b6814907e223cc4a780b30f5e073c04189bf1116223c0c6823305f603644688393073a0eba009ccdf19ce29541ca80b50026058430e827080bf296c0168a5714b629640088a55014e294c1a781f302861c1402f40538b820d3c196852b0aea07a2008c04314b6004403b40139992294434d8c0717e6004c029407794a219e442b89d512da0c74231815501ae10e435583808023010c52d8077000e00b452b8a5914b614ac1a785c103d200442408377014e294a03bc55114b61ee45078a5110ae261c0218a5905561e9433c808b004a06fc27188f514a61d3430487590c96199c196809507f600b4037ca5314ae14ac130818b0a220ee4139807709760234042404394a2295c021808700de021c52c8a57014202f4529406f94aa01bc07f8a5b000602a452c406f80de294a054c1990e6e166c52b83190cf216ec44e835b05460efc24389910716012419783ab086a1e04039839f00b217542d140a194b6010c047ca5110ae16ec231838a810f010c0168a5a8087296452b808f14a602f40478a57010e29540b1859b14a614b40c182b903e614a402184f70171021e047808714ae01740c18090812b215c52d89870cf2283c01287b90f4a12cc30482508123294442b8a5b130e19e452b889d0e5e035c0aa84630c6e23cc4a786eb0d5610ec3d784950702162420b408f810e296c04780a714b5023e0018a5714b20c6452880630b0a08e43d686708117296c1d88987141e1ee401281bf0a81021e2678a5680f708ec1e1405788ae015c1a481b480e30d3c215807b0902022a01bca5714a614440c1852d00ba296416483510b8210bc1cf84c5028a065c214844702720684228857d00e20f840dc80370436021c3b2408b82be07ec0c3407b848a135c09a406f817a2962024c149071500be234816b036603143884017802e0cb42cd8209040e0a5414c85b3073e113c279802f0c2a1da40c981d100920fe4129824d00de0ef425d814b03c6124200bc017089e0e7c10382090c2a2b0c242802f0b3613cc19687050e46012405d865d07da06ac0e883bd04a609341fc814b02f60794344406d9bea0cc42f9406594b6019426d406994b60a8415a40659662135202fc5c101990146192865f0ed602ea00ac0150359011e5288455065a166c03d80ad086a0dc201fca591bc210cc01f401d873e113c54e85b3065a08a42cd8769090a07441fc81c106c2062402480db062e149400e8490807f3a0c17e82d480730d9408a402f890a0452012ca5b0f72283c2a886de80470e94054401d854e03b200cc39f034d005e21882c10379005631882f0801b000c52d81ff0006296c23580b114b1000e52c8a57001a007400180bd14a60c6400b8019002a296418c858507c60fe41fa8017081e01941e8870503221a8c09a8047077a11840ac814d0936144c28b80250b7219ac07b827680330c64284849d0071003652b8a59017a294c00181990632161411887ad0cf22274338872f0292025404782c30716059c2dd850908d20a0c05f400594b210bc18c858500ca1c2c01f81f88007000c52b80bd14b1000e0018a53003a294434287610931000e5288a57003a0b8400182b902fe001435c81fb03fa03a2002ca510006007452b8a59097e003424382310b75000e00e8a5714a60144528800314b20c642c2842b081e064402f85a880072964528842b003a295c0288ea717e60954664802f1b22342411280d518f6041430c8687088637841918c091cde387c1188e8305fa0f4400182fd1d0637d452c833104aa3324017822501aa31ec08286190d0e110c6f08323063216146048a511cde00141d1846b09ba0e640d081df0256008c6cc82e30be61d7c0b78dfd1bd2195c6d680191b49000e16a82e30006008c66e804101fe0f12028c89d00a1019652c83190181018e23486d280a72fcc029401988ae0aec00c405194b22944215858507a20b842348509069e0e642bf8315048a00c402882b703421dac031400d8b0a12fc006831108ee12d412284d680a7008c39a8cc917e631ec0828cd114a6122c02980e50121014e6648bf318f604146688a5300461114245404394aa0b641db4025804a0b4201cc509061d008e6648c7b020a3344529806502f2008a012c2bd0879008e05a86a51992122c05a837f0121005e52c8585012a0fec1cf83ce800b29641d1809507f60f3a001ccc91812000c6688ce714a22fcc00b80b50406001413d812b07a9005e0018cd117e6339c05a8203002e014a00ec01d14b615cc0118a5b03621a5a011c1ff14b5007652b801d017a296200ec01d000e008c0128a530b82295c52c83190b0a1cdc4ea889d008500964ea8a5704621eb433c889d0e5e29640a4863711e60c642c280bd00da073419e863f14a60c541c5834b0b7611a405f4023803a001c01280230072295c52c83190b0a017c05e8a5280bf1cdc4ea889d00871a84021403994a2295c2dd889d14b2121c18c85850856054c0458737052e145415181ad028e0eac1a082bb088200e405f402394ae008c52980bd14b1008e0128023090e08c452b801d14b20c642c280438e6e01841514023804a08c4475801d0b7e16cc2dc8a57000e296405e858514a6))) (q (q (ReplayFast.packedGroup 6 0x1e7403c8441004e00841b6401d94a6230426086fc800b342400d800f14b6001452d801b0059001600e8a53000a16ec44e829713260b0c22940058036296c00787b9000a00745298737015a275400f80050b36296400780ad01760cbc52d801300360074529873714ae0c644ea842f01d622741a68779136a22f41d58014803f16ec44e8297054626444c9802908ba0b0c0d689c708e60d34390813300e625ac3f687f309f6085200ac83d00b20a5c49987570029007652c80bd14ad004652b851b05b602b42cd8a5901760cbc19585bb113a0d6c2438991132600a4015810b08e603241d2879d022a11040138596800b296452b80bd1cde006c0088a590036294c39b8a5713aa0e7c44e86a1136a0eac00240119bc22fcc12a83430376004c1f582930d0e13b41918da514b6294c6c8823f18f60bf47538e8314ae387c00883c3007e30242f6804105cd006e0078a59003609f400e401b94ae007c1a78a55015a0b6c3e9859b113a01440128a570062006a012c42b0269008e52a815b00fa020412c401f94aa166c0f9826e803b295c52c800f003a11a42848319069e10ac031858509620c5435b814d047208d4115821d0c9e00c407380b707fe0abc2d885ea803b295c0078a59069e007c52a801d00ce294a00fc01d14ae003c52c8a5b0f72138c529818b0a220d3c4c3889d0aa2009423981570e9a11d4529842b057201fa00ec0a714b5004e52d801d002600b40064013803e295c52c801d0026003c09f8a5514b616ec44e8029004602f452940239326121c52b8a59113a275418c87b908ae0cb414b8737035a0b0c151845d0c6201cc4e381d7035e17d42ce861b0b0e2814049872100c2116a00fca5b005a007652b8a59069e003c00e801f003a00340538a5a803f294c09786030065007652d8a59001e04fc52a87b914ae0d24009801d001e296452d813f14aa1ee42718a0f08ae0cb444e89870aa2029c25986df0f4a11cc52981b30e9a11d4037401d8632142444e801d08d2295c284831914b6012c1a48457107a0a5c00f8991132606b4239863103ae10740f78045099a0df413981250219007e14b8737113a27542348a570a120c6452d813f14aa1ee42958457065a0a8417783d305861b7c4e089c707661c842ee8a050176024c0518056803b294c0978247003a26444c989ad08e6007c2b2854708ea0a3c1a980a5088204e4051805a803f11a42848319069e115c196812f048e1594147802306ba1e7c3dd810f0146162430d80ba803b11a42848319003a18dc03c85ab021d00762848319048e0d242958457065a06cc017827306bd004e52d8013003a00b4006401d802629640078a5b003e296c52c800f027e29540098a57085e0d1c0db801c803f04fc52a81b70cf2115c1968a57002227541df872f113a00b42dd801d14a6194c31b848715b60eac0d9820f0736026200eca570c1e275444e85bb0ca60e2c0d683ab13460c6452980f506d9004e0078a5b0026003c52c8a5b14ae012c33c84570692183c09f8a55077e1cbc31b88f311ea06cc0088a530a22159408f8139003a294c05987b9065a283c4c383db0f4a03d4037401d8632091a009c00d130e295c52c834f08561adc0258679027e295442b8457077e1cbc44e80a70c6e23cc47a87af14a606cc03a80b30756159415c80710272079c06840118cf21cbc47a88f3113a012407e400f802229440078a5b002e296c0078013001a0e8452b8a5b001e294433b87610022004c003805d001a060c01b8090802f29542f080170f7e065200bca55000e07cc0cd401394a21f240ca4011801e296c52882e9001a005c52d800f00221d2c52886770026146200bca55009a0e82009ca5110a619dc35986ad02a9004652d8a5914a2003c00882e907420032008ca57068e0e7c217844a801f3a0c00882fd14b20cc46fa8de117e6095402182cf07d6301c528869b01c6076c0058d090d0e08ec00784ed0646152c73780171c3e07642af8a5b1b2225b433c8da5191e032c4ea835b113a1cbc03b832f029223cc52a80130166166c2518d9900f6020c0368dad1d4e06343af846907be10d400f81770cae0ed40ef401794b22944007801714aa166c52b842f00220c6452d800313aa00740088a51001e005c52a8a5b0032000a00ec35b12da22742dd80a900b20cbc394848714a610d40d1837300d60274204401994b2295c217896d08d214244ea859b06b60b7444e832f0e5210d401c867914ae0d442848a59085e0c6439b883d0eae127424783010032106400e85a507ad00e6529849d060200761a8842f06320f9c1b980390112102200bca5b0022000c3dc8043001e005c52889d5063a215c52c8a570c1e11a41a8896d05ee193432383c1022e18f43248737135a049c52985ab0279005e528885706b6227419384630cce04a42dd400f80220bf47378bf304aa010c16783eb180e294434d80e303b6002c68486870476323c0658de114b23a0c043832d14b2295c207808514aa166c0c980ab001e2964196808514aa166c0c980af14ae004402f8a5b000629442dd819913220e2c3c08072801f294c08a8017001e00740f440879c3e021c03b8a5a810f2954009804d05f2128c7538344810b295c52c805f14b610bc528885714ae183c4ea85bb08c622740478991035a18fc52980b301ea030a02fc347081e) (ReplayFast.packedGroup 5 0x294c05e8a56800b000452d84670006296c3df809f10aa1a141b58001001229543a582e9000a000c52d87bf013e2154342836b000223ac3a58263140a22744b3831f001e252a002ca5b11d622744b380c7129606b44a78957098600144ea889d14ae10bc18c835905a600641bc8010800b117416f80048013296c41a84b90d021b34034400585ae1352001c00114b608c452b800b0006294c05e8a588007275439b800308d2227435040038012002c002801314b6000c000899313221cdc4ea8a5714b20c6421788eb113a0a5c23981ad0f02130c00c82a30756005405e8a58802b01643ab84e1059a005200cc737107a295c18c842f06a214244d282d30eae037400ac6010275004e52d800114b2002c0048005000608f4023401193221cdc14b81ad0f0201cc05785df06fa0b4c27083ab0545001652b8a59000a275444e804b0ef1003e4a785ee8013002c52a89d514b6000c3dc80011452295c52c8319085e23ac163889d0e3e161c2438991001218fc14b8a5308ca003c1258240801f296c3dc8a2914b223ac2c3813d083e09d2005ca5b0016261c0078a53138a1cdc206400f800a003c16d800b01d601543a7829a801f2954000800b000a296c51488eb00ca1f343e58201130e083404d87828017001452b804b14b1001652b8a59085e00141ba800d0002296c4c381e114aa002c053800c8017294c1e384a1000e0d1c2798053113a04e41fe83ab083500160028a5514b62944000830514b2295c0058a5914ae014c00c400b80222754307842f14b600f44c38a0f001e1f040058347041a294c475824301662454067838d01a500460088a5314ae146c52c831900b200ec2c2846c8023275411e889d0ef1003e4ea8a5b007a261c3e083c1009e0eec48a831a8017275452d803d138a1f041e082ee800b0784000c001001a296c01680130002001c007800d14b2296c52b8071014e294a000c013001e296452d8a570036275400282e90e9600040168a5a8003000418c889d0cc6172417f86a114aa264c36683ab0b3602b416d80230fa6007c18584530ed619541618441006a183400e878c800b004c00d89d5001e296452d8a57000a29542cd80ad05b600b418c800b061616ec44e84871322264c229876b08e623d416186550c7e0a5c306878d0882008c00e400b94ae296c52c800f0026006c002802d05fa39bc52a80ad05b61f4c2cd8d0913aa3a9c6d28de11d062fcc12a80bb00220cbc1958a5318f60d0c12284b70e6e0fac21f8479113a0d346c8800b0d0e1de44da88bd09da08fc1d583230042295c52c831914b610bc00a40219c3e012403d803f1812137a00fc3350c3e)) (q (ReplayFast.packedGroup 2 0x3400280010b7a000c0164005800207fc52c846b0161000e2de85bf0e020f64143829a8003296c000800311d60f62001ca590006001c3a5800505360032003c00b000a001c004849914b6000c004800b002e2942005c00914aa014c52b4009800a0034001800114b623ac34f400594b200040018257000a) (q (ReplayFast.packedGroup 1 0x1400085bd0aae153452c8a570b7e08c42dd8991132627c418c8473039207b40038005000216f42df823114ae296401680bc800f294c11c85148007) (ReplayFast.packedGroup 0 0x25c0008a59000607fc07940038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840081090000000800020000000000000a0008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840081090000000800020000000000000a0008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840081090000000800020000000000000a0008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 103, 157, 175, 204, 207, 212, 219, 230, 235, 250] 0x4000840081090000000800020000000000000a0008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)
