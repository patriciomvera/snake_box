import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f23c)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x79072)) (.fork (leaf 0x1822844e821) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12e82c)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023846f8a1)) (.fork (leaf 0x19226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb255d2b8)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe9dcc252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239454869)) (.fork (leaf 0x16a2744a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd1d9c336)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1318b2)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224446889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xca58d240)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca38c52865)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba56d236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x149862))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf15db256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x154878))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x10a60d264)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17a2ec4e89b)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12789e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce31c53867)) (.fork (leaf 0x11218f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc6d8623e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf225c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb6565234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xeddd4254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd5da4246)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622b41882d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x152874))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1141f5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xce595242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e1a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1025fd3f8)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d239c718c7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x126645274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbf57723a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf55e3258)) (leaf 0x10f1cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1722644b889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b1360)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762744d88b) (leaf 0x143856))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe05b924c)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de39c638a7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x640a813024043084)) (.fork (leaf 0x1101a1) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfb5ef3dc)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce394718c3)) (.fork (leaf 0x19623445883) (leaf 0x138840))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb4561234)) (leaf 0x360300588ae1582a048030))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2844f81f) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a824)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x123896)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x106605262)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 2 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2744a81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b452825) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x130830)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da39452865)) (.fork (leaf 0x15a2744680d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbd5732e4)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12c8a8)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133836)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2dc578a7)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10f19b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe35bf24e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc8589310)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d639c71863)) (.fork (leaf 0x15a2744688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12b826)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x124898)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc758e3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc838e)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122894)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1035ff3fc)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x11218d) (leaf 0x128649276))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xc157b2f4)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x6604c)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf7de825a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023f44087d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 15 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc33837) (leaf 0x110619268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdfdb824c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce38c63867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc3d802fe)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfadee25c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11e23445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb355f2bc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x112a23)) (.fork (leaf 0x1be2844f88f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeadce252)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x105e04262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128820)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xffdf83ee)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf25dd256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12581a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e264)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13583a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da394568a5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe2dbe24e)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12f82e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d639c718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11b806)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xee5d53a8)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de3ac6586b)) (.fork (leaf 0x10e195) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd65a5348)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac738e3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe75c738c)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d239c64869)) (.fork (leaf 0x16625c49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcf597242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1131a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x102dfe3fa)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x10e18d) (leaf 0x13b846))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc05792f0)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12d8aa)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10d613424)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba24c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de39c53867)) (.fork (leaf 0x10d18f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11f88e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfbdf03de)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19623c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xecdd2254)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd4da2246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x106e0640a)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3ac668cb)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x17a2744681d) (leaf 0x1458da))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe65c5388)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0x13625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcd593242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xba1540e815)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x101dfc260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x125643484))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11d80a)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x4e01c)) (.fork (leaf 0x14227c4e821) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf45e1258)) (leaf 0x394368670cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2b45288d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10c611266)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee39c5b8a7)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744d88d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe3dc024e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x120890)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xfedf63ea)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2344580d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb956b236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd85a9248)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x109e0c264)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x10d1df)) (.fork (leaf 0x19224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb155b2b4)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1298a2)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd159b244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150870))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x103e003fe)) (leaf 0x3a43c86d0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c53867)) (.fork (leaf 0x13e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11e88c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x6a054)) (.fork (leaf 0x1c22844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf8dea25a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12689c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10e615428)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩,(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x114a27)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdf5b736c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12e8ac)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x202384688a1)) (.fork (leaf 0x1922a444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb2d5e2ba)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e2844f88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea5cd252)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd259d338)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x105603262)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x107147) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe45c1380)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0x16228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xcad8e240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xffdf825e)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239462865)) (.fork (leaf 0x19a2744888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e470881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf1ddc256)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d418)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2d4568a5)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe25bd24e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11318f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xee5d5254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd5da4346)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc1882f)) (.fork (leaf 0x1101a7) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac728e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe75c7250)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a473869)) (.fork (leaf 0x13625c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xced96242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c718a7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbfd782ee)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf5de4258)) (leaf 0x1181cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10d613266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe05b9370)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de39c63867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfbdf025c)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce394718a3)) (.fork (leaf 0x13623c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1be2844f81f) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a8a4)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd45a1246)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x106e06262)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0x13683c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ba2744a81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe65c5250)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x12e25449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xde13c1780f)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1308b0)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744680d) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf3de0258)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10d197) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b44682d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1338b6)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c578a7)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x144858))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe35bf37c)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x120810)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfedf625e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb8d6a236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x12b8a6)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd7da8248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xba15426845)) (.fork (leaf 0x1d22a453889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x10960b414)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x15224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xda19422825) (leaf 0x129822)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x103e00260)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c638a7)) (.fork (leaf 0x11718d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e80c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x6704e)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf85e925a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12681c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x10e615266)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdfdb836e)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc4581300)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2402803004003004)) (.fork (leaf 0x10e1a1) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfb5ef25c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d639c728e3)) (.fork (leaf 0x13623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11a804)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4781f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xeb5cf252)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123816)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105e04406)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba354668c5)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1288a0)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcbd9031e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1005f93f0)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da39462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbcd722e2)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12c828)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12589a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e41a)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3945a8a5)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e634c59873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe37a)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc7d8830e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12f8ae)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb7d68236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x124818)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe7dc8250)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c54869)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x122814)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xba16c0e81b)) (.fork (leaf 0x1171a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1035ff260)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc0d7a2f2)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf75e725a)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b324a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15787e))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10de14266)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 15 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43b869) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe0dba372)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ee39c53867)) (.fork (leaf 0x11018f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11620c05803)) (.fork (leaf 0x1c629451883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d6394718c3)) (.fork (leaf 0x19626c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xed5d3254)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2744a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd55a3246)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x108a0f) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10e1f5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x13a2540e815)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1025fd260)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11d88a)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf4de2258)) (leaf 0x10d1cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b124a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x15a2944682d) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43685d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe3dc037e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc9d8c240)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4781f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf0dda256)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xea1942a845)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x109e0c416)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1141df)) (.fork (leaf 0x15226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb1d5c2b6)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe95cb252)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x131832)) (leaf 0x1111d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15e2444788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x73066)) (.fork (leaf 0x14227448821) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf95eb25a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdedb624c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x134838)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22dc0e643a9839a1cb43eb43a5936203721d1c2d513d60b421ceccef1a090e266aa81f51aad0d666ee8358870f1ab44ba435f862e0f9a1aec97b07820a0a1adc7b70f760b42196c32d1bcd0d661968de486af0fdc1f74355913225fa1a9c6b30d5904664b785f7023217d21a8c6550b290cae49f832a869f188c313898c869b36341bb8d8e868337441fd8dd2865b37840ff8de2865717243514183830625c2191c74712fd0c4e2fa896e861705cc0e641db97fe076c600415982b225f2143c97b050e27841414287850e25ea17bc30112f5023604684e712e90bd61f489808107020c268897c85df25bc23286250bf90bb6099836085d725c42e2861485cf07542cd859485cb1fb451587ea85c30c8416fc40507c90b36204894312e90b163fa82c485930aa415581a882b305643e982c58ff20732040c0810d090b064b8861d1436185a15fc405080e1aa215ec4d112da033415dc0e701d2072a15bc92912360fb2159c7ad0f62071a0acc97d0f9e05643e942b18b8617144ba840512fd0a9615382a503510a7e6ff8e0e84430884631429584423182149c22118bd0a461108c5c851f088462d40d381a62dca146c0d316e10a2e0698b6e84fb034c5b6427581a62daa09bc13716c909b609b8b6284d704dc5b04263826e2d7a130c13716b904e609c8b4684bf04e45a2425d82722d0a12dc1391681096609c8b3e84af08ac570425584562b7a129c22b15b909461158ada849f084c55f422384462aba126c223155908961128aa0845b089454f420f952208b41078a82847f08b453f423d92d6122a11dc96b091108e64b58486846f25ac242423592ce11ca119c96708e108c62df861a845f18842d085fa844f31d43a38c768443315c0008c58842f2d242d48b4a84231ac435986b50d6e0734106c7a10f4a2632105c81505e60b5a0bcc17912e1082647d897100b625ea09ccb3b03aa2cf209bcb5916b604d609a85cb0b9a25d409c897e826b25c409a813712ea173c4bf4205969227145a540d396ce07745b440d181a22c42005c00b16422c44102800b045208ac59080d315a22b84579800b16462c2457e420595ca26f457340d396222b1c4d98ac8801708bc069822b15c608a456a8227158a088c55a820b041208341088217040a002c7068e0b1489002e0058a52840b08145304217842e29aa108c21114f108361068a888413082454c420b84422a9a069c22b0452084c111822515ee2be45728ae715c22b445698ac715822abc55080d3041e082c5408a8314fa29c404a8a6e81a72a440698a8a845f2c3457e422d845a29b40e78a6e845b082c538422b95ae075c56c42298426089c5614213845208ac109820f04162a4c54a8a8d15022a0c53e8a71012629ba115c225154508a61118ab0844f089c11282211549089e1118ab2844b2a6c0018a9c84472aa40e98aaa844308241098a96841308341048a86841b08441068a768423085c1088a68842f085c1108e0b1c12290a110c00b14a1085e1028a5e842708241078a84841308341048a74841b08441068a66842308441098e091c0e2902109c00b149d08461028a5c841f08241058a72841308341048a64841b08341078e071c0a28fa107c00b149908361028a5a84170824531820b041a380c7008a3a841b002c524420b840a295a104c209041638147018a3c8417002c525420994b208164b48a54801725945234009801227ec0054201801227e400541ff801227dc00541fd801227d400541f5801227bc0054007801227640054005800a267400341dd800a266c00341d7800a26640034003800a265c00340018002265400141d58002264c00141d38002264400141cf8002263c00141cd92d6259c4c441cb92d225944c341c792ce25ac4c241a992ca25a44c141a78016258c004419592c2002a0c8c94b00150606485800a82fb24240054177920a002a0b9c75b000d05b63ac800682c31d5c00341598ea6001a0a2c751000d050e3a7800682831d2c003413f8e92001a09ec713001504ee2f3800682431794003411f8bc6001a08ec5e1000d04662ee8006821f176c003410d8bb2001a085c5d7000d042627e8006820f13ec003410589f2001a081c4f7000d0406279800681ff13c400340fd89da001a07dc4b3000503de256800281eb129c00340d7894a001a06ac4a3000d030e25080068183127c00340bb893a001a05ac49b000d027624c8006813712540034099889a000a04bc44b000502562238002812711140014091800e110c002408f800e11040024085800e10fc0024079800e10f40024077800e10ec0024075800e10e40024073800610dc0004071800610d4000406f800610cc000406b800610c40004069800610bc0004067800610b40004065884e0022031c42500110186211800880bf1044004405387a60022026c22f0009012e1168004809308ac002404784520012021c2270009010609f8004807b043c000403b8216000201bc109000100d6081800080670404000403181320012016c097000900ae0498004805301d4000402780e20002012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xebc6e0445388a60c146a944538712357a14ac295060a354214ac3891ab90a4e14983051a990a4e1c48d5885230a44149822719010a4e2338c8e8523118c64e428b85160a441138c7e8523119c646428b88c6326a13ec27d0516089c63e428b88ce322a13ec463193109ae135827d044e31ea13ec467191109ae2318c96844308841358451188d09ae2348c5484c70a5413184511889098e2348c5284b70a4c12d84511885096e2348c5084a30a441288451188109462348c4e849b093414580a716a209aa126cb7516f508fe11f827d04c6096c5a7423f96ea2de2116c25108a61174126822d047e11aa23dc04512d90c26184897a88971ac44bc86b50d6e1acc0e68449089510b63fb87f3085a0b1217bc7630ece0bdc168411183aa05440968110889b0ba423d431592e2188422640a183aa0c5408b811080f7074c050808b00f50ec60ea83b08853015c4bd441991c623d446e422f845e25ba170c2e1130100261df800905fe106421444f392e61a34504868a87db132c0eb86c5102213fa1f4c98107da27b41f443a5874a038204fc1d7013d13c630b897089df18744b844ed87da26021f2c3e513010fbe1f7898086c30d844bf44eb8d5625d2274c6a712e9139e344897289af1a1c4b944d58d1a25ca269c6a912e913463528974899f18644b844cd8c3625c2264c5fd12dd0ae615c897c898f000439044c3912a25fa260c89d12fd12f644b897e83ff07fc4a644bb800a1d7225cc89312fd108644d897e8403080421040cb819625b225bc1d709fd12d63ea897c89671f444be42078002081a258c7d312f912a600184a883eb07d442244af8f3225e2256c79712f112ae0ea8110861b07d418644a783a601ea066c0cd12d9031e063896c819303244b6402f839e00ba0bfc17f12e10d8e1b1897e86d70dac4bf436986d225fa1b3c36712fd05ee0bd897082d305a44b7416382c625ba036c00300d905960b2896e82cf059c4b744a583aa16520e8c1d112e9080e003820285030a044bd44a38bf225ba250c5fb12dd127e3c78978893b17d44b7449b8f2225e2236c79512f10a26144897a84ff09fc4bd43e78d0a25ca1bec3e713010de60e984b884bb1b5c4bb4253801210a2112c37906fa262a022c04512f211b44b740a784ba029c5978b27164a03bc4b640a784a625b457e8b01044a2b940538ae68823346c2088d1c8487090c12581a8893302c405781a8892f0bcc40d82d4892b25c40a8812d02f112465d4862917550c6e18d81a8846325c4310823088d711ac54743418682375a245c3411ba9094e1298b1a88bb117455d445388a62b2a244c97d0e6620ac3e7448592e6132c24244878f2625e2242c9730d6a1a2223ccdb31b6a11e41e4897e876b0f141da898a88f725f417989790e661f5a23ccdb311fa36d223acbff0d723002239cd1b0ff63472238c637033e0734237c0050395114661e813718750f0e6068c0f17fe30045f989d717d50d96351897485bf0b444db82da818b25b406389b501890b0e1e1897a84ab04cc1b4424f826e1be44b883c700b605e2115c131025e25d437c897084531fdc3f9898c84271ebc3d9820585be26020a5c3c102960e7a0fdc76508be1e4209cc95d08e904de4bb81fb0e0625c206bc9710b92109a05dc9790176035c3c740d385861fec4be40d186ca25fa067c1cf08a102ce665829d1999002e102846f01a604dc1118b5702720954127800b042608a41158b37164a2ce45728afd019e2b945928ab7016625b2067cabf15a603445728b25019e2b1a068cae1159e2b7c57a8b0901a22c72127c24f15de2bf4582425595fa09545848b1f00162ce2237cb7516fd08165c98b9108de2e041028b8288df088c5a9826d051a097e5ba8b7c8447097c2378253163e088c12a8b0a88df2cd41298b1916222ccc59389c11649094e1118b0515f908961078aea8447083c1278af0841f094c237847104460894235820e88e3117455e446f88a62b32235ca8b00ba2a32234cc49000e312a233cc83000a3212231c97b1922092464943059a920c146a543f99b5210ac6d543418682374c1fc8dd086830d044c044619bde08046f842579bee00246fc4255849e2bd412b845304522b42127c25508c21174127446188a62b3a22ecab712e62ae4041896c844f25ec63b8c75044e087c4bf445b8b4e1a1222cc9750b921be43554453958e0234564444f83ae072a226c5bf0c31112e3968798827f25e43c9879908ca04fc0e64449904e20844c644478d1625ca1c2cd8d070a363a222c8e711b9110e4bf831106ee0d92220c2eb038d10fe3e6897c834306844c5410b92e2109c085861687d70fac4c0443d909e21440e3443b8bee25ba21cc05704fd10de1b9837503950a164bd828513520a2221ac79f0f520732219c7cf12f90c2e3f7830b0fc910c66c688a71b1d10be4078813039910b6318898c885723c44bc44278c2a25c202ec05d12f5078e5ff81e318011096321863f1319108e320864713190d066e88dd3068224744be441f8c36280c30c44119012200c0e6440f915222bc4c6440990ae21540e34283850625ea203cbaf17890f5e39681cc87ab1fbc50587e887a71b5c4bb43d18fae25f21abc31106ad0f3e3f78a0d0fd90eee2e186a287170e2c4c543b18b3a16521d7cdbd03fa36fa185c10106150eae6c68d8f116a) (ReplayFast.packedGroup 6 0x10242e382e68b97172c4ba46c580ae1ab235fc93b12860fba35dc96f038e166c2f546ad807200ba2dbc5b712f11aae2cd849c8d5325e43ce88e1095d16064b986b30b011a9e4b986b30b4a111a352c96f11e6169c18946a3890e051424d46a18436081a34fc14309711a762b8856f1319181630284ae8d371394357422f852e072a043c96f0c4216841178a01099101f6043807c8d3318840e646939b0e15042ef8d951b2e0d346be8d828d232ea40cc8baa8d1b2ffc35d8c008d1712445cb825089cf25cc37486b109e5137e67e8d0f1a41135e4b984d71426139a14fc4df06c9083e57e820e845b0a7c022822c8d1332a465f463d975218f45d546879752063c5d54685885a07d44c64681858a0f5417287430d011a0e16283d48d03136c0e6466b92e216fc2108121099919a64bf80d113c20da22dac4650b6a1752333cd711b05185630a89708cbf17a4251465d84be095a308c97101ae17243084653975218dc5d5464b97aa2f72324c97112ea16f4266811f070d191e4b889750b7a13ac08f84cc885f2ffc35f8c008213346c2178d1c8207042408184b0821b134c08683648c870f4408284328c83091c12081a88c7f2ea43178baa8c7725fc6bf834d0a7236146ca85de8c3b319410a8c668c3734f417c8d3e8c3331942b58c668bbb0dc42ee46178e6621ba30ac5c911f6035c308c09d099917e635885f88c0f1cb4257816107a1181650084ac82d325d435981688c03020c06345fd894a071a2fdc11d088d17e635b898c8bef34042facd131a4917ce07a80b509dd01f603e84a68be3349469a45ef80b215e210ec21d040d014e029898a8bdb0ba416945eb893a030425045e9942610ea2f3c8fb01ad17966ba85e39b0a36522f0c30105bd034e06981ca8bbf140c22e832d0a0a097c1ac82568bbb0dbc4c545db8d6a07321dbc3b712fd176616b89e705a5175e5ee8bf28bab25e423288ef0ba7121c513846c8ba313141bc45cf89961f622e6c45f038d0ede1b783b706d1172e35a84dd09a516de397879d08d916d607a843a8b67115c06745b192ea16f435984ea8b5f04ec08784ea8b5b25e447387330187126c06184ae875325f40ac82c509960ea22d5c2c5039a1cb425a459d874e052a1d9c3b3073d16564be81cd058a132c25a459387fe262a2c8c9750b92139449f836487f724a41fd897c8b1f0f9c081844689b313644ba448992fa249c244458d8dbe0f4a2c5c0a9015606a22c4c331067a0fba2c3c0cf038d05a62e084ea82c725bc0b189c302d116160a681a88b07117c067432990be2604194885912fd0d4e4ba85c106a516062d284d68aff212442581c689b3136435a857d870e2874269431b914622940e6431986320c6a2bdc1eb03e6262a2bcc03901560524017435786ae26022bbc1a5034606a22bac12d09550c9e19383250351061e0c3818b03950fc61fb83f08adb143c1bc42f985f220ac4be456b8e6a25e22b4c79f12f1159e4b680cd135a03222b2cd6f1b010a4e6b28d410525157668f8d2e8a9733e4688454999f2342a2a1ccd119cd14066528cba88c73294660445188a2118a27fcc05183513f66028c2089f7124c5f7448f97b22fba234cbd917e9119e2478bc484b309645d0428f970e2e82135c259173509465c38b9a844f089c2348cd2844f089c2338cbc844f089c128826b051e31b2113c227194d094627c82510a0230ca27cc4f709fe307227bc4f509fa301a27ac49309f62fc2249c49309f22f6a249c48f09ee2f1a247c27509ea2ec213ac25904ea2e7212cc26104b22e22238c30910751186317819b08e10d4642581d50b8a167c1a843f99206124a1d7c95f091d08fe4ae892e841f083c58a823f08c22cb2130c20f04c20fe458b4341875e0d02283c3af0a0d140e28185068a83362c6cd453f9b12366a29dcd8b1b3114e66c48d988a6f35ac6bd45359ad635e2299cd39071114c668c8d2a8a5f345c695452d9a3234a2295cd171a5114a66778d068a4f33c46824525998e3372291ccc919b914866648cde8a3f0a446584221984e088228ecc290441146e5fe8c108a232fec608450d97fa304a285cbcf17c90a365e88be68017002c5de426d80162eea107c26d041e2bb2136cae91605095e6f4825684bf37a46f640a7814e2e92126c0a71745002e053800b174d088e1268b8a814f142c12f828d04da029c1118b548a1709345c74509849a2e3212bcdeb04ad0cb66ef832c8683373c1a045079b9a0d02245cdcb091514166e4848a875f369c1d745039b4a0eba235cda308d511766d0846a88a7367c22e43899a8e114a14acd4505290c166a18389060a353a1c4c3891ab511a665c8467844e328a148cc7305210a2e638828a84fb31bc13e446398d609aa113c28f08c6119c634822718f1119e2338c8688c7118c64a422198720882131cc3704c5096e61a825a88a330c4128428f8a020a3c2348c2f08a230fa234c4691899140660c84ff980613f65f684fb97ae13e65e184f7975a13d65cc827584b22e12130cb2b047d096623084f504ea09845a68b2904b113d65ba8b7688c32c4c1fccae915fd08b653e822c853f29ec1164257853e095c2308df484af095c6fe429f853e0fe42308df287f3095c6fd43af875e36ec1fc8db0875f0ebc6e2446b88d636e41fc8dae88d70ebc6e1445d88ba36dc1fc8dac88bb))) (q (ReplayFast.packedGroup 6 0x1efe50084a08237046c4b947bd80f2023c2d547b98db61b9c4c6471f87021c7a3dbc3bd06d91ed6162875d09ba0b92020c0410695146e241851a81c7022407147af999610d466647a992f60f1c02d827e8f4f171c25242ed85da25fa3cfc3c712f50bb61e382ec8ad730b40f48c2a814f15ac0538799173d029e0538bb68f332ea45d58b9713a62e52372cd8d0dca363a1e4c3c912f51e5e20d85ed854217b21afc96f0dbe0d7a176c97f080a0bb23cac14f0145196e32d8972831b143c28981c6831325ec02d830104fd04c60c68189131503463f28a2f0fcd004e009800f12fe0c9c202813101a11e4e5d984910f1d1e466808d951a263614692877b0e511e3e5c1828f12de2ecc5da8687172a09423c6c3050c4311cc69045a392de18842d184a08f1325fc2e488fb09711dde10481788ebb0b140e687430fdd146e4b8870501ad143628d850d17fe30045fb8beb13ae2fa2355c92712e518666658ccd0f4e25e229bc6ad12de073c01781c7008a1aaa29ac75d130114ce299853687130e2429b427d871214d212dc25b04f909361268bb68ad7029c5dc45378ad614da148c56b1aed0a2e1458619052232ca377c28b195d0f361458cac852b34dc14a43c9879225fc47d83cd12e110364a1840d12e90f261e4897a83d31bbc0f4896c8ddf25bc37789728ee710f43bb4767802a1dca39bc0710e6d1a36037868c8cd719ac4bf46c580e21d9a051c0a30d8916362c689768adb195c262856c83f707ec4bc425592fe101412a476b87f624aa364c0730d911d4602a87508dcb0e3c37244b1896225f20c1c18312e10a7e14f89748ba7174c4bc46518caa166c252428f8a120a3a06fc08901bd0de632883788dd71bac4ba47698ed61da40e347858e66239c24d43e78b360f9a3c1c73312f11dee69a82948eef071c2e1864f0edd1dce19386a08ee31ebc4c0476f8b3e12923b6c69f03991d9e03587ad0e8a1cda3afc7430c2a07323aec37d094e1d5a3adc3450696046c215849c8eb31b240e34757863a0c7c0d44379898a0de216ec30105b91b2603780690c9e1b22056c0ad12d91d5606f89a701c11d4e29985348ea3028c0a486ac8e9f10c44bf474d8e6a1ce44c5474b84ea1c5c203868717290b1e163847312f9038e06f89a901c51c5669083058e2a34c4182474984ca332a3a3cba908462eaa34cc6250d311d063318661038d1cf609081cc858f346c1638d1c81e72c9c0798b248e77344c2f8c5f105291ce6665855d19991cde21e872b098d1cd66668ccb053225ea14dc2990536262a2aec29b12f50a4e2ae82928d47134c50c84e887f70fec4b9412b92fe0dd409586688d1b0acc2e84249849225ea2f9c97517d211d42f2cbf3181109864b68afd04c116a62b585e483c7078c0ed898a808f0d84023836886570cac4ba43798f72138c1bc424f8456093a112c0eb01da089415d43c3981e0f0c5f48bf2885f121c35185f303990e2e346842f03990e166c68d8f070a0e2a191cbff0d86300210fc21f0645046e08d85a912dd1b961bb838d12fe072c45a86e48e5f34946ca8d351b0a0a54394c56b1ae91c96098866887030e04453897e81b703644da80da8e471bec1b244c192fe130450d84bc8e4301441d24083810625b238fc6cf0006072a372c00303991a4e3a284c68c771d0c3f4402b81ba00ac06c461d85d20a8c2ec4161895e030c0b0447992f21ccc47384af0b5a05860b081cc8063031c01880c8833f0e841d9419b97522eac0cd819f0395119e07580ed13150d7e4b785a711d21272135c98107ee0d7a10fc21f12f509863658260845b11e43494217842e2e544b6822d15fa09ac4b884070dae119a111c217172e25c44b78b830d0e088c5cf8bb28c3711e431d45df88f2177a299c61b0a650a4e372861b0525114e23c8452860b186c1824509842e1422228c61908a109f630c827c89ef085c30e84f718410a2e30c828a8a3f186428f424d842e093238ec2170445096630e821704b1029e10b80a689f7085c30e84fa89eb085c30e84f4844f187410b8619044e339a38dc61d042e09aa27cc2170c3a13e238cc61d042e13dc60d4717842e18742334275842e187413a4261842e1874130420f842e18741074493842e18742498bf48a17002c285428d80160a32281c4790a050d0623c83408a0f11e4283446b88f211aa22ec47908b914de37285368a6b1b9429a42958c360a521c4c61b1a760e2238ac6e51acd15ae3728d68842b15ac10a897c8e270f0c388cbd317b91b0e36386c3039912c62598a2709611c3e05280de8e1b25bc2648a150875060e0bd89cf03051c2e47d897e8107020c4b9470989ba1fa2383c61d042e09d4203846709222e5a22ac47d08aa033a381ccb719b61bc665f8c9f19511bb666b8c9f0a011bae2688a1f06c90a7e37d8663053d1b8616d85d90482162a1c1c41d130225544bb426d914e0e0c4bf400b842e09b43758b950dd21b8400546eb849a002a374c68717011b966b083291ac5085e5a48b4b0dca085c4b946e5823625ba23cc47912f51876116896c8c33186430e897c8c3725b430d89788dc3088c05345ab8b5625f20a2c97908be07ec0a284868dbb0ef41cf4287886a0a1a36bc491170505060a081610fd91b3e46088bf03991b2e59380ef16491a7e34f84208c0f25f430389788bcf179c4b846c9838e) (q (ReplayFast.packedGroup 6 0x15ac4b686cb09562c4410b82610a122e545cf879310822f7c053884317c6206461187c9051a14343e2828b12aa371c1cc88a30f2e33cc1ca839107360e5c1e4881d12f625fc1d983bf05f61ff418082f117a6119c0f18c9f08d20e9460483cd00ba307c06b825b17d616a624784731a1234b46be83b3077e0bec3fe830105e2119c0f18c9f074a13fc654827108a21cf46628ccb196e1bb441e85210a0221142948d010a8633f42958d130a9615243108898895725b445183990ad61e5c4bb897112fe0e541c8839b072e0f2437f897912f61ff418082f305a212ac4b886ff072a0e5c1e482310d8a16a4175862512e60ea415b882d059a154c340482d8dfe163446d88d90cae22dc41644ab92de028c4b988d9095520b62c181c68d8b12042ab855f112d15b60e384e189c215b22a7c54d05d61b122a6c4810a9a153c44b46c5831a1f5445b456b814a25b2255c2a1059225c441681d512fe120424186c5022e1f842558347026a0ad41aa82c5116a15ac258482d884e04d408b84aa8d8b25fc4168927058a12c426287d50d8a071a113c227193d23062d5866594120ea2293c399072e1ff44bd44d792fe25d449f88530cd6135a14fc97f12ea24fc2e48591053e120c330852689af25c44ba86f912fe214c33284d68b4b169443748bf8a02150a45bc7270d25135e4ba8971116e25fa081c9730996040c26b48b786561374458c97f127e25c43af8788915f120434048ab8ff212c2453c73110dd228e4c0895512ed227602b83a5017200ba303c6070399226e15d83a484d72604150826a88b725cc493845a8d732ffc35c8c0085cf1714173456592aa25da1accd7d1ae615946c1835891330c1469282931ae61dec2b28d8307120a446c2854106b3365c1ac4527838e10242934897858a0b9244ac74307a9224e399843e8e131fe4384486d9266263215ac97f0b7e22dc1aa42af855e0ad441b486b8e8622d425d48698a561d4a432cb9510ca25c2433c5c30c95219638d84070dae1d2a376ccb7195632fc376462f8c5e18dc0e6486397fe302242fc1d70399087610e84b8907722b4459898c8cbb25fc41d81c68a0b26041f983fd07dd0d6623585070a0a0cb41ac865c90bb139449f80d08acb25fc6be8d830ac9216e2828358903b26041f983ff09d920461f983f513151f861fd89270685149e3a2878884c31f8413042a3854620742934431903a10c230dc81d0522186a1a0c81d05460d023a5c8110fc21d2a110c2a3103a0882116c81d0459085e3f08811042d1c1e40887e10e0d216640e861a8bbf20742ef45438546150a27bc7e1102213da294c2a30a510e76151839c84b31f8412c44fb8fc2204427d44f58fc2204427a471b8fc21c6a27cc7e1102213e238cc7e110221c6238bc7e110221c5a13ac7e104e9083e3f0820e880f2044203449390221f84249450b9022142a005c81100162f3c5f3432d903a0cb21acc81d06b121161518cea908720445e5484190222f2241ec2a319d920ee20485c7097120de4c083ef13aa0df2419c0ef060202941d2483192e21bfc417c483084d0b6e16989bb05b520b64bf85bf114a0d522edc6b30bb503c608b84aa81bf07b407880de8247048c255405f89320b42029c34700a60d0c02f8346844f204415187e1196e089a136c26d03ae1b3a414c7d10b1920966058bd5091d208e23e85b2903f13f412d412588ca0732089c125022612aa40ec81d12fe37644a08dda903b37642068dda854733841518ce10f66338a151c97d0546338a146c81117960a3240ccbf90785204e09a840d111e19a22fdc13b0bf51ae635c81e112e915d608b857490232efc32d8bc08e2725d45f58bf70e25203e4c083f705420df22b4cccb0ad233323e9c9810fa60f92405c2f912f120263948d84900f23bc46e4585829e1612401c4ff08a11ffe5ff81df180113060f08bd318022f742f2417392fe1d0c260817307a91ff618080a505a90b6618080a505b11fbe3f08b110d9609d23f6c2ad05a11f9613087e195ca02b457347dd97be2fcc38f465b8cb625da3ecc3cd198509ae1fb831704d627541f747d785d2029416b47d58ec21d940e347d393e20faa3e8c6550cae071a3e7c8fb108e23721aac355145610823e6c15102a60b2217dc2fb05c60b520a6c14f029a0b222c8c9750e0a16423e5c25b1812307a2b5c4cb0399098e08b834284b715ac12d42218ad614345fc8221181a147c611852504c60e741e6852b19861d4c66c853919da1e442ef44518ad611423e4c56b04c514762b5851c8f8b15ac11042278ad6089a2d4c6ff09e110c66be897f0522361411685411ae2177c6b684311b2901560588055005d0db6099836c8a4f32a4662873d0a4233b42938d010a56344c3a98d250a721dec2d485de8e7b3314381464b90a21dba1c0cc0d078611d43254105820a1f243e2816084db0e0413681ca8d871b0c4b9464992ea192450686468c8b2ea43228baa8e3f302c5e9848e8dcb09b438f448b8bd61cf425043418ad635f44bf84691812307c12d8ca9197e33546758cfd1a1e348418282911b0a150424784ff08a214042a18549052635cc6c1834088a71c142e486ae8683365c22e8341065a19741ac848b08a615966c88d93086235b42b244ef9b1a363c45b86e48167332c66680b3045d0b0e27784cd00ba0b0c13f47c78992) (ReplayFast.packedGroup 6 0x24fc27286fb0e46252426985c70faa250c46e882311c2245416285f90e861fc2376cb110d9602943a58989193e123c67983cd09fa330c12d85210e060e7441e8d010a5a1d4c2188451182a13fa218cd2d0dda211467e8d151a4a1dec21883051a42342468747899132135c3ea454192ee150432b89728a8325cc033897712b234b44aa897907062e0c38e80a7051a210c1e4897f132209843c7884117c6143457e897b12da11cc4b78d9d098a1a34270808d09c62c444ba8beb0e261b2c05283010e961f7428e8989193e3094679851f0f920f344c98d6d03ce2f4c13844f792fe24fc4584271996e330c290839d12f60c043658b111b8e35f44bf8d090a560e143a98271135601446658971172a336441e8d0112ba344c67e8d25108a1dec66a8729197e3614654854104b6177c3c484f6870b029406c83a500ca07b40768c15070a1e5a4c9c8990912092416a498f8d1a138404684e3131e25d24c8c955130116563c38594931f0c04484498985420ba42ec4987879201744d58440907720ec6c7472392ea139439145bb8f4207d208ec97f0b760d5408e84a4930b24fc2e3869a930734946848d12913b305444e45d189c617424aecdc712b925ae0a48147035125a64f687fc8fe320d43f84897912e36324b3c8350bf1259660a8596925325d449f86f91251258e15582c90eae0e6248bc97112ea24fc37c85c9122e1baa4b0c08d01b5257e604881e889f113c3ee495d9a2a34943bd838908620c146908d091a1d1cc6162831b0e6207323c8c53919b2177c41e879092b7024c085494d89ee096a4a5c1d505921f4a416cd1310590a961fb82a5106d12b62568a2d093d25264bf8975127e17041aa813b09d1251e2e389428a9f34942a7492d85c60bc464f892c916319ac45846658cca1ef231dc93f0bb60b1431d49459b1e0eac43887088a9314e42a449438faa22dc0e349398eae20da498c40708d124be6878d250f4524b61c282a28e332f4c38c492b8906109a48bc4e3122d1e266ca8653071d1d164bf893f0e8a21543c447318e861cc425d470592ea24fc27287051253172437545f7907a17dc3bd416582ce267c0b242238446210248ec78f1081216666b884489bf1ca442c44c199522412227c44f18110eb66928cbf0ef633541c484df0c350d2e20380050982066a07ccb2701f22c92100c34b13860d120f3c3ad07ea0bc40f3820092330c7c3ab86410af1245e0e38097084d245626c81690399244e48d89809223239c399859f10dd243e0ee80b2889f11d45f5438f9b1a363c1d5838f071a113a3e7c8e70f9d243636084b68733051c1cc490983e2036226fc84509be0c120f0cbeb18121c7c484832283bf2ffc600832303c2077c23742918522361211ec05d0479242e3ab880e89eb188427a44d78c9e135a484c653080d241e5c1896f12e22e5c34388cc920b32fc4714903879a0a8a480cb9702ea2e5247ecd2519fa1dec68783890e2a186a478cc230f911e7e3cf897091db098412848eb97662102472c4611755238e66a88449147302445148cd84a2101a464c3cd04b60a8a461c0450935228e65f889d983e096c654489991ce211c46e48978a4e363a3d1c77b1a421e8a298c531105b34943a9854f8ef6153a2f1ccd90a5620f43a98d010a72344c2f14825880e2f7a3d1c30508611e5e2cb82a28f27101c247476d9996333430c87a313191b1668786ad99aa211467e45f199960a5c66643418be20d02324c6110ad518865d48bab0336075c31745a997be16a22f1c72f0bbd16a65f485f317e620922d2cd0f0e29165e60f825a8aeb101c5ef8bf289f313e4228456b8cd61db22a7c5390e5215262f185de8a4f0e341c781ca84db36341368d8e8147028c1de897a8147028c1e0897a89af171c3b744ab8e66239c2d243b383de03721cdc5970b7612921ccc1a30ae90e5e2d086df0232128422f811f0fa213ca1cac3af08ed0b462d084f28527136c17240a392ee2564051422787f61f841be81170591028e4bb88a312da0e641cd8397044e0ecc32d81a312e625e414980a312f50a4e1cc897f07360e5c1e4896f052625ec05287fd06020d641684391924a24844c640a3814a0c04051838b85920b421acc89d05910a7e13c8206852725c437f82310b1a2364287854e844f098428480a7051a210c4b88b95173e1e4c4208be30a1a30543e28d2d12ee228c4bf8afd12da0e641cb83c912ea2fa437c85e717ee0a7c1c08b1118461b2c0528527042e1f243cb82f317be0a2c64f8bf3079a089c4bd896d12ee25c44bf89750df2179c052839907360174356897911461e5c1e48611072a0e441cb830105a20b2408b89730fc219341c54227993e33cc4b8897f12ea1be42f3829f0d962c4426b8dc70c222fa42398d09172a25bc5c0849109f6302c60f825b19521cf4662883d0a4214a4680852b1a2634943bd838917a61c642288d7d196e1bb4280884519fa343c6908305052236142a083590526089c2a4438b8c920ea2113c2270a8615a41c543b384c21424053828d108625c45ca8b9f0f2621045f1850d182a1f144bb896d0ad61b2c2558b11042e2f7c40c8c230f920a2c1d986f917d61f7460f825b0dde25ec4bb89551b8e0e644b688a30f2e33cc1ca839107360e5c40e8bd30b51041647389270912113426287d502090ece4bb8971182a)))) (q (q (ReplayFast.packedGroup 6 0x2fdc606851d12da1b2c4aa8dc7127e0f244ac8d2d015a2644239897b196e0c0464f851f07061b4c4c48c150b9605a46798c230f5e1f2429283cd073a330c66c883d1a0214b40388847132613143c440719ada1d4c15180ad12f62624679820f0f1e21044ba847517d225fc5c1896f0792367403780710216245c57e8b97120e1a1c27d85a909fa13fc12d845108610a8e204827900e6171c3d3865d06ca13ac33c87db0cee12c213cc409128509c64ba893f0a1e1c8c204894684471be42f3421d99fa3454692854b0f45018615087d680a725cc4b7897712f225fc02988531302211c4b6838303ce256469688d7118a25444a7897b00c20ee41e589ab1b8e35b41948cb71afa11cc5c1871d014e210c1468d9d043a10240e78271073224644b182a5182a09e40d2826f106e06d42ec8cf31a120f9440e882307f6332c41582e30af62f4c1d48c9f03c604c44c58be1010a079405e83ab02c608840b8822317b909c64c08d2d1b8e35b42398b830e3a029c421828d12ea2fa449f84750a220a8c4ba864d127e208c27286fb0e460d4c269891510e6220c162827085472c44052820f1312327c3c78cf310822f8c5fb8c0d0a3a147c6848bd3182a2f7461185f30f92307c1e6825b054625142d98457016a174a14fc4670766262a138c72d09761e743cd85f8843b195c0528067131d01860308972821725d433184e30df20caa030c97712e225fc02988531b8e26044238d6d12f625e44b68d7d08e62e0c38e80a710860a341e48d9d12b20e0c46288d71a5a01844b7897712fe014c4298981108e25b41c181e712b234b46b6897b08e62e0c38e80a710860a346ce80670cae1a34270808d09c62c444ba8beb0d9602941078989193e1e3c57e821719e621043ee8be30e263094286851d0f92147c1e68bd304e101862048061053e34240858b110d960294180820f1312327c3c7884117c6143408e838f182a1f1428f8cf3042e2f4c5ef84691032113c10e429f92e225fc4ba8929127e193437c85c901ae137432380930ebe07342e9816d0985089e5f587130fba08766118c1f0f92232208ec0e90e41042e2048971106221fc44185bf0d05014e4b9854112ee0e0c4ac895517061c74053828d10862644130878f10822f8c2868afd12f625b44b7811d182a19343e2897517d61c4c61187c90516014c5c1871d014e0a3442183c912fe25dc4bc899104c21e3c4208be30a1a047460a87c50c9a1c4c61187c90516196c4aa83830a8225d468486550faa237444c8d6d1286073c5f586d112de25b40f389591a5a32dc4bd84731b3a149c4c48cf302160f2c1dc891912c617643e981b505c60ffc6658c9f0af604c40f1898b0a4a0f340f2839d198602f42958cd902c61d4c41e81711a02241c5e98d1317be0d02029cb1104de1b2c48c874b193e25c43ee83cd00a505ce2e387228217208c4b8810b1062120c50485bf019e0b143c58787096904764bb8541070625644aa8b830e3a029c1468843132209843c7884117c6143457e897b12da25bc3768bd317ba206428e82b517061c74053828d108625dc4c882610f1e21045f1850d17a62f7440c851d0dda25bc1c1896d0a82079c4ac8d2d12aa32dc4bd84731b3a149c4c48cf3023a0f2c1dc8c1518461f241458919055617641718c9f03c60f346618521073a06d40d287d319960ffc66c8d090af6262c098883d0a56079468080bd12ba058c67e8171108a241c66a8469114504764b6897712f20f244c88527131225bc0b989710dfe25fc1e481cf128604742e282eb094a1204162825d0cfa19fc258417382e606940d187570c820b2414f417392e21bfc4bf89911312087415585d90fa620ac16681730cd6089c4b882490ec21d9416f8441061222ba113c8b711ba089c24188230b2a033a113c9430882171424084a5058a0ea42b586810cf2282426d88e0843b25c437f897f13221d5c45888dd0856089c085894303aa17144a5864104390ad658886cb0e96327c234851f089e30943e483cd04de2464029897084df0c0405282ab034a01ec2ec82df016e09dc1d24053879225fc4bb89790fe235b44b68991014a26246798c9f060234b46e380530346190468482df04de0b22029c3c912fe25dc4bc87f11ada25b44c880a5131233cc64f896f03ce34b46e38d0904de1d5c45888dd0856089c02982c903aa045c4a18347056a018416283a90962289c3bf84cb10d60732030c47f0b65014e18080a50bb21f4c16f82e300c209dc32083a5022e03ac029426f860202946be84731b3a0d5460a8d8d0f2d06d6133826f05bd02f605e80b9094e06d41014919935624641cc86410af2258c14fc1a9053e0b7a470c545096d042e4b884831046033c085878b075122c64bf82490faa07542e2894b043b0b240d482cd0439149e1e4897f12ee25e44c8896d12de02ac054875704f207540d183990faa250c485897111ba120c41186ff0856033c08582c5044e1e2c3c383d084f302a405589b70b161904164820704f21b821aac97f039e015c4a183a50b8a03a4073852706a91fc644c83510fa91bb62a0897712b234b44aa8dc712f20e0c4a8894f17061c74053828d10860f244bf899104c21e3c4208be30a1a2bf465b897b12da11cc4b78d9d12ea2fa423a8bf7181a14743c48d6d17a62f742f98c250f920a2c376897f12ea) (q (ReplayFast.packedGroup 6 0x1bfc49545178dde330a287ccd90bed135e48787ae80f7069403d43c392ea16f435983c289131fe42e740a3941a0e1a003c0a3000d114632685db09e5110e234844e818b1a9c2c081e90106031216dc1e900250abe2c082c484cf0694170425f8e561a4a12bc64d0bb61a3a058c11f058900a612f8256802725dc32686f904b9001e4bd841d1b3a001c4bc897712b2255400980b10792226447388dd065225d413382a1055e176410280290346190416d426797061c741e38b95173e25c44b98beb014e002c4b787e504a208dc5f187130a1a2f4c5ee8bf303c208e44ac83c719e61aac4a7895108e6327c146844312da25c41e48ccb0c32099c3fe854b089a1bd41144443879a148c65b8c9f1a5a371c684889d09ad0e8e6928d210ef611420f0c1e110c502c6003801312ea10144bc897712aa256420e82490eca1d8446b897b13c20f1c4b889730fa202c449389110c960d4409a844281631f540e984c50602122415083a305b602c419382ae891312243fe896c8027004c4bd43c3870e28342d84013883a001c4bc88e712ee255428783c911ba25b444c8d9d12e619345c1871d078e2e545cf89710df221444278329182a371c4ac873311ce11cc1e480a700160c040308c9f0fca094411b8be30a1a09bc0098bd317ba2fe41e188f1079a152c1338247199632dc291852912b2327c18080611a12145a294c5d1038e150417c85288a830c040308cf3193e029469685d91a120b2426b81a30acd004e4ac8c9f182a2e0c38e80a700160f1c5ca8b9f0fca094411b8be30a1a09bc180806119e619344b886f913c2371c6968473079234245e98bdd17f20f0c47883cd0a2e17440e381cf0a82099c6658cb70a46135c65485970be6101410284ed05920cdc0094567995215362f985968a9721443fe85410912131421e4541814a0c0439988e70ffa125c294c10512b6126a28bcbd317ba33cc365864d124e256469686cd031a12143538b110f5e085c2918469089e145a287c97712b225e4003841d049225ec4b98529098a143c4b6453d8c5618b44c645298eca1d843b9879e86fb27cc1be4517996e145a293c20f04a1147e661851d99b2093228bc5970a2d146616482048983130467e45179952135e6618cd904c214ac26b450f84e21ff227fc8510cc216642dc84a489fb0a541c444d7997e09344718d1311f91146182861a8733327c1cc44318a961e32064c0cd0192159c041848887670234494439b9a2a34920cecba9033a2eaa1ccc46310b20e1665b850086ab081c2c5434b941212d20f0cbeb12ea07841a5871e86a723945d443479b1a1b946c74341975218bc5d5432d85521a8215ac1cd058a12da152c8570caa0e6a145c51d05150a8e3e2828a851b147428f426f8f8a147a12fc32d04bd098641e852884b720f4681424d907a340211dc24d1085029e0538842847330943e44237976a2102100c2010eb5089e48589808207040c4be41e781221ef2035c06b0e6d078e008876681f70c7c1cc40f78826079a05ec84b09ad01b6327886680cb017411d405380ba08e2027c05d046d001e003897a807f00fc074818b009e01b2003cb830e3a029c146884300a625dc00382610f1e21045f1850d0a262c444b78afd12da1b2c3a58bdf103214741e4897f12f225644c88c9f0a3e02b405e8301023a1d9444c8d6d012e34b46be84731b3a25546e3838303ce26241378cf31a12246460a8c230f920f3436980d717d6089c3ee8897183e022406f80e704b60e14387827700ca24b416a40bd92f625cc4b683c912fe25dc4bc805312b202b44c88473000e0e0c4c48cf312de1d9444c8b830e3a029c42182610f1e21045f1851316222bf4365874b17be20642d48c250f92327c1e68301051a143428e828b12ea24fc5f48d6d00d601a46968d9d12aa245c23a864d1b8e1a1c4d586d3182a172c0b48c1f0f5e096c65480bd0a461cf427d839d107a13fc68084510a5a1d4c21840bd972e24044b0892880e31c64228400792e625dc0298c150da61b541e4897f12f225641c18951129e255465b897b00e202b44c8896d12de001c4bb8053182a25b41e4897f12f22564056897b13220e0c4c486d30daa25545c1896f1b3a074c28780f701f62c4457e82610d960c043a5878f023a264c64f88411ada24644b88b95017a24fc2e486110d5e1acc31d40bd99e61c74053828d10862f8c28687c50a3e2f7c40c8c230f920f3465b8cc30a420e746e38d2d1afa25fc2398beb0fba307c12d8703107a340429687530862114438c8653071e34241134007881209e40398987054a25b41e4897f12ee25e44c8805312b234244b781e7073602b44c48cf31b8e34b46be847317061c740538843051a3674130878f10822f8c05e896f079225fc4bb897900a625644c8896d03ce02b444c89270c961fc4488824910f225c444f887b0af20bec1ea83b9079624644b18229034a1f4c0038592817b35b415183b90796246415581a5036a17643e98ccb10560b8c16683ff193e078c4c581310af6001c0f280bd02c605c44838bdf044236346c788ad116608a44c688350fd61a0429e85ba854b09bc48c897105d6171428b84cd0a3202741d7823a854725c42a682ea84e30ba4244407192e62fa45c1871d014e0a344ba84750a22210c4bf897712f2014c32682711622083c3c7884117c6) (ReplayFast.packedGroup 6 0x34c68d46478c8e2472340c01d0032066a33dc023003e066a335c97f0cbb0c4412a46298856045c0b244df9ada137a2fdc91f1246263228ac8650a290dae4bf836b13960d9a1e0c3170b390ae60e387d5031a160a069cd1d058e034a0ccc97b048a0f040c4402b8602016c015407f92fa0ba403f82b88317062c0cc45d5861a16be4e6817a8b270ba416c456381de158a2acc9571301155603f807a84ff087c13f45378c8625da294c9750bf219342be4287850e25ca28acb9512e225bc5c084911199099e13387e8899325fc2028724859b0b3449d83e4853b25fc14e81ca898f113c2cb42e184860b82131c3a704c5128e4ba86fb0dd512562e285fc870f163c2fd81cc85eb0bd44c04211870e1e6c108438197ba1c4c5fc8380892720ac4bc444f8fca14245cf88eb17be124c227897288471174211410185d214a207ec0fd020212c222dc82b05d2058221ac83b1b19022e045890882cb05944b7442596221b2c38d44238a0e216c3218028820725bc1a781030f721efa081c96f069e040a179c2f312d9066e5d48bab033625bc24889710d2211ea1f3c08d0ab203620a2c145039906660cc843a87431f5403581c6872f119438643878bf21e74108434392f223cc24d42f5880a0bd214ec43704320daa141c41b0cad08be14e822e84f30acc13c404180820d0a021c283008609fa186c13706190d76360898c86ab0e74295433383f2094a170c795035104ee09d80a30b5d0b4e2c582d2850f131422d42858dbe169c250427b8996095a133c21f0509097e22f85d283cf1bcc11441e38ef212720c2c403060e094a0c1c6990c3d0576424825e822318942514001800225544c041038f721322000c959000101563fb842480130e5c4b9400192aa0c5c4b68183048a190c46988d911b60f043e682ad11960004180805b014a1ff44bc849700aa00040c182450c861ff405282fb05e2236c1e087cd073e232c180805b00121b7c4b940098742040c4ba800904f60fcc14f405582a2078c4ba81f1074a02e402a82c9025a068c24a818502220574314811b09421b7c4b94103848a0c044b980a50f9a016c3268103026e093c06e82c9017201520f1c97f12f224fc13384b90b820d7421a81e282070f0412287cd073e0e842ce82f112f20c04052849705420ab402d89730b42079c3fc84cb02060fec13d89750b96137435a8387096e204c077837101ba07e414f427b814a10141d284ed0172068c02a82c884cf24fc38441e792f20a1c0f1c4af0baa0f5a0c1c6430cae25b20a8c21f031100064aa8317000105061628895039900064b689730dbe0914321859d12f223bc13388db11b2197400082a90f9a0f9c29b81cf08be0b2424e81a308450006321826711b6253c46c89510cba25cc27086df048a16744bc88ef05be0c24000865b0caa164c36a82e1059a25fc4a1845f08aa0464340400184d625e44b985790a8220dc12282df0612138436f859d078223bc0f385a10002138405685130bb20bcc28a400184ba04dc37f84c71056208416980a9000225e422f858308aa174c2aa814080030ccc18488ef03ce078c0a8897f0002081c13d818286670e7c1998255116e250c0c181d504f60d52263c9790a2a11541d44423823604421f3c72707ce131a0c1c4e10dbe250c35d86510b361a0409a84a11266108c0c145a192e61684250811f09e519764b98245078225e447786570f9a0aa44ba864d0df61b7c32e85370a26097232ec9790e4e131c10f81888c171684228451592f205841d487270d75099e4b68643055a195a0f1c1e304ce054223dc1930395079e0f38955130110963f982c508ca10920f9c3050d8a34820a0c1410399002620581f30011079e12283170836079a1bcc51506f10f9e349821f05d902c627984a10bd602c20f3c95912f223bc0f3896c867719541f341e792f216744b986df042a0f0432b87fd0602018415687cd05e60e7c19d81e70b420d2c232843b01ea127a0f3c7cd055a25cc36f85eb093a11ec02a82c903ce182c4ba434b87520b141a541e792e6193422884f30122079c33d83a88c17068c0884605866a0daa29bc2ad09c215b40ea82c90b16016429b456d856615b20a9c64d0df609720a8c15302a115763028978861b04d430581788533016c2ae8299053d03b6076830c884b109421d44d189a213a451189748caf09142f0454383f610f21c2c3850a85193e202836c8c972f742f285968c8f0a3c475868b046d038e07380e2825325fc09483750cd1017e180805e82a305440d4444397a62f7422189728c8710744aa89808a3f302411c417392ea24fc0b94395879a147a11ec395047918b618480d08c571cb421f457d8afa25d230dc96d15fa1fba30cccd904c10e8e68783a289f725cc27d84751005146e28d897089371e0c24d45b992e225d44bf85c90c220d9427580ff0b7117de3ea82f703aa1262066c8c301990bf617182fd05ad177e05981d70f5d174617185dc8b9f09443f245c78b2e16f65ee85f2888b1f5422245bb858a18d4114432d84820cb22dcc4210d3e16bc0e645b3842e123a2d4cbf311d62f722ccc53919fa177c68a872e8b2b14ac41645938cb619641f2457987f6246c41b456792ea1be432683c28a97249c2a0c4cb11550586321816107a112fe3fc84bf09610a5669082948a53029416e452392e2))) (q (ReplayFast.packedGroup 6 0x1a0e3b08682827704ec4ba415d8f5a05722b0c0770ac11cee4c08963080d1c3e2d3831b0e66249c43747038d3217fa375cc1511e11b0e4b786df0e05105e2868416854723c41514417882e0a8a340c20f0a1119164ba8be908ea18e2237c6b90d021914237445389ca24fc22946a596221b2c12c430f8042008c00e840d127e0a72112c97f061e08921ddc6f90775028609780a089bf35b429687530e76137a2eac7c712dd032e4b6880b0195161612287fc81170c04045420984120f244b8817b139a1a922b5c971026e04d42ea439f92e20bac2e284cd013a15aa1a4c3a70b0a0e7a025c04b06911676030897c87af16741eb408b80b6022a345c8f90421164e124859312f512b625689788c0b0bcc40b82d68633161418c45f3924e224a2f3c07900ea1be42e481828bcb132c35a87f9096d081e302820689b325d432686fb09b116f63dd89808a03213c4b9843d078b1f44143430790b232dc2804253860e0f1412942ed92fe086c17645af92de23cc22f849c8ac3024436141798b5e05e2290c217193e0f3228ac83503e912662af8561084d0146074805101c911863c2897888af25ec180870e888725c45ca84910e55105e1c088f088270bcc2ec44078aee08120f3c97501461bf40f343df8a2a123a128c457090d08ae09a822b084d08964bf821906e60daa10bc521196e330a0adcbd3070100360068b11041e24740ad896d1622110c365821682b70034588820f123a110c5c1896f0d0e101c30d4157860202941c541558376070406c400d92de25b43f2891d0e2225cc5e98bdd0be625ec34580a50602003420e838a801b1f9448e896d12f625cc2218907001a25fc5c18b9502aa0944203867b0c7e194c2e48301014a25dc37f865b0b2224fc0dd81c10e16001415d80e500ba179a0aac973170625bc48e82510c961184203400d801a25ea0a4c7e504a100ee3ad84b4801b003448e87e4801b30542cb815b12de16f424c896d001a25644bb400d814a25cc0ad87e5182a165c2de8bd317ba17940d2844312da00ec0068b8312de0c04320897902aa0c040d284050076052402d83c703e20e2c2bb80e50826105c10d822506d905565ca8251080e2ea431f865302aa055c1ab86eb12fa0f7c156849707521d6c1a546eb883a0b7a24cc97100b60f1c09981f10b5d0d5e150871e82b71f9448e8443120e2e0c1ab8b9504a2101c4b7800d0dd6056c24c824712f5126639b824112f5056e4b987110ea21cdc20e84990ca618fc5d4876705420ab44be815b060225ea0adc2d505e625ec02b8979005e0ea41a5815f02b61d6a3b3c05f12f51d6e10a87e08ea30aa420e896d05be0c044bd4711801e005c39b4357923a0d5c60a85bd0b2d0e2e32085ef0715178e02d83dd8602036a1abc96f12da1a2c0d181a5083a0d5c320897a86af068c3a882c905be0c044bd431d8e22088201ec2a106ad00461e6852519860e742f1400d8d160c74008800d07c20f7401e875b0c8225ea3adc05f12f51cf649f870a8c972fac5e98c150c9507860f08596863b0c7439e474b84921d8c2f0897a8e7b1cdc48e87e48e6f25942bb85bc8e572e7c4754725982a23c22f2c1c1035a2fac5ff85e48be706942f989648887110c60a85968e43190c10540c792fa0f4424980c68e3f19042c945d1844a1d52261c2f10ba112f64bf84bd146a130a38cc9770df6097231ccbf7181918ce5d48bab0c6618e44c6471781ea187a1bfc24506fd18f6322863c85270b1414981cc8e1f25ec10d87a88e1b25544c0470b839a176c26e86ae8e1325d437d84e5021916fe4b885bf0a451a6e37d869a8a3314644c0437f84920dfa383c3af00a51b1e4bd8cb7016614922ffc5a70bfd1a961e4877688df1ffc23783228c8f1e043bf849c889f023c03c8091127e0502173c65510ae0b9a19dc6a317a6123c3f28647088625cc40f844f0d720c8c002819a82470cec4b94115822a048a1bfc89912f10dee4b786df0d490a1e4b986df050d0896112837b06fe119a230cbab17522ffc60086b90d8e1182381c5a7093913ae40180038d72000a07fc4eb01fe0d9237ac40d126e1f4a1f8c2a107e10d0e22f8342800711d4191897500061ffc0e5465f92e2120431282c0824b25bc092865e8ddb132c25b468390aa1a0a31ec63d10be066a375c95912ed16f64b98bd30b79196632d865904091b964ba85c30df2176c05146d5924e1adc40688bb03fd197e4b786990cbd1b4e208800301a51a5e328859b0d2e13ca18cc1a9063203c2368c9791036126a17ac98107ee0c4417a40c78966020c06346cd92fe1014188812a87d7106c12286c486fb26041be83ea87af00044b740fd92fa0f4407e83d68d8b0a8408045158fca1452351c7070e9625ba206c40d128225fa349c6d908911a460e384830b0d08ee11d8ba9014e1c745c18b8113a22eaa119c96d008a08ca11ac96d008a08d202ac05512dd0416082897c892b01a424a4009801225ba1a5c34b12f9113e4a68717089d131e38b84c68b4316844b745439466150a228c45112e512ae49384aa8d1b0c5c19483110e16201a09dc10f027512fe25f897c8a8315044be454b8a9625f2345c95912ed1a0e3d688b68aab1a8c4ba42a7854e155213fc24904fd028e4ba80a309d50f9e09b83e68bdf091c2f7424b84961e52196c325065913863d884e081a7) (q (ReplayFast.packedGroup 6 0x63e5f58bf3031e08e2126c40106060cca096c12d041103e628b816481bb149c5f5897517a603e419d80dd0f2508a63e5846f0b2d0726654819882df32a40e440039afa33cc6b68d090fb214746898d2502de1dec4718729197e15246548d8d1b1e1f2c1c688b50005027604e809b087503f641280fc844b209449841ff89c209e20fec955130107d63a889808393137c0ccc77708ad06465f58bf312ea147c11c846f031f2f4c3c941478a7214740a341838e0e11da07ccb11041e2f4c5ee8bf312e60cec4af80f903bd01ce2cd807282eb2e544b884d10e360c320b8cd0908e6343c6928d2109f905be4be8cf308e633f4497416b883609aa024c04906890596378824c82c707fc4c641479a261cbc21140fd97e6165a077c96f11e6168c34c8397039903ae4bf83bd044903a63ea846081bb03cc0cd40d58c8a2f541c0406399521dca017c97f11f6172449f87a700c603a401780dd0f4e018c017864312aa25444ac80e912fe17244c0894f11ae231418080d512e5037634f85db12e503564bf893f12f208442ed8743097a22a4225859d12d902e61fb8836805f190c4aa895112b225e43d3806301d225fc49f85c911f61be44c0894f00ee01d403c861501d625b4052898912fa0c0406a86f912fe23ec2e480630c8625544ac89790f4e16ec180896d130202944c4897d01d6185449f87450902026c07e84b9043e06640a382490e9609fc16a82ab07960ee40ba817105e21e0c2f180dd011a02e4195802f02aa1d5c40e40d58c3e060c09e80c101aa18d4216896f01fa10840c8898d089214544c4897d12fe23ec4bc844901de1a1425c87e3065603ec045838a828f23ec2dd8301100e23744b7842b01fe0cac085808d0bfa036408d816f02d6059207fc08b01f6055a07ec8d7118a174a077c8d7118a121a075c0b50e2d03a64bf893f0b9223ec37c84590d5e114c04684e309ba102432481f10bc625b2031c7a7196e25fc49f85c911f635f464f89790df2256469689551b8e2604321896d00c60ab41508d0912fa33cc2398301014a16ec0748b110d021a8c077897912fe25544c08063054225f447d85c90eca24fc4a7895101d611fc04980fd118a1a7c2ed897281fb174c108897281d725e44bf88fb0f4e1d944aa898100c60a844be81cf059225b42e486f90c3e109c075809501fa179c07a863712de174c0a3862881fb25544c089790f4e25b403181cf059225fc47d8765054225f42e480eb012a24fc4a7895112e608442ed85d3118a1a7a077cc0108b21abc1d2808d09ba039c06d84d7182a07c4268861109ee1d841d5884711b235b46ce831c81d71be44bf88fb0b92109c30f876500ce01a43a285830b0e25bc0228147031e09740f4816281d31d9427284530a26208c31d897280c725b44bc8765039e1e9c65b897f127e172447d8d7d193e1be44ac8d2d12aa371c4c086430602029432b87d705be36743e7897d19e609046b684730b76018c2bb8365182a164407f897317a6023458884750ace142428580a701c22bf43ca80e901ce1a9444b843917ba342411040638df225fc47d85c90b76190c4ac896d014a1764178841306021e9c4aa8981129e25443e9806307fe07140e484030f52039427284530a26120c23389730ac607f44b3406392fe172437c80a306561644046864312aa1f4c4ac87d712fa029417e89790eca073c4bf893f0b9223ec4c0894f12a2038406d80eb01de02dc031853507f620444b981fd0ace08442fc86b1045207d43f187df097203f446282508b7701742dd47a9838a072406c47a78c9a25ca1e9c0ad07a51e8e3d381c68f3f020c065408792de1b7c043479985e60b52231ccab08c50d9e04d846c86c725fc1b189f306cd13a626985550ad613a23cbcc1511e11e563d78978816702cc4bd477f846e110c5c144d1972a1dfa22bc24d196e32fa08ec30102390c3641286d70eb5005e269830d09a100564bd8017002a190422b428f97ba08de14788eb046e1e640a441798af605e44b8459797a625cc3e5859708ea2fac3c944b3914a0c6c16284cb09651e3e2d0858f039a0c6c453478d839e14023c5c8eb0dd2083a247c7930dd2123a1b5c97f077a0daa30bc8f30c2d12ce4be8927096516ee02d842686870d0c4bc453d8fee14f42dd46c392de23cc3614285850a25ba3c4c8f10a411e1e04986d08873083c36b88ea84871d8438941d992f6090c21c81a883a307b40ec808903a107fe0ff8805100207323c2c1490f251b0e22f86c286cb196c2bb897712ea1be41b2478385c60a7a3c0cbf30a3d083e10788eb046e1e64293477f8d022e7c11b84431706149a20bc50b082d0a8e35187610a1a191415146ef8d461d842868713054509663408258849b336c126425b99b6096a130ccdb04c1085e37782168eef1bbc66243cd879a085a3b9c3cd198908e660582388b2f302c2cb423b84762f823b3c23b17c5002e11d800a814f029c5f04761814e2f8a351c0a7001511a63518468891f1a8c247475b8d462f7a147c7e5051d14263f28508841f083c14746978cc21a5a324c64912fd041617481048e1f23cc387439f873e25fa31dc6b30c75101e20389808dcb20a44bb46918caa1b9224ac18d0d2101ce0398494841323ec10445938ec6164a2f9c5f312f908ae097822a8143051c050475192aa25da2f2c4dd0bc9) (ReplayFast.packedGroup 6 0x6940d1895906ae0c04052864112fa1ff43f6892701621132027cafd002a2e0411b85090ec22c444b686cb0eb62064392807f1b3a25ec4b7835f01261b7c2d388e9061a2e5c2f5897517d2256469689550602327c6e3806112fa33cc65b84730662342428482370ec21d6c40c86a30a1a0a2c19d84510ad2059200ac96d12f6001c00a81a5034625640ab401592b225ec4b6801512fa02944c4401592ea013c37d801509b225e405e80070cb625441c384e1127e13940ff81690e621f5448a86d50afa024c3ce86b10871013e4bd825112f2239c00a8975017a25ec423896d12b20c04052806112fa249c39983f1127e0954033809901260e5c44c8461009e23e4410841307f20ab441f8541096611c41b34017863612aa00ac00712da25fc4bd85ef002a06940c1401592b225ec4b6801512fa02944c4401592da02944ac897b12fe04e400b841309c225e439988e712ea1bec4bd80070cb625b42a880150bee0fc438c849b095e1b7c3718951012608d4108847701460ebc3068052813710f422240478ec2056c3924031816a026c24f4017800e196c02e895912ea04e4270896d12f6262467989551b8e11cc4bc873309ca239c64f85090d462fa423a85110bde25fc1e38cb71a5a0aac15482ad07b60f841648d0912d6075401b8c1517a61f54023836104de029c10f8645074223c4049809709061184236871902fe253c4a882f9042207a436f86d9030e005c0068031126a057c3b680af1b3a059209dc13b095504e64ba896d12f62bf42848b110d4a1e2c60a82a312aa371c128895912da25ec4bc88e7014a26244be873307e2001c57e85090d4a2c443c5876102b61c9464f85ef12fe005439b8cb71a5a196c6ce813912fa11cc679897f078e093405285ef055a0f6c1f082c91a12152c01b816509ae0da439a802b03de03dc2ee413988260bdc257849b012601942468139046a1b7c2d384f30333253c4a8821082e334240cc8cfd1a2605c41d1420b873a072429687530b31060e19382ed0aed001e003897880ff25bc36f85a711d217ac186807f093904064b786df0b4e23a4186835f0126060c119407f812608f4119400780fe1ccc4bd88e712da0fc403f800712fe04044aa89590e6625ec423896d066201a403381cf0132024c1cb86c3088a23e4113842312da001c4bf810112f6256403f8331039e211c04c894f00d2019c22288f511f21b0c049844712c60c04052820b08c1111e4ba84d90c9a24fc37d84e50e122454294879b0e61108e0278301014a0fe423080ff041620fc4108975055a11c449f854b09660d9a1f8c09b016a0c04052809d095a0f3e1248496870f11f40ff436789561d72113c22701522622198c6830e66249c42388e70fa20c04052806104aa167c252886f10ee12cc1bf87ec84ab249c423825504f20c6c21684ab05890956159854b0602018203fc97d12f625b44ac8989054202ac2b2897d101e0fdc113833100fd0406080897b000209444b741e7982a23c2080c96d12fa0a84080897a813b02d41b3400792da239c0f38975080a04cc1c389270e66001c188821307e202744ba825512f502764b786df0b4e185c04e8377096619a44bd425581420c442f789550a31001e1c381e712ea1014194884d108e084c1f283e910c20cdc19e83d104aa001c3c68962870f079c4ba840512fa0c441f841e791ce25b418881e7124e1ccc4aa880f070e0aac156854b079e0c440f38955101e249c473886108460e1c4b680a1059217bc4bd442392de1b7c04e83ac879f0f3c05082c90bde25ea1e7c96f0dbe169c30b809d014a12842d7848b02421fd40a1834b085a0f3c1d0830903aa125c320897a875b16bc21e8257898a10b43fa8256870f0c440f38955101e249c32688e7059a0814211838708460c440f38955040a2f4c1be833d059a342440780a1075a25ea1c3c96f0dbe169c30b8287013a111c1c3816d028625ec087c96d0c9a029439988e712b21764209810f095e1dbc12486950c5a0b7a1d6c6870a12029c32286a308ea2fa4288895519e6371c239864d12da01741e3832d04a217bc2c581a91b3a074c4ac8d2d0bb2104c64f828d021e13fc05e806d0ede2e5c2b58b9f0b9623ac3ca8c1517ba23c42a68cb702cb32a4292839d0fb205942958d130759043e399892711ce1f5423080930566116c08784aa8847079c4b6897b12aa21841e88851109e0df419e8423065a214405085ef0b1606a420981d3087a1f54049846087a325bc36f85af0a01079e188896d12fa0a8440782e912a602942ec897a821f043c45e88b90d661ccc493864d02761bcc37e844907a2253c0f3443988921182216c4c50f6212c2211c8e70ec60de40e3878682030914080442191ba1a2c257441192c61f4a1e5c39d10d20f066be897f0f2a13bc3c843b9860e33f2153c2a70e3d05a64ba893f02d10e5e309835108890e3628e81650ad217c43e5863d0b510e2e6be897f08220eac2a7436583aa19021a2cb9f11d60042199cc15002103f65f580fc86571d6c3748824863b17bc4b1401184861bbc4788010861b1824250430b927a0c2a0c7c825031d0946122841b078106560ca886c82970e7412840af848a052a013c3010c8202bc013430399ea147206cc8e304b5009e01380d884ff162c4c4426b93020fdc49c4251872a137a11cc1290539))))) (q (q (q (ReplayFast.packedGroup 6 0x14c4be841d014a014c4ac8988800f014c20e895500a625fc4bd8007009e17bc0a18577080a062a003c053083a25ec18080a5000e25d4326813d12f21ccc473804f0bde249c4bf80530d8a125c015895905be1fb402282c90866230c0ea84c50fa90116052830112f2125c3628733078e17bc49382df0fda0b2421981d5020a0774353818903d2086415e402b814a0c044bc84970d8a1ccc47382dd05aa1ecc3b188c3018a0582003c0a500a625e44ba8249005604f420e873311ce013c4bd85ef12fe001c4bc824912ea1ccc47382f3059e0b2c257819912ea139437d864d00a6028c05b84d2800f031c02288c3104e09244bc88e70ba6139437d895909c219344bf83c700a6001c2ec87b305560b2419381d5025e033c10f8361057e254410840cf80d6033c1d040c7845a25e409e802b12b2138412485090d4625d423a8be90a2219343998c9f12f6013c2f7892700a60e0c4a889890bb209543d982c91a1207545e980a70c8a0a3460a88f10202213c21e810f031a208c0f48601055e031a080ccf312f2256469689750df609244aa8dc70c9a1ccc4738c9f08e6249c09d81610f2a30545e9824912ea193447389271b3a237465b81650a9a2f7409086df0b4e185c27384f302ee1adc22440b78622204c19b86be805708b44bc88e7027a092401580450da234b402787331186209c2e98afd0a121a8c4ba847517d2144464f86870d4a23ac3b08645051a02943658b1112f6279c12089551b8e19342f7847312fe014c6ce838312a21c844c4879704220aac1648cf3182a0f34684896b049e0e742958bd301462f742a68ca902e20e64401815f02262e5c5c186030dbe17fa015c959014a25ec4f38249027a25d44aa864d12f21ccc473897f078e014c1c1894f12a2305411382f3059612bc1088257065202dc01580e7026e1d54051808d026a0afc1f283610e9208d205bc2f1059609244bc88e7027a1ccc17984af12f60294029898904aa095c194897f078e093402d89e7048225d44aa864d009e135c11a83e5059a0ff42748299011a0f9c01f85d10eaa028c05b8135094e0d8c320896b0432040211ac13d12f60294116805315fa1424351897508ea2fa42888c9f009e1a1c35288eb0ec219141468797079a17bc12089551b8e11cc6ce8737196e08d212bcafd0a121a8c4ba847517d2144464f804f0d0e1a9447587610c8a0a3411680530f2e0f344bd8c15027a25e4052898904aa25546e3864d08e6367465b825709ae1e5401581370275095e11a854d17a62f7211ac98919e60e743ec851d0a5a32a44828ca9131233cc6968170844f2bf428486a312ea11d45f48511193e013c34386a511d61d84322828d045a014c3cb80a512f62624679813d12f2095469689551b8e193423989271b3a34245e980c517ba1e542a68cb702c905f61ce852c82db1a1c4128c150a9904f64ac813c828725fc19282ec827b25ec029897d05420ba41c180a50bb104865c18236809f2564029841d028604844bd8951009e25e2055c0ab1311013e423896f11d2014c36f85a70bd6013c4aa8927050a1a0c2d787330e1e185c3e887f9099605f4450868f027a112424485f30c3a02ae05582268287014c20e805312fa0a84174897b014a1762090c053083a256417c812102da25e2090c05312de23a436f85a70bd625ec17c827b028604820b6c96f0b4e0f420a1c92712fe0f1c2d380a512f2095433586cf0c2d04864ac82f912ea09ec4bd805302da1ecc155812112f2249c4b788e90dbe169c2f583ac824325bc36f88e90b4e17ac4938235014a0a1418089790b5e1ccc12b86170242122c1a58143092e0d941d0416d92de1b7c47485a70bd6249c11a80a5082625e42d7873304ae10f4437848b02da0bdc2ae42f980a625f420e827b80a625ec0528959131109d61798342847b17ac2c785a1039908b6116841b00a508b611e897b000208b44b742558ff2132c2a585f30f66104a11ec97d12f6091417485850d8a156211ac08f04f507e620081f904a508ce60a854c845b094402941ef92ea2fa423a8780831710444c040b993020a8405c41479ada0a341e687d9073a21a40a341878a3e11d40c841479ada02cc44b81468307131c654417f801614345e9823a82d3071c22f818b08f610ea0afc6cb16221094247414592f223bc22a814482b70ce419783ee82730ce419783e8822709d42474017908e02bc00b879481fb052407e410f831a1c62048c41d045901de36f80770122182a067c18d019d040608981ca816b30042b08bfe8163008c01080b2815f01d403b87948133023c04887948037006400d80b280ff25f4162842c800f001c029c9551301013e4b785a7124e17ac32d878e802b209460a854c800f00544b7897b000e00044be896d12b20ba42c2400792f600544b786df0b4e23a41af80930bd6001c32d896d009e06943a889590202014c4b788e90dbe169c2f589270a021e3c2c7861712fe1b3c1e3865c80a725f44c482a1015609aa027c04f12f625b400a896f06be024c47486df0b4e12842f580070cb62564052898912fa249c02984e1087a185c09082c512fa249c2d384e1087a185c4ba86df09e611440a1816d00fe1ecc1598697021d01fe21e86df07421a5c1ea405392de1b7c47485a70bd60402027c97b002a25bc47485a70dbe001c32d896d009e) (q (ReplayFast.packedGroup 6 0x35fc00b84731a5a35b46e383e517a6029c322828d009e01dc2ef8cb70a4a0e7426f851d0dd61f62027c5091706003411b8047120500fe6e3897508ea2fa435185110ec219141468525073a137c28e87d903de2f4c5ee402d804e005c4b7802d12f223bc4ba84e50df61934270895102e615f40ff87d5129e014a016c97b12fe001c188897512de0294013841d131233cc00b80011b3a25e464f8955170234b46848cb7007e32dc684896f000236744ba8955083a1bec3268473081a1c242e5802c807f04a403b8cf30e3a11cc2ef82371b8e25d423a8be90d4614443b08645051a14941ce84df0a3a1f640f78bd317b900b63ca8c9f1b8e25d423a8be917021c7435185111a5a2f4c05382370c8a2f7414681ef0a4a052a013c979005a02944bd8027083a03fa013cafd1702186c013824916221a0435186a50f161d84286897b193e1b2c5c0875b10320a3400b802d03e2178c0468007014a038c08e805b10660c0401f8383129e254446b8989092e1fb46798cb712de00046ce88ef0dbe2e0468489551b8e1a0c2398d2d1ada2f4c004846900aa061c29087d9073a14ac3a9804f04921b7c1888437078e05443f4888f0ca21f54262842d096a0fec10a87790401013e1e080750dda15041a5867903c5009e58886810d461a943c587610a1a25ec64f86cb17021d6c40c828d002e25bc0008d9d11de00b40f885e3011a001c05280e3023a225c02d8833007e25546e38683129e0e0c4a8898919e6009c052897b002e25bc01f8383131233cc4a8894f16221a04352878b0ec21b2c5c0875b103223bc351850d005a07c42f1808d00b620cc071811d12aa371c3418d2d000e23ec4678b97196e327c146896f0002367436f8b81112e342402d81f1162211cc6b68bd3001211a402a81870a421f641ce852b0ea6013c1e4896f0dbe0c440998437111a222c443817b0c9e19443f482190f6205a2027cd7d0782051c03a85e5004619ec3ff8beb01ba13e465483990415009e46e8cb712de1b7c5c08d09162211cc6968d6d17a600242348055030e14843ec839d0a561d4c02783290602220444287e904261fb40d18026809f35f41e085490dda0fb439486c10eda143a01fc02d03e202944bf8311080a25ec08e80e312fe0f1c11c402d805a25ec4b782511b3a013c67989551b8e005c2398d2d182a2f4c68480071ada2fa458886810d4625d423a8511193e2e0c10787610c8a0a3447883cd073a14ac3a986cb17ba08cc65481c91a2634943bd8729012235c41828d211a1e33f41cc880302262bf2016c97b193e25d4016804f19e625546e38be916221a0435184750a221b2c00b84731a5a001c6b686c915fa1a943c587610c8a0a343cb83cd073a3424295875301161f540858b970e360cac5f9803e8117001c6b68cf317d22c4434086a312ea11d42888c9f15fa1a943c587610c8a0a343cb83cd073a11cc684852b0ea625546e38951129e1b2c04588ef0d0625d449f864d02161164029875881172e5c38d832b17e600fa029c21104bd00fe0008d9d193e25d423a8be9162211cc6b68bd3091e257c65481c91a2634943bd8729012235c41828d211a1e33f41cc8c15100500b60298d090556005c003897f0622013c4aa8dc7070602945888d2d182a327c4bd830100b607e41e3808b01ee055c050812f07b60edc1b0866906e2174414f878305f6099401f80ed005a10da045cbe90d021a8c4ba84750a2209bc679847312de2e04000820f1b3a1d8432288f1079a0e7426f81c90a9a2f4c5ee4053800e25fc188838312aa141405282fd009e33cc6e38be916221a04351897508ea144400b84731a5a305402980f7193e09bc4bd830100b60a0c0fc829f1b3a2f4c39c80a70c8a34244788cb70a42052a029c007070625540278cf31b8e2c44340801708e634b44b78b81041e1d84151864511e2327c1e6839d12f600046ce8bd317ba1534684816e809f0e0c052898912f500ae0e281bb07d1005e1c1897d014a26244bd4007802e013c4bd85ef000e0e0c4ac802b12f1011612c88ea8057014c01581d505921d2a015c0cf00a5005e4bc8053000e25f41508592800f25644bc80a912f600ac00b80a5000e08b444c8951129e0e0c0228053009e095404580b7063a104a05bc73311ce057449388470b5a12bc18d84ab10de073423c859f0f3610fc0c6866d0cfa19dc12e86f7032a058a045c08b03e204b40ab40a980a60e0c027897b0bde255400b82a1131202a4135402b92b200ac054897b009e014c00b897d0bde0a841c1895504d500ae029897d12f610744c44017800e25d405e802b002e138405b87d512f102de4ba864d09ca001c37d857d045a2544022884712f2239c399894f016d005e015800712ea02f4029801712f60404067401780562bf44bd895900b60c041168007008a142402786870d4a23ac3b08645014a1b2c58889551b8e11cc49386a317d225d423a8511127e193442380531b3a34b44bc8c9f11ce1ccc44c828d196e0f2447d88f9172e109441281ef0a420e0c4a7898902da33cc12a8ca9073a072400b8cbf0a5a238c67e8d151a4a1dec1c480b709d20f9c0518c15111a21dc10e886f117e169c062410186f21da2067c24912f21d943ea82b3098a09c4063c96905b103165c184fa816f25e435b86b108921082022c84711be23d446e402b92f6) (ReplayFast.packedGroup 6 0x1ce5cb8509173e1bd403e8c9f11de07fc0fd8075011e0c8c3fc8cf3000236746848d7d12aa371c23980071ada2f4c045838d0f82344c1ea853110ea363a02dc4ef09ae1494048839d054a194429581350ea60f043ec88f117a608ec31c8bff0362082202ac97b13ce091c0038009063e0b24007801700020924120858b0e4200b42bb875700fa32dc3468b9712aa02ac6798c9f1b3a1b7c68480591b8e009c2398d2d1ada2e04046807b004e005c3fc800f005a25ec12082470aee002418f82c90dea136c477800104920ca446e80550ca222243f388350b36195426589550fa60ffc4f386e105e2106436f895100b601cc26a407b80f60a9436481cd02fe001411b814903361d9c389818f051a0f343ec83ca80f723bc34186df03fe063422f8119028901ce360839080ab009c00b87f9005a25ec12082470aee003c4aa8009063e0b243e9840307fe279c37082f10dea0004124858b0e4223bc19488dd07921d5c03e868d0d061b7c27081ff0572117c0fd805d0876174c039821f07aa1f0402d400992f6001c00b800f12aa00b412082470aee02ac6798c9f00021a0c6ce86df1a1201640138d2d1ada002434380fb12c63054029858b0c8215e45f5807d011613bc26b80910caa166c040807a801325ec0038017001e25540168241048e15dc0558cf3193e09244a788ef0d0600046ce86df1a1201646be8dc7004e254427084731a5a35b45c0871d011a00243d982c903aa07fc15c818d08be32dc24e811900aa08dc60a80530142136c2a082e50cde156c12e40a18f2a0eac0084009802e1b7c124897b011a2e0438e86a3001e2554003802d0482091c2bb881d015633cc64f800111de1a0c6ce8d0900b2371c2398d2d1ada15e441b83f517a60024053850d00b61e5411b8381051a32dc292839d0a561d4c1c58d130a3a1f6460a88f081231a0c6be89551b8e138423981ff0572120c65b8b970a120d12045cbd30a161a1c67986830002367436f8d091afa25546e384e108e6001c6b68075011e132c1918123196e14440ff82b90a1209bc24180a7172e18e45cf81e711d60f343ec8bdd073a0e345f9852b1a261d4c29880030036225a02dc017129e009c007895111de1b7c341800900aa092427084cb09b6016c091883503fe0ae422f85450876174c1f684b703020d7202dcb810e3a1a8c5e980a70a1a00b4003897b0482091c2bb8017001e25543e984030dea02ac6798c9f13ce092447786830002367436f8d0900b235f46e3802709c211cc6968d6d03ae132c26d812301a232dc0ff82b9043e08dc22f805d09060e045ee843b0ba62e5c146814900b606441e687d9073a01cc1e481b511ba332c438808a811b23bc2da408b8a3a363c2ca4073850208bc14d8127032607ac0bd405b8c9a121202cc979083a00b402c896f080a0c444aa897b078e0c742f78837080e090402d4059883a005c013800f12aa00b44bd83c7080a0c4402c831112aa02e44a7897b000223bc36f8683080a25443d982a9063a002402a805f00e6073c2898765104615dc15b85410282220444388dc80e71384204865103fd0166102883700b2068c0d2864100b6162a02cc017004e003c4aa802d12f60f1c2028311040a20dc2ec841303460694171864105be0bfc02c85ef00b61cea02cc3110cb215e44aa80b9129e25ec00083c711de1b7c270868312a2002402a808b0622255441b83f50a0a19644bd83c70dbe1384099836f0bba0cd42bd832d080e073c02c840903fe166c03985d5032e05ea045c64f043e086c20381cf081207fc35d859b0ca2048c1d4823d093a21f444687c309761dd446e405f911e22441ea405b84361a8419a836c80a71b7c32686c9021d003e016897f12f6050c029841d001d014e4b785ef083a25bc18889550e75003e052805317d625ec4c48cf312f2327c00b80011b3a00b4003897f06221b340a18d09069a35fc2398d2d1ada30543a88dc717a6142c007831d17021c74053850d04de32dc02d80b5010e18e45cb88f1173e0f343ec839d071a137a02dc71d19e611cc2ef82370021003e203800f048e017a029c97b005a001c3668979002e25fc4aa80770bbe2f4c6e3898919e6327c0008d9d1a120d346bf84731a5a35b4029831d170232dc027405392f600b400386cd12f2005c4bf895500ee177c5e98dc7131233cc64f80011b3a050c684834d062235fc2398d2d1ada101c2f78b81196e013e38e80a70d4611d460a8221051d00fe3398675087d00b6013802d002e029420e897512f6193427286fb0afa24fc0b9895109c225e434181ff0faa063441189150c761d0c39687b310ba104c41a86a9129e14a2016c41d014a342464f8979000e25fc1a683111afe00b44ba847517d2005c2398d2d1ada25ec12885ef13123674679804f005a25ec2f7897f007e0f6c05082c8807f25544bd840d12fe009c4ba84e50c9a1bec15f8709005a001c209803f046e2e0c4bc88ef0dbe009c4ba86fb0c9a172c38484e5002e1d2c12e894f12a2154c108813f01a100fe28485cb0f2a262467982511b3a342464f801708e634b465b803e809f04a402982c901420f8c60a850917a6371c35180a70a22191413788f1009e0f3403b839d0bbe137c28e8cb70fb1014e4c48cf312aa25d423a8be90a121a8c288800712fe0c44094802d04a2367464f8979069a))) (q (ReplayFast.packedGroup 6 0x25dc000817a832323bc0574185996e03e209dc6f10275050e20a83bf0309016602c86670285063e37f864d0b92113c39e418983ee094a0a1c143031104a65f489750d5a0ee405880990251062e0be839b0ea61dec29c880900b605040c4c055005314dc01441878d5a0544058809909e9060e4178970830304dc64f417792fa0b140e684b1000a0aec3cf416d92fa05dc0b6417b92e201b4082401b9ada085c1aa801a82f325e4057860682ef208431941758c7e05b20b9c3c5038d03f634480fc800f001c3e5410997d625d45ca896f170205ac2938228800f1b2c00340c397a623b4112401b8ea635b407c801a814325e4061834a80fb33cc0e4868919e625f42fa807d014204220b8c97d0ca618cc49083a8815f25bc23286250bd202ba088c52702c102be088896e815725ec4ba80af0132177c3ca85db0155000e0688b9512e21c6c001402d88ca00b20b7cb1109a22e544b884250007000c36b8574821f211c087411188ca04420b6c6530cca0d020a8c6ad02a204da0b5c4d1172a25c44b78b810922149c2ba416988e60e6a06ec0dd1ad901de11d807682cb1d9c03b416381521d9a0b0c2250b2d057e4b888fb0a3502463bd82910121029e5e980a682b3107c4b8413788c60ee2046c473026d00ee4be8159058a00ea00dc6890bea1dec04288090e2a0234687805b0d5a00a400d8055071e0502042cd6d010a023402d802900aa050405e834d1afa199a0aec315140608c20abc311056d0546058809909d5009e1628631004d02461c48090824f10f409341439b22050a0a5cbd30701049e3a08126828f1f6428e85f504fa14e402d802900aa0504404877b052a34b468789590d5a305c45140918a7e02420a2c809028102a628480a901a102f66cb80bc8287365c23540599b2a01620a0cd95017904fe655877680b7367402d40818c32020209ec6190a5504ee130852a826f09842964133904a2062098c30704b5044e3268112807b1d0401e4123927e048a05bc0b712e504be3d587ec824f049c0e3412d97522eac0ce81a0820305d438d81008253188427d4045808a0342093c5c3076103a607489788007000c5f941238c9a1acc2e0869a823b25fc4b888fb0b7104664ba84dd0d6a1552089c93f0b921be4385410f914a12aa080cbf303c103fe12286dc81f725d40e387410b86028a053c0a700f503b65ca897112de2e04248878481bb0d343a740d18a121dfa067c7670e2502466ce8090818b2bf40c18cbe815302a411b40bd9b3a117205bc6b305a102d6052811c8157028c2e58375102500064ac800081531ba439540a19a1e02bc3564045841e1ba4022409180b63654014845d00a9023629f808b069a35f2042cd710109022e394853a810b1ca46c340819a2614ba03ecd131a4d002e005851080f71a8c286407780161432039c50b0a19016e6e3850280b3371c28340559b8e216a029c2f30706205416b404f84aa25f201ec4090f4500b636f8702804f1fcc29e4017807a2602008c07712e5003e0b58980801307444ba400788d2000e11b875a800300044aa8980800310744bc802d000225bc4bd8003063a0c0416f40038006001c016800f000225bc4bd8c9f04a2367418e85ef182a2e0c38e80fb1a1201646be801712aa371c2398d2d1ada0904320827f0b1615dc03e8cf309de135c0048cb7002208da004cd09196e2f4c0274003805a00044b7897b063a014c0138017001e00b4000896f12f6327c1288d9d063a17bc60a80fb01ee2e0c02c89551b8e11cc696824113ce09fc2bb86e10fa60b8c1ff8403026232dc02a8009046e1c74351808f00ea0c8c5f5851104de33cc003800280ab32dc679808f00ea0c8c341871d0d4630546848d7d12aa371c23980071ada063411b87610a1a09bc02a840307fe25546e3895108e619342f281c5036e1c644a7856f0ae215cc0f4843504062f4c3a6804e80ab2fac001405386020b7a004c6550df61ad44c24003848623c41e6839d00062f4c5ee400397e61f2c001400192f225ec0168009000217bc4b1830105bd000e6b68d090a561d4c6be8cf3000603e400d8d13071e14c2000c00911de005c007868312f600046ce86df1a1201646be89551b8e00b401384e108e634b40038d6d17021c7402982a10f660aa46798055129e23bc36f8951010a01d43fc84cb09b615041728921061220d402d81d50b36215c2c5849d092e0d2c3bc84190d3a24344c6405b89b6132c3fc88ef0d061b7c27081ff0572117c2a2849d0cf212da02ac05500d20a9436486bb0f2a0eac65b8237193e0cca02accf317021c744a788ef0d0600046ce86df1a1235f44aa8dc712a213842398d6d03fe0ae422f8387090632dc08c81cd075605045cb8795046e1cb422789330ece05241a5824310422f4c60a874717ba24c420b88f10452149407c839d0b29014e004897b06020b7a004c8ef002e003c341897b00023674684805912aa371c016802708e634b40038d6d049209044f38247193e15dc0558cf300120ca418f868d0eae23742c582c90dc22e5c65b807d0e421f4c17882e300aa1a1c60a805317d605fc137805b193e2e5c0bf826f17d6001c4aa87d307fe1a1c4778001049223741e48cf31b3a34246be8dc708e635b42848b9f11d61d9c38981e7079a1f641ce80730ca204d443b8d8f0022332c39c826902f1) (q (ReplayFast.packedGroup 6 0x215c2e282e7054a19542fe8b8300be1bfc0ac84990882009c24085570a8e1544172825d045219c433f867d00a618ac15a405f996e1a246798b9502fe09bc11184731a1235b44bd8beb1622134429380cf11e214843ec807d02761dec13e808503a207cc0a8867b17a61e4a00dccb712ee25644bd896d0a6e327c04c8689005e02944c48cf3000e00f45ca817f182a09bc11184731a1234b46b686cb17d6006c2708b1109a2033c47885210fb2061409d85f50ea61dec04281d102a22f4c1ef8afc803732dc4bb895912f625b429b8c9f01321a2401780a5131233cc003803d172a05fc60a826f044611cc6848d2d1ada1b2c5f580fb044625dc4ac897b12da14dc4bc802f000e25d413c87d5014a26246798c9f007a2e540bf8c1504de1a0c23983011a1234b465b88fb031a068429185bf10462e0c1628237019e23c400d8d7d0622017c10987ed034a068c32040fb9622134406788f10a421f640c2813b0bea1d4c3bd808503a205445e983df15f902664bb8007007a2e5460a897904461a0c5f580991622138407d8977044600bc00389750a6e026458884e10dfe25e4341894f12a200f447d806910ae171417382a50caa0bac0ac84990bfa00342ab85470aa2009c172825d045219c40ff86f50dda10141cf40fb834225bc5c180d1029207845e985d6813325b400386cb007a13445f58c150212040457e406585420a9c0d18202807b00044b9402f843a25da003c00703fa25da003c97312f6064c4b68537000e25dc01e80ad131233cc017811f1ada34b460a8c9f04b609bc37c80010c2a25e40328cb70446342434182790eb20a945c1800d0242044c38e8689008e026429087d900fa0204356877b04fa0744042403d805e001c4bb8001036a017437c865b12f201944bd822312da004c3418279007a19c407d8985037607041ee402f8a6e001c4bb8001036a017408f8d6d032634b460a8c9f04b609bc5ca86f90cb632dc4bd822312da057c04b8b110b1a2bf43658301014a018434084d112de2e0c006815519e6011c344821703921f6404681290ea605a43bd81d10109001e29b8973023e00044bb81b50c9a1be44bc806504461a0c0038759012e1632003c97312ee000437c8615044600bc18880070e0a048c109818e800f35b44b981931a5a00bc1888d0917a6089c60a8121046a088c23981fb19e60d543a9838111e22e0c4b78001172a327c65b896d16221b2c0c38c1508ea25b40038afc830f1a240e485f50ef602140e8818715f9047e4bc806511f6211c08f402f92ee00bc4bd411f80da1112032c97b11f6088c3d8806504c20dfc111896d018e25cc033c4c5045d019613284e304461ec449f806712f6172447d896d12f209a405289770df2198c0da8615099a1abc08f82c50a6e253c4c487e90c761ed43af80650d7a12fc246823f03ba1daa134c95912ed0996000897284c325644bb40fb81f625d212bc00112e5033637d84e504ad032e06580cc84bf2bf4038418b9ada0d340c5425b80022e540bf4231869a08c20b8c00112e225dc37f818d0dc9040660a8001172a04044b8416d800225c431f897d000225c44bc816d104e041209ec241000225c44bc896d0cf6194c0bb8170810304f404084730605088e4b6897d0a6e088c4bd825b12b225da12dc0a51311088e386897683e7177c36981f281f71be407d41b5844625c2024c373009105d64b681b512f104160ba897c80eb25e4082896c805b25e403a802c845f25e4138896c80b7016c117425990361e6212bc40d080a134a0a3c537028d02ae0558978809f013c4bc41b183621dc20b9c17312e509563878978824b04944bc4253869625e2064c0c912f109461d48978825f04bc1ad898082af055c489415d82ba25c203fc07f12f1093e20e81f484430b341104189881606220cbc19712f1050e0fb8142849b0fac4b640af815e25e2087c10f12f104260008108848702b43024211842225e2120c54112f108f62a58978810f021c4bc423b8d8625e207bc0f712d908e615685bc846b0e0420b8788846704dc0e84145814a25b202ac4c103a100a626b85390a3a016c2fa80290ef6051402a415392ee1b7c0a942319012050629c805b028208be02a8028845b1dec299809104da0212114c2ad0b7901de5e9897300022e5403b422797a625cc0008b95047501560ee805480b3077402c4221927626020c5c1dd0315006e0ee801a81230774048405b83ba016a042c1dd0109051e0ee8146843b25544c0402b83ba00aa05cc1dd0171056e0ee815a8273077409c401783ba005a007c1dd001d082e0ee84068413077428c420583ba0df2101c1dd05e908060ee881c83ff07743e941fb83ba203a0fcc1dd106d07c60ee858883df077410241eb83ba0fa20f3c1dd09d9078e0ee83ee80131d3400480b2833b136c0ce41dd92aa25da0e8cd0908e616920e2c24b0591011658886cb008906de5ca85ce836b174c1e7849e824f049c03481a18faa06820d8c2ad0f5617620d0c5cd092906763f9883505c9066e40d8412833325c43128031058101962af8064800300044b64111841e25c45ca84910221030e11b85d70aea2f540a480011729001e5c18006800300044bb40599012016203ccb9512e225bc5c08491018500b603c88f30059065e4b7846506f50656463842e832725644bb417b92f2) (ReplayFast.packedGroup 6 0x75403a897280c725e439980bb12e225bc077869908ca066437386db09521c043d0820d0f4a17ec3fb844c809b25ec1808979048a25dc4bf83bd0432239c021828903b2017414b804d095e0d8c46a822a8057006c150897d021e25ca00fc0c102e9006e4bd896d03260a0a00cc65f0525004600089728013015c06d400792e61c344ac8c1500122e040038b11041e1c743b08979007a052c478807b0516327c1e6896f0a6e00445f48d7f11de25b40528d2d01e60b1c00c800112f61ae44b8816b131202bc3e58cf3030a00bc4b7800112e212445ca8b81044634242fa822d03a2097c09b4011962225fc6bf8c15041e1c743b0814b11e2004403d828b062225b40528d2d058e101405c897317a63424679800112f604440718c9f042e0614017802b038617d4334877b066e018a008c31112ea2fac05c8973193e0192003c1f50a6e3054003897f002225d44b986b917d6089c31c88f100122e0438e896f0002110c3778bd30bae1f2c10b81d712e2021c3ca81931a5a0c441a68d7f058e088c05c8d0919e60d540768803027e14742fa809103a20602008c01b000e25fc0c98d2d182a0d346bf800917021c744b782c7003e088c4b6897317a6089c008800112f225ec1278971172a110c05284910292052c20b8d090bda05844788cf3042e32dc1aa80690bea02440f98689193d018e29980388037001c4bf806700de00245c0871d12de196c4ba82370ec203545f480a70e4a0a2c37d81931a5a30541a68d7f03ae088c4b6897317a60044000897b0d721b7c12785d70f2a03b41e987cb1006327c4c4821700c6118c0988cf300361ab40b48091070a10c2037c1a3034a19044bd4067800e25fc0c98d2d182a0c446bf800917021c744b782c70106019c1558239000e25fc188824f03f633cc684834d1afe01ba041c97517d610144b98bd3044e07ac000897b0d7218e41fb8443048e23c467984170bae327c3e583cd039203b4401813703160cdc29b84c9041101be004896f12f223bc64f8c1517021c7416381d7044625cc5e98227002200044bd86b902a613843ca8971172a110c3208513092204940a48cb7046a0e040ea81710e7e08941aa88f1074235b40a34067800e25fc188824f09ca07ec124800912de075c111820503fe07bc110897300220fec000897912f6054c251897111de279c289824305620acc0bc4009801225ca01ccd6d04610026386896d00ce33cc01c800912f61c340c9830112da029401e897f01ce0c44037840501c60e9406f81c303ee19a426180c704e609dc1b0406f9a120b1c004819312da327c60a825b04de00f44bf8b11000213445ca8767029623c41e68355069a35fc69686b901e6088c5f48afd02de1f2c0e485f50ef614cc0a0829103a204dc4018bd307bd019e0c980a512f610744c44039982a1c34004896d193e00f46bf897f162200042688b9512ea2fac06788f1007214dc032cd09182a096c13783cd058e33cc1aa81931a5a000426886b901e6088c1a68bd30bae1f2c0e485f50122074409b88030b6500e60c9806512f50026386853712f200244b98001007225c411184e10c9a25b403388e70e66249c03687d500de1a9c2c081e90106039c065406f92f2088c4b984e1001200044b8806700da1f5401c895912da25ec4c48cf3196e2e540548163129e096c60a8d2d007a35fc4bf8d09058e007c1a6814b11e20a2c290835517a601bc000897100da2e540548475182a075c01082230f960214289818d056601ac39f81cd0c4200b41128b83029102160008b950152305423a87cb0bae2fa4202831112e2088c0a982db12a22e0c006814902ae084c0b0816d0c7e069c09e406f81f2327c2fa80910d1207ca033ccb717a625e44ac8c15007a25fc004897300022e540b180a9029623c407b8311069a35b401c896d12f6262467984751a5a35fc68482c7046a0d543a9814110121dec2fa80f90f96175c5f48069001a019c0c4820103ca327c3a6839480d319340eb82230dbe02dc3ca851d193e1f62033c40500022e54054897103ae007c111896d170600340a481570426058408286530c7e05da01cc0a512d9002629b89750446256401e897f12e61ae45f582270c7201dc60a88f105161014004831103d60004068864b042e25ec0d181a50c820d346968d7f1a120b1c4b681f9002e08e415482c919e6162c01c8355196e03e42fa877b0a6605044048d6d124e039c1808089018e015c064844d01ca02fc3fd81ab013d002601e8beb12b2305429b897317a6089c03b86b90c7223c41458cb707ee33cc4bf834d182a1ae45f5863911e200046968d7f1a120b1c03383f719e60fcc4f883f512fe0d3460a86b917d618e4478897b000225d42028d2d1afe3424163801f044625b419e8337065a13242c580d10bae08d43e5835501f217d404881d101ce0c040448189193e1a24356874d001207b42bb842901c9019e6b6806717d6305407c87cb0bae0342033c5f50ef620240a085330a4205f2003c00712e200044b9405f88e6260a01ec00712e200044b9402f839205f2013cd090101006e06c808c800f001c423897712f600bc47d822312da25cc4bc819306a21f3c22282490f62019c063400792e614dc017897712b225b44bd80a5131230544bc8223000e1a0c1808c9f1a5a253c4a8803d11f6026400d806900de)))) (q (q (ReplayFast.packedGroup 6 0x124c063401584a2094c504892512421c9c2d586cd003215b42cd85d5062613cc31186270efa041c4a8834f106a1a12007c009001e006c1fd800112e225e400a8251003a064c005896d029a0a0a00ec19112dd006e0008971002225fc1de8009080a0c84122800b083625dc043814d029e082c10d8206802b25f4122896d0326124c063401180220074150897d032609144b68493018d0046011801b002225c44bb8973010e0c5c00e82a112fa08a400a800b04a228241c9803a8047006c4b7897312f200444b888ef015d0086052830100a100764b681930505006e0c9896d0016053414140158326002c01a8023004200444b8896f0016046c4b9897912ee1b7c2ea86230c4e0bbc043801b0012003c4be8317006a0914002841b12da08a415482c90b16009400e83fb14122494490802f0602096412982150082023c00a8970808300641c98040805f25f416281cd0b561d0c39682590c8e112425d8309061500860c9828312d900764be82c512f2090412881cd144e209c41082590c8e1d0c18484bb0eba24f4207401b8012003c4be83170016106c4bb833f124e07e4114814d047a25bc04381970476095403f857e80330c0444d40158dfe0052008c00112e5002e005800112e5002e00c841b002225fc190897312f603fc215897712e225e40048405001625f4355801b002225fc190841b12f60e9c07f401b92de02bc11d80870b4e01fc21e861706ee04e40ad836b0cd2196c114821f026a17f446d806a803325dc005897d12e600446bf897f069a35b40c98d2d08e633cc6848c1500ee25ec20d8c9f04de2f4c113832101fe0e9c5c0871d172a25c44b784910e560e0447883cd06aa1d4c29c808700121b344bc814902c207242fa877b00b207cc65b868880230c5c008401592de00640ce8839020500464bd8011048a002c4be841b12ee0f5c4b9897912ee25644b8896d050600540ea82e7004625ba00ac97709c21a0c4b886ff001215b40d0848312de25c418b88fb029a0aa4155896d084e04d400e82e080230914005897d0012001420d897712da02d400a80a50602050c4ac82fb0506031c17883d7033e08044b8898b08ce00444b94015860225b405282450012068c0c9828306b2031a008c0df0042072c02b81150591002e0078009801225c40008972801325cc60a8be900122e544ba8475001601244b68193083625ec12282df028a327c137801112f2096416a8043127e25fc01582a9055608a469689770ace193419083bd1afe006c67984731a121be40198d6d069a0d244b78b81015e12442c6871d0292094c221872d0e4e011c00a86910d960f340e4802f031a2bf42fa875316221dec29c807104660162024c30112f5010e4bd830112f601244bb841b0022006c4b98321077a010c0c9824512da0b7c15582a90691010e122897912de23bc18089750c9a1be44b7858d015a159c4bc812f04b2010a024c973032625dc2b38979003600444bd8245083625b418082df014a08a412c804912ee106c4bd8245002225cc0c9896d12fe25d400489790c9a0c0405282590216172408c85670df2008c0ea81b5023a09e43ea8093032901264b788ef008725d432680af02322302019c9750ace05ea015c321083610ac47780ff029a25ba00dc24d12f500464bd824d12f900260008972800b25ec00483f712fa00444bb896d048a25e4002897312e2021c4b783fb0326106c0528283060208a412c825111de02ba002c00907ee25f44b983f507e60fec18b801112e2106c4bb896d048a25e40c98005074e029414183010496008c17d822905560aa40a683d903aa045c1208349033e03fc18c83c9077e119c4c5897f026a0794341801b00420174267862f0d32059a010c3a50766038200dc9710dfe060c2b6400980360c5c0c980090042008e4b681c5050500861d38263022e012a00ec1a301e1002600d8317002225c44bb819312da0914002896f008600ac141830104520aac1548033008600ac008897112ee03ac00486f911f6035a004c0eb002225bc021802b12e2002447d83148013006c6b681931a5a342400e802301a609346798c1500222e544b78b810e3a110c0b28c9f04de033c47883cd06aa1d4c0588009049a33cc0c98c9f12de25e40088b811a1234b401181f30e3a110c4b88491172a305465b80fc801300243bd85f50a3a32dc3ec4009803635b400e8021112e022c075896d03260a0c1548301008600ac18b801112e225dc02c88fb1afa086420283730f6e07ac09a81b9037a15dc21386ff001100ce4ba86f9006625dc4b889750df223ec06b403392fe0ef410c8373061e0d8c09a82c30d321fe426e826703b200cc0244043849a25f2015c96f00ba00ac008897112ee1bfc02e841b032625b41228005014a0c042af87ed00860f241de897f02ba0062015ccb700222e544b78b810e3a110c0b2876112e212440c9896d1a12091400e80210036225c6b68d2d0046034c0588c1516221b2c180824d0a4e327c0218cf3026609bc1de88f10d8e35f43ec83550a3a1d4c2fa85390ef601640e886ad0189006e00d8229054200ac11e8972805725b420d897b048a25e400d82ab05520044150897d0e660c040528259009a064c0638229000a00ac031401f81ea007a031c1cd12da106c4bc8301048a029412c873312ee239c018806305c2) (q (ReplayFast.packedGroup 5 0x11cc6848d7f193e25ec0c98d2d000e305426b851d0bea00240e886ad0d12095c0db8596802b111433083ba80230c0416f400f8a6e08a44bd819312da178465b897b12f225dc0028007007a25fc006840512ea137426b8c15193e2fa42728b110d02029c1378525060225b405282230f6208a41fe840108e6342439988e71afe064c696824911ba14dc0298afd13120bf40d88543008a33cc178896f17061d8406a8355025a030c30d88f10fb214742fa800903a21ab42cb8688801300140c98d2d0ef602441c4829101ba199c004400d800a00f44bf800d0a6e005a006c53712e6000457e80d1182a003c4788c9f000a089c00a826f079a3424111847319e60d545e98b9512ee25e401e897f00220c4406e8cb70fb235fc4bd81931a5a001c4b6801912e600040688c15001e23c464f8005044e005413783cd1a12088c2398cf306aa2f4c4bb803d12fe004418880dd196e1f646bf897b032634b4003896d001a33cc002897712f200f44bf83111a1235fc64f897b032634b40d180370e22159c334868900fa0dd40f98090801b006c002897300da25dc37c865b182a003c4788c9f044e005413783cd1a12088c2398cf306aa25e401e897f00220c4406e8cb70fb21ccc4bd819312da0074002806d0cb633cc11184731a1225dc4bc803d1afe327c4bd81931a5a001c11482c9047a073c26b851d0bea02440e886ad0d12003414386df005a169c0b983a10e7e114200ec1e303e20cdc19686690b1604d40df819b014600742ec803303a628bc15980e9007e0254009401d8c8206a416981cf056600ca00dc97517d604ac2eb80b30a3a17d404881d10d5a1a2400687cb005a2ffc0ef81ad0356008200cc1ff03ce08a415582a9066e0fcc1fa823d09ae14742fa809103a21ab4344801908ea193403687cb00f2175c1a98be902c213240a4842504122e0c2708127039e1b7c01685a7074213cc39f85da803325ec4bf83110cd225dc0028193000e30544b6897517d604ac26485d70c82162c3e582fb17fe076c1da81b3035e008414e401580e6096c5ea401192f234241118473196e327c60a800f11e21f640088cf3032634b41aa8753002a14dc4b9897b032625b4052804e802b00144bb803d1afe25ec0c98d2d000e0d1c01440118a6e25ec0c9896d014a2622007c22712e60004068814a80171f2c02a40098a7e02f402d400592f625b4002822903260a0a002c973001200444bf84050642002c002841b12ee25b4000897912e2003c0fc81eb05420aac154814d0056196c0d1897d0352162c4b78087015e073c01286df002a0024008897f0642106c00781f9054225f4122896d0326) (ReplayFast.packedGroup 4 0xc04030800319e61f2c344807d0d5a0022007c0d1008a183c391400b8a6e002c4bb800512f200f44bf800d080a25d437c840d04461ccc473897b032625b4052830100c2003c4b989270c9a16c408c806d00fe073404d87d50daa024c04b84610b6e004c4a8869280130744004400f92f20274018824904b1002e60a8c9f000a25dc4bc803d12fe00342028be90446004400a8509014e09bc4278951129e14dc42881c70faa003c65b89750df210342398d090e66239c6bf897b032634b4003896d014a0c040308cf312e6000423a864d009e08ec2d880a1172a034427884d706a620843b380d5003e149447881cd06aa1f6436a851d069e17d45c180090186002a00ac537000a088c4bb8979007a25fc006840512ea103433186f909c6043439988e712f6064c4b680a5060201844b98001124e13c400f807e8023003c002897911ce23744bd896d12ee00140c9803d12fe00342028249018e00cc4b9400f800a25dc4bc803d12fe00342028975081a088c3d8800f002a001411187b10a6e08a465b803d12fe00342028be907fa10042398d09193e25ec0c98c1512da235c21e8509014e09bc00889e7014a0bf403081b119e60bc413a896f170604b411b80c30ec2035447883cd0fb20d5400b804f12e5005e5c18cb7000a25dc4bc803d0446))) (q (ReplayFast.packedGroup 3 0xe43bd81690ace02ac3564007800600144bb803d12fe25cc0008cb7182a327c03b826f000e25ec36680b30a4a089c5e983111ada35fc0c98d2d044634242398537017233cc1aa875300721dec2fa851d0fb223c41c080d08007000c4b8800112e5000e0028977007a25fc006840512ea000c3268972800714dc002800b11ee23fc65b897712f200f44bf800d080a25d437c8be9081a3424111873311ce327c4bd8007182a25b44a788d115fa1424053826f001e25cc3b080d5000211d42d8811911e2135c3ec85210102000c06682110bf2208425740039a12001401e8d7f193e25ec0c98d2d044630544b68b110d96) (q (ReplayFast.packedGroup 2 0x412d864d12e22e5413780d102c6191447883cd0fb20f0c05580270ea600e43bd805f01b21a245e985c6801325dc002819312da25ec180853700c233cc588800712ea32dc01e897f00060c446b68d7f193e34b41118c1512e62f4c11380010c9a19144b884d111e21be411a85c70fb21a240e4808d0ea6) (ReplayFast.packedGroup 1 0x12ee1c344bb8005032634b41118c15193e00f44bf8d7f000635b41888cb7000e25d400486fb12e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000804000000004001000000000000020084010000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000804000000004001000000000000020084010000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000804000000004001000000000000020084010000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 76, 86, 91, 101, 156, 170, 206, 215, 235, 251] 0x800080000804000000004001000000000000020084010000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
