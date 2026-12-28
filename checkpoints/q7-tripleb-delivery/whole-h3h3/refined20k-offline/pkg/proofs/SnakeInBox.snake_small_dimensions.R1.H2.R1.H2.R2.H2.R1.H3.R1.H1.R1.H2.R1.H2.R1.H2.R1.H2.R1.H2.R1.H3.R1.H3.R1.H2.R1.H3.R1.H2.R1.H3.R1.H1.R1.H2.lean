import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b9)) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c29843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21642b819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x2022043f861) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd618c2582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe1642b847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x79072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e324638c3)) (.fork (leaf 0xce19431843) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e27c4780f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b45588d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1d432835) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43584d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0xd219431845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c456831)) (.fork (leaf 0x1aa15429845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32835) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xc21742a81d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1941a825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5589b)) (.fork (leaf 0xbe15c29847) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ce38c63867)) (.fork (leaf 0x106a0b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12620c09803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c61847)) (.fork (leaf 0xe61ac33863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10616f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16a2cc4a835)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea39452865)) (.fork (leaf 0xf21dc33857) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842f821) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21642b855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61bc35863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x16629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x63e)) (leaf 0x1622bc48831)) (.fork (leaf 0xea1742a853) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a23344684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644a889) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21642a819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba13425845) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1642b847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3a473867)) (.fork (leaf 0xee19c2b837) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e234466891)) (.fork (leaf 0x1d21c434867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619431823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(finish h)⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x10f1b3)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1bc33827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1b62744d81b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15626c45883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43284d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d85d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c69893)) (.fork (leaf 0xf61b435863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227448821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e334658c3)) (.fork (leaf 0xea1b434865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc39853) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa1742c855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d432855) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce1a433827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ae15c29817) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021e42c839) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a432849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a232463889)) (.fork (leaf 0xe619c31843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c434831) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc588af) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2d44a835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c66891)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842c821) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45582b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21642b819) (leaf 0x120890))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3783f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0xf61bc3582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bd)) (leaf 0x1822c457831)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d439855) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b21642b819) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239464869)) (.fork (leaf 0x2022043c861) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa213425845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ae17c2c857) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc33837) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x610a212422843084)) (.fork (leaf 0x13a2544681d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec59893)) (.fork (leaf 0x1aa1742a845) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xea1942a835) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12a824))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678af)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac2682d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a452889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0xf61bc3686b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1a432863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e29c4782f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3945686d)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ae15c29847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021e434859) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619c31823) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224446889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c437851) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc5388f) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2d452895)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21dc2b837) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5702e)) (.fork (leaf 0x17627c4d81b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842e851) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e27c4888f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3182b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1d436865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10f195) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1622b454831)) (.fork (leaf 0xea15429845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1d439835) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xd219c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b21642a849) (leaf 0xce595242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10e1d1)) (.fork (leaf 0xf21a433829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2844f81f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39857) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x87)) (.fork (leaf 0x1b627c4d893) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x114a27)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xda1942682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba15426845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21642b855) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xf61b43584b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844e821) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0x12789e))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc31853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xb215422815) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394718c5)) (.fork (leaf 0xf21d42a835) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x110a1f)) (.fork (leaf 0x1762744d893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19631461883)) (.fork (leaf 0xfa1742681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc738af)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x131832))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xda1ac1682b)) (.fork (leaf 0x10d1a7) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469853)) (.fork (leaf 0x1d21e434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13625449883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2c45782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea2d452835)) (.fork (leaf 0xb215c29847) (leaf 0xba56d236))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xee1cc33857) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca33462845)) (.fork (leaf 0xd619c32863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642b849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x2022043f87d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61ac3184b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x115197) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bb)) (leaf 0x1822c457891)) (.fork (leaf 0xe615c29813) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x202384688a1)) (.fork (leaf 0xf21d439865) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da374688cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21e42c857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043f841) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61ac2582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45a899)) (.fork (leaf 0xee17c2c857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433865) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d895) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0xce19431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45582d) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1aa1642a815) (leaf 0x11a804))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d42a835) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1bc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a453889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1b435863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0xd219431825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc31853) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2fc578a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c456891)) (.fork (leaf 0xea15429815) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13e2744d893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161bf)) (.fork (leaf 0xc21742681d) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3946686d)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b435865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e43a839) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c31843) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c437869) (leaf 0x134838))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea2d459835)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21dc33837) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842e859) (leaf 0x124818))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2744680d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc35867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xb215c2a819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3184b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1541a815)) (.fork (leaf 0x16629c51883) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1a432825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39853) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1742a853) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346284d)) (.fork (leaf 0xd219c31847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xee1642b817) (leaf 0x11d88a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c63867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21a433849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4d897) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1c61ac32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722d459835)) (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc39867) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce19c23827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7)) (.fork (leaf 0x17627c4d893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x20230440841)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d83d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb212422809) (leaf 0x420740c815)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762d459893)) (.fork (leaf 0xea1642a845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf21d432835) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1bc33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d81b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x10f1ed)) (.fork (leaf 0x15226444809) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ae17c2b847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee39c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432829) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x15222414809)) (.fork (leaf 0x14227c4c821) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d232463889)) (.fork (leaf 0xe619c31823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea2f45a835)) (.fork (leaf 0xbe1642b853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc39837) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c66851)) (.fork (leaf 0xe21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x72064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15e27c4788b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc558a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b21842c857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a473869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac2582b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x114197) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bf)) (leaf 0x1e22c457891)) (.fork (leaf 0xb215429845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d439835) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722644a889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21642a849) (leaf 0x121892))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x20220438841) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x130830))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d454839)) (.fork (leaf 0xb215c23817) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619431843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e634c59873)) (.fork (leaf 0x11518f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x1aa1742a815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5)) (.fork (leaf 0x1762744d81b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe15c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c6786f)) (.fork (leaf 0x13623c45883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b899)) (.fork (leaf 0x1da1b43584d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1b43582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19431825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c456831)) (.fork (leaf 0xba1642a815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c6584f)) (.fork (leaf 0xd219c23827) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e4748d9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021e434839) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21c434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61ac33863) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c434851) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c45788f) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842c851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4888f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646a859)) (.fork (leaf 0xe21bc3582f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b45588b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642b849) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3785f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61bc3584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1662ac51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1b432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822c456891)) (.fork (leaf 0xaa14c22815) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1161f7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a84d) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b235c63857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b452825) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ae1642b817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf61cc35863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4e01c)) (.fork (leaf 0x17627c4d88b) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1762bc568ab) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235462895)) (.fork (leaf 0xf61b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b63346588b)) (.fork (leaf 0xd219422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61dc39863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1da394568a5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d432855) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b62744d893) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1131a7) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762cc5583b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ce31c53867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16625449883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61d439853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1642b853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc33837) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7506a)) (.fork (leaf 0x1422744d895) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c32863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3746d89b)) (.fork (leaf 0xde1ac3384f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1b21642b849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c54869)) (.fork (leaf 0x2022043f879) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846c8d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394668c5)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1faa1a2c47308de07ea10ac21516690cee0048aa116062c9219aca13142a07e2199c939126607f2196cb0716810cae268863f0bed0c9e4cd8326865327444e58b4c864f267c0fe432586fa07da190c63f014209f218fc797142a1dea18ecb350fea2fcc3f7431b8de21bb45978101063304a409581fa862f2ea441f43158bee0c4e201830d880207da184c287172e0a0a183c18b0142193413e430587fe0ff40fb430387ae0f740fd43019ff2402212ec25d1c710bfe12e8e3685fb097471a42f784ba38ca17ac25d1c61087610e8d4e85e708746a642f1843a352a16dc21d1a910b6610e8d46831b06346a042d7831a34fa16ac18d1a790b4e0c68d3a85a3063469c42318462348a167c2311a410b361188d1e859708c468e42c98462346a163c00b1a250b161388cbc858709c465d42c184e232e215fc271196d0af60e28c9a84af095c64542bb84ae322212dc25b18f909d612d8c7a847731b413a823b18bd0ae613a8c5a856f2cc405384a702350ad61bc858e85672cd43fa8be10fe50aa63ca87f284f71fdc3c387cc84f3047c59842739c9a235c727425d9c5a0004717421184222cd202ecb31023601740904255810a01f2124c3af00ce0eda120cc93192a1bba118cd17040634620c6cd351a6e062e0c58799031a2cf20c5c18b166908b66928b8f1a4d08766a182071a89084e3938b368227340c6808cd5170e335a083cceb020e33b2005c00b19fa33ac67681c7001609141388cfd022632b465e8ccd001609c40e28cfd022633fc6718ce519aa335c6648cbb04f232aa0e3cb851981044e6768ceb19462de4652400b84f6044c1388cbf048a32c412e8ca104ae32440e3821d045a08c412082130016401c8028c208017002c6174213842630f2120c249188d08c61208c54845b08c4632421d843a31d20e3c2551905044e1388245038a095c12d8cd119a6330465e8cad195e328c6528c9d191631f4089823b045a317462f8c59189a071c625411398da319c634811304e509ee1388245038a339c6748cd519ae09dc6668cbd195e09e664d8c9316e2325213bccd719aa2e04660427584ea31240ff8c4a84eb08b462642738e9e2cc2138ccb3040a32d2122c1c504ba327a0e2c27104e6091411d822d18de31c46348c5d18be316462681c5189509ce12d8c7e84e3095c646425d84ba096c12a8c8084bb095c647425b98ee000c63c4257990a08046434255843a0914639421d846208746314231848208c46294241849209046224249849209548029003183d09560058c2c8493084c61d4245843a08ec630421d846208746284231848208c46214241848209148019001183909160058c2a8483084c61c423b843a08b4627421d846208746204231846208ec8008fff183508ee0058c288463084c61b422d843a30fc11682311ffa3fec60b423180163092116c2131865087610e822d1ffe3ff460c422d8016309a10ecc3504272cac618400b964e308a004c00917ae002a107c00917aa002a106c00917a6002a105c00917a2002a104c0091792002a003c0091756002a002c00516ba001a103c00516b6001a102c00516b2001a001c00516ae001a000c00116aa000a101c00116a6000a100c00116a2000a0ffc001169e000a0fecb2d16522d220fdcb2b164e2d1a0fccb29165a2d120fbcb2716562d0a0f9cb150015079e588800a83cb228400141e1913a000a0efc89b000507763d0800683af1c3c00341d18e12001a0e7c707000d07263688006838f1a8c00141c58d42000a0e0c0070d3e00120ddc0070d3a00120dcc0070d3600120dbc0070d2e00120d9c0070d2a00120d5c0030d2600020d3c0030d2200020d2c0030d1e00020d1c0030d1a00020d0c0030d1600020cfc0090d0e002a0cec0090d0a002a0cdc6790011066633b8008832f19ac00441958cd200220c9c6590011064632b8008831f1954004417f8ca600220bbc5d9001105ce2eb800882b7175400441598ba600220abc4b300110556257800882a70dcc002415186e200120a7c36f000905061b68004827f0dac002413d86d20012093c367000904661b2800482070d8c00240f186c20012076c32d0001039e194800081cb0c7c00440e1863a002206fc31b0011036e18b800881b30c5400440d786260022069c1a5000903460d18004819f068400240cd833e0012065c19d000903260cd8004818b066400240bd832e001205dc195000902e60c98004816f056400040b582aa0002059c153000102c605e8004815f02ec00240ad81720012055c0b70009025605a8004812702cc002408d8162001203dc0af000901e6055800480ef01ec000407580f20002039c075000101be039800080db01bc002406b80da0012034c06b0009019e034800480cb019c002406380ca0012030c0630009017e030800480bb017c002405780ba0012019c033000100c60188000805f00bc000402d805a0002013c027000100960128000804700140118006804300140108006803f001400f8006803b001400e80068037001400d80068033001400c8006802f000400b8002802b000400a8002802700040098002802300040088002801f00040078002801b00040068002805300a4026cb2f00571c9459b40299672125c59c83431672023c0148625178200aa014cb39011e1894014402b885e2ce2014c42d1671) (q (ReplayFast.packedGroup 6 0x1e00383228b1f163c59f462d8f962cca315c7c51665188e3e68b328c3b1f1c5994617841e2c82004c0091649184e5648b408bf3219459b45ed95a62d022a5cacf168115165658b40823b0474598411b82362cc2166c5f916810b06004867a84b715142a58b4a838f0b340e38d0b1a1a340c68081130582071c68581131a02340c686875519da33c466d825b04263302160cb2f02622cc46758cf119b6096c39b8cc0838f17b41608ced19d6071c1608ceb0c2e17b4309825b19ba330c15f80a904820aec13a85cb0572315c5b18c588c2f0b0467585ed165e335c66d861304b5071e66a8cdb038e096a309c0c7198107ae0f58b3287030e041c181f68c0b361c3ff8d888bfb166c59f45fb899207da090c12116610aa659a87f7055117de03581fa8b97172c63542c1858233d221ac4351f9917be21a8fca8bdb0b0467b42418482325a054c0a9194d1796021806d0761138e147828d03f60cfc27183b68bc7029c185827c8bbb09a45c8826c87bf3a7c1ef8ea08bb33bc44d08ef2827b0ebc09e83b08baf384c1168e108bab378c6df8dc68ba73a7c49d8ea08ba326bc5a645cf965e03e45be80f68b872a9c2e18b3c8b9b0d7429b4585876e2d841d9405b80b61b04598421984322cd2298c58d17761612188c3430c4a13fa163c99d13322d32161c33f0a7e140a15ec6ed0de209de597810116c203f2138c3430c1e13fa122c0a70c9209f2118c28b050908b659b822d0622222c59a422d911a2cc210ec5f7168107160ba8486831b13142cd84fe824b14c459e410792b6255c0fc4105966209e45bb812481ab11c42368b4a801708b42e6821d031a095c699823105860af400581c5048a09c46898d011a2a330413b81051982340c6808c93192a035439f8b2e820b326c65781071982340c6808ca3194a04143a58b30820f32f46558cbb199e338c0838cf8857b0af466482c70226337a161c2c702260b0c6718cfb001634522e6c1bf1ab908b66b88d6f0b9a357c1168d608b9b095c69782d705e60b3e0df8d5a84af0b3c2e682c119f6095c1618ce48b9b34441608cf519d633b46878d0317123402160c25719c2337c13b825b8476331212bc23b057a332a11dc2c10b9a173c12b825b0b9608ea2e7c241193117360548ca88b97172c5988c670d8231a22e5cc6700b631a22ddce1f000e38822dcce5b000a39722d8ce6911ea39aa2d4c5a916623cb42558f2a8b533cac4fa8f2c88fb3e7423e8f9e886b10d47e486131f8d10d621a8b408b4f3fa41078fea858b3fc40048ff285870af466782c50152091465642bd8586169c12082bc8b4f02a46554241992609045978091192906fe6a881bf1aa22cdc3dc8d52837f2ccc6a981bf167d09ce7278273167a0d7c726459f897a0d9210acb350446013c10a40a9994602a465245819d323ab4757857d9d3e3a847498bbf1d1515c60fe856b840a07ea2b4c93d0ad1155e7c085571f0515a64a081fc8ac725f4606898483bb2cd423b81dd0fdd153e1f983e903f5152632484af0a57129404f81fa895f0604257451f9de23bcc4db451d96822b246068ad0856b2cfc2df82b48a3717f45a0451188be0464232450d8f922cca271c28b051a0a440fd83e509c62d2a124c3b70492141c27f81510a19143e5718a0715a5143606681fa8a1716542d08b4a89eb21b44358871165e2ccc02280fa89e32d2c17c828b050513b659f85a5036a161a274c28d02d609b2273c045166513960c3827c89c716541f383b680b71b0c02d8b3489c3167426384fe89af14fc2a081fa8973137c26e81f6896f22ec4e7895915c625fa25ac98318022612259c303076112c630784c50c0112be1468284894b09f414180bd09470a3c0fd449f90e621dc59784970933023c07c4495954a11da247cf8114ee3e0a246c32708c2122e4d989b903f9121e1338b6d04d511f62cf8b3e870f05b41c344778fd62cd222ec54102da140a22bc54102da1412228c537172a14c21e4c3f70791113e4f289ed169911361aa847f08c1112e32086008547374c1518dd486df25b41b74445960e084459e444391da07e221bcfcf0c9e3f4221acfc71f922baa214c5bf085110ce38b8b36886336346d0442f9ba60a4c6ea442d8f5a0d22214c35d07a9048e0918b3086eb13141ba44278aba2d2a20ec7b508371e0c3bd44178f2e2982206c585167d102e7d8820b1f65102677884751de5101e7c08f8314fa29fc0fe440596620c2c09243fd824a2cc21fdc3f70bf5047e5988b75023d0f8e7618ed887c33ce41048f3a87a33f4c1e843d389a217da1d3c3a71fb90f461d38fda879b29c45378b4c86c71eb43cb8362879712fc1e043c98c1e17ea1e3c6150bf90f1640c877a87832d0431f8374877b1ebc44187f90fe50eee3fc87fd16990eae7c085431f050ea64978be112590e9e7eb820d1fb10e86412882303f10e7e47583708437086c59a439d926a24dc5a6439b91ae2cf21cacaff160a2d321c6c8cd12490e1e2818bb10a090dd61ba8b408533374c14c8dd486f70dc45a043758c2217fa1b9c533176e14d21b8c96313ce27221b7c96b03f10db6106865a86d717ec5a043698e4a2cba1b3c37b06ee07da1b2c4ff0a0e033429f81fa84232cd40c485c104210c961bf832486c7080c40f87810ef50d865a0881f06b32ba4565434b82fa0a1a1a4cb350f2e) (ReplayFast.packedGroup 6 0x13640fb421f843e088c0fd4705868616b41d7445188a22cf2381cb3305c605940f547018076072c31946ff941e28440fc46fd941e1bee466865a8df327544e789d3165e169402283b08def3bfc78084091dca3b1c76846f5939e25fa379cb370f5e21ac2fc46f18e762cda15ac59b167e12f415a4631967a14f431885368dd32cbc0808b6f0c691b9e2cd83790b151b9659e8649030e14b2371cf5d1eed1b867ae8f7085e33d3479082f08dbf3bdc78546dd85ea3b9a354cecd1dcd1a767668ee08d373a9475d469984e63a3a34bce7b1d1d16ee73d8e948b6316ec2d846959bb237ba349cdd91be91a4623e8dc28d1f36bc6e1468d9b5e372216cc2d91b4106fe0df8d7e8d1735946bf4689837e35e2343cd651af11a162d4869d1ee516a62d486850d363d3a2d4c5a91ebd1a1634182f10d323c8a341c5d70d2e3c322ebc5b90d2a3be22dcc2f50d263b8a17ac2f50d223b3a17ac2cb0d1e3af2165c2b90bae3a9a15cc2730b723a42139c27305720b2c17a8e4284e709cc73e42b98b4e0ae43468e068b4f15c43458df08ae313c43448dda89e311f43438dc488fb11f43428db088fb0b643418da2886b183430384f085b30b4416c8d8e85a306fc1688d7a84ab0804009830504a906fe16481bf1acd00d6007800d03fe01541b3803487d30fcc49f894707d215c21e2c7bb1416080c3cb8785078910761018a1110461072107c87d041e276c54b8af7164108ee11d86a8848308ec67882410b4e3422164c23b059211f4679440b881610d2350c6a108691a9620586a48db71a8435246d99efe3e3a36bcf7d1f1d1b567bf8f8c8da73df47c646d19eaa3daa367cf551ed11b3678b82fc8d973bbc78246c99dda3c12363ceef1e051b167768f028d873b0c76d46c19d363ac235ece9d1d611aee74e8eb28d6f0b6c743425d9bf6097235acdfd04b91ace6e78de48d6337446f346ad9b5236ea005c00b1b351aae0058d988d5333c4164423b8d5208ec66346a999863372162cfe105890bce7ef82c485af3f847f242cf9fbe3f920e3c1c71b0509d60e38d808017071c0058d8484af09d46b441c78d520b3c17982d7038e095c69846a984ea35b2353c2751ad50b167f182c4874f3f541d344359f8a10d2352cfc3086917be7e085ee8d473efc2f7440b9f36102a350cf990815172e7cb85ca8d3f3e542e542ff9f260bfa34ecf5b0b531a6c7a542fd9e520bf217bcf2705ed0f8679283e10b523cca1f0c3e11e811a6e34c869b1e3e16a4797469b87c23cf234ccf090d2f3bd434acedf0d273b2c348ceb90d1f3a8c2ebce8d0b7309cc73c42db9c960b6a16ace4905a90b4e72282d28b633904165427385ea16c42dc8e3f04e639422dcc5b91cbd16c62d88e6c84bb383c12e42bf9c1a0afa15dce09057516ee70282b885eb1a3417a85bb1c06175c70a45bb8b76388a346cded0d17375c344cdc10d0f36b4342cd9f0d07362c16ccd7705a306fc6b142c99a0e09020dfc5a7037e0b641688d291a0a0b220dfc1bf1aa9169e677847d99863362054cc5901510c0662b80a8858b0c0416285a71fdd0b161628ff686030c0423e85a71fd911f61628ff48817102c7d7847d1f49102e2058fb88b97172c7d6847d1f45172e2058fb685ff0bfc7d5847d1f410bfe2058fb485fb0bf42d48f3685fb0f847a242f785ee16a479a42f787c23d0a178c2f10b523cc2178c3e11e7d0b6e16d82f104e63962178c5b91ccd0b6e2d88e7485ab0b5416d82731cad0b6e2dc8e6485ab16c473942d385a60b541398e5485ab16e473142d38b6239c2165c2cb05a609cc72942d38b723982165c5b11cdd097612e82cb0bae3872165c5bb1c550afe17f82bf0bae386a15fc5bb1c510aee17e82bb0bae386215dc5bb1c4d0ae617b82b90bae385a15cc5bb1c4909d613a82f1038e34b416a4275837e3562120c24105b60b4c1658d2a848306fc6ab40a9857e02a412082bb04ea0ae42e546818d66011c597467f9f4e170c7d4467d94221e1440f832289573c7478d89d481f727d42558b3081f32cbc02280fb01f20eb45b5854e862b2d0431e83148cf72d042e8c6410629057610181c30306057228fcef11de6147c2e84679800223c446788a680fb0804041807c8cef1ccc59b45cd967a18f42e646758406130c0b3815c8cdf080406080a100f912560298b350d861252176c20f05da19ba1e4c3c91681106e101841a870f15041c3450f8a1e2d02197c00106721304197442d885a2cd213dc27b166519ce5a08ae5141e2b2a18fc203063d0cae1958b408a6314c459f467188ca2edc233466d815601e4231466b88d22ddc231466997da272208fc11f02450d8e50a8362877b0ef459a40bf840a02fa333c7ef166917fe2ff8b408a5b14b459e46658fe22cd2331c7f31669197e3e78b328cb70004453420b84162ad232cca6b1679195e5328b3c8cab083c33740fd81fa2cba19dc9ed0675194e000832e8413082450246518406057225dc2090975191610387aa8c87080403e40f781ee2cba080c101165d18e607c8b2e8c6b03ec59740ff81fe2cba319c1ff0069085e10b8b348a5f14bc59e45378a6e2cf229ac535167914ce2998b3c8bb7082c2ed41ed83da2cca038c00300e107a60f48b3283df07bc59941f183e22cca2c6c58d167d161e2c38b3e8b17162c59f45898b122cfa191c2030ef5))) (q (q (ReplayFast.packedGroup 6 0x32406d834500be041244fc2f9166e086408287af0bf221dc0b0889f0dd1228623684710a15227e02b8344913b226c0728840913708b410c8887112e2cc2118c81d04620a2c06b826890f702cc44d82dd16662cdc40e8179068a165443d83689137099c13280df0b2a0352032c7250e7a019244cc17906890b762cb816501aa0b74145826e912f029c13e48958e4a1cf4245810090f703540a48b370e4a1cf43998b3101aa21ec59b80570dd2037c06b86410506224e05388918e662cc243dc105045a0bec43d488f811e0132446c15f0689222e5038885960e2b52245c7250e66122c597487f82ea07ba43dc6f3166921e60bd81b50ca121c639d836e8e6f218402e851103f5031e0638737166121967458ea91d56174c73b869690c72cc4090811f0136014426b4861966204a404e8120847f18e40498634846f361c6c48237047e07ea42fc4a710b7029c22f48578686166c1d7485383d603240f6485184ca032c134484b825a04bc5a5470f87ea0d6c387484982a607ea423c59b0621211629f833f09f9210e08982c90f9233aa3dbc6110f6d21061168284876b0eb45dd83b4907b047c3f3883593aa1f0607d89c88f57081c0fe467f8dfe1c6a255c7c1130102a605487aa829b02a4255867f1d5e3b04754814c8ecb02a43b246a181521a82342c4ab0cfe01243b783010d091b3625586cc85e319fc25582f085ff02a417f45a9860219fc25580490ede16a47bb43e189560f82353c3010d4d16c63b785b084e70c043b7804904e63a52169c76f05a515c618080490ae237d216ac76f05a91ade3b786b684eb0c0413a42578602095a0dfc049060206fa0e3c301038d0bd6024876f06020bd477042b986021dbc02482b88d330124180876f0d311a4618080490d2113c6180804909e116e6024876f060216e2165c04906021dbc1658eba8d13012418086888b4f0c0402485a6905b012418085711bdd0b66180804905b10b46180804905a10b2618080490591044e1808049022511f6180804908fa3722356c00b0d591b76180876f00921b7236dc0a90db5102e054840a8d4b02a435245cb8152172a34fc0a90d3d1b4633f86d08d9f19fc36742f789560bda17ec4ab1e320bf2415c67f1ea120a633f8f528b272d2c3b185930a09209e597812b007e040240bc1870ca1204e1ad845e902312f459e480f885e3782406c84b108e07f21cdc7eb09762d2a1afc35f0735202e07f8b5f01f91dee467877a900b26045fe89828a1b2ccc32f8bef0a191ff674f83e91d411f0e4e987c28ff308b418447f588f212045a547559a061d5468047f380920c04168843105b218146ba47f18b0e2f342c447ef8fd60ec23f6c2e30c711fae1ec83db16951fa6047809112fd1f9e597863516da03fa3f2cb3f0b4a06bc2c5426d81120a3c13647e382e21f8a24ccb2f008a125c24c47a58c4a1e923f1c0450b5a07d23f0c0a91ef61ea436c86a50d3e1f7e1d386a307a21f723edca770aa62cf2355c873011e2cba005c3010d561f7c6b986810fb6002a3efc27500151a061138d5e8cff2cfc7a384cb1e910c0669281751a4d02a633f8b3e809301240548681060101265998301009202a23eecfe705891f6e12b81c68fb318146b047d7967a0d742df852c8f9f2ccc01c859d0f9b05c40f54333950e2a140fe41dd9256077419947cb86aa11bc33547c99a0604c468047c780aa1f1601c86328f871bb44bf47c197c6261a3dec03d0c651ee626b8372813302643b8414d9d7e3b5c774814c8f6f18fc300478796661fdc3c3827b17ba197a042c0850cdd1ece2c98b4a8f631fdc0fe47ab9ef61b643b287a99f123e2c1d58f6d1ee91e9e454865a8f4b023c3cc461f9eea3e12117cd87045e3622120c6051aea1a1a11dc61f0ca9044e11d811304811e8e73f8e928f43361c4068d888f3f3e045438f8280c703f40318638844f361c1138d888f3b3bc42428ef28f373d847ba479982e209923c7c6110c011e2e09185110631122e0958b3083af3bc42458ef2839f075c0e789828efb05c428241d1930e07444bf477b915a196a3bcc09b017d1d8e29e87628eef22ec51f476b8efa0c8a0a6c6cb0dee1b3478986cf05ee1daa0a3cd031a02051c0a681fa8eeb0c8c0fc47739dd23bfa3b8c07f0c851dbe71d83471c791db60ac8b4a8ed71b4c7a987651eca1da67bc8f888ecb1b6c34f83a70d460b3c1e882f28ec714ec5a547619b66371a3afc8fd07511d7637589888eb722ec57c897e8eb319240c485e28eaf1bac38f4753928a250c5a64751815a025407f474f8b4a01141d7474d85022e4c141474b86be264c22f46278c1e189a3a4cb410c8208723a3cb330b4a05c43a381bd03d51d1e59985a502e20ce43a081ea8e871ef43dd81f88bf717ec59a87bf0b0d1d060da81f68e7f22ac460865a8e6b2cd454f87fd0ccd130e3db87b503f1130626184c103ed1cc60b281850ca11cb60b281a90ca11ca61d88baf07691c9e147809f05011c8e0c582808e431ed420d471f91761bd238eca09141607e238dc8af0cb51c46456867880d32824388406580ca01a407f471594e629d40fe4713915e19e2377c6ef165d189e31385448e2322c433c45fb8b0e2e842c744c7898e17ea24ccb2f05c61262387c3370ca51c361ad8652878f0f1c5a0470b965e0b8c04186388e1300f4382470789b6) (ReplayFast.packedGroup 6 0x4845b483fc91af01e403d826891a72cbc044827691a33bec465c82b1e1e0f82464c0210032128c04d874c88b3116476e40ad815602c41344093812602b413447b18ff61ec23bcc021003e00642518778826f008400f8d031a02051c09b8b2f0eaa2cc2463caf30c2d0fc674f83f11d410fb675083ed1d3d1d9e74f8bbf1d411b7e36f82f088a7114c76e444391de110a166cb41059a2f142ff413182621d9c597480b90162cba461c763028a052c26b48bf84ca025413548bd9b8e3772421cb2f19ae210a3e1cbe906e1088e01f822303e90a8e57487c285330a8c14c8b4a8ef30c643bc44a3851a128a45bc6150c0122ce29681270a6922ae4b0896503f122a62cd833f06fe167e01d83ae823b2cdc08e43418c4a0d042cf425b825a04bc12d83188f6716643d9489d81d603bc09e8318911b0fdc32084b0910b134c386487181f627bc02e486f8c921392422c16503e9109e7c08f830aae109a406cdd3101a375211ec335110908ae2cd815481ef166c115406780ce01ac07b4239847208f45a5476d8146190a39ec0c1018607da2a1c5430abe2cf40fd8a7d11191bbe2498b4a8bcb04f42f281fa8cb320a47b24657966606d40b045f190de2a3430b4551811e12da138cb3d0b8214b20f2c55114ee2cf2031cb3700c60da20cfc73b023b1ce40fc40c9811e024437a40b782362df408e406382d22cdc39d806304062cdc2f085f10bd603240e180b7036a15bc2bc8b3516661efc39c8ac50cee2cc45618ab903f20cd437f81e5167a14d413888450a820c6426b867716620b7459b873d0e4a1bcc2fc889d0122067a064c0630be22cdc39c8335102e2cf2031c06304062cdc2f085eb0be621c4399873b0e722cc40fc80c90a2723c432d88cd11a219aa064c73b04061ce40fc88b1019113ae2328bb308c5138e59e865917e6195a259c0a708c9111e028811e812302443774161966616940b044418bc62cd2115c7290082138a0f0c81d15d22b520c9c00308fe07ea0b0c04503d505561bc84b280c725641018b370bc21cec39c81f900c60cd40aa4157868e06320aac0690cf203261a3816903190196028812280c7018c064865d0cc217842f885eb0be62cf4032856f030e14d432884ea80cb2cf459b873b04061ce40fc80650dfe061c2204065967a2cdc3998725165e1cf40c9809102aa20740c38b370e4a1cf43998155167a2cc429a818f09ae14ec22380b502ce2ccc0328b370e662cc40f04065966a0584032822b02ad111e59b8733166219440e181b5166a2ccc0f0c2dd0de5064e59e8b370e662cc43928b2f0e7a25640b4850509fe054c0c784d70a760d1c40b8541063202dc296819f15d2121c0f081930ac5110645889590a5a0d7c17dc8f10cb5055e0ab8b4a82ab2cf45988b2f02d214141328153031e135c2a0853b05be0c645a5815502ae1f9c02b811e83c3268423d844708822d2c06c8736833f2cbc4bf819393aa035e02087e680c72cdc3928b2f0192197433085e10be217ac2f985790aee1594031809103261cec101873903f21ccc3928b2f0e7a256425b86ff11622b8c10d897f130227544e1865b06be120c23d867916622cbc59e876d0b6607ec18c8b4b008218d41d880d7114d064e0c989590e76080c39c81f9066a19e41a3887a83272cf40b4851280c7018c4ac8b370e76080c39c81f911da273c4e480fb115a1ccc5988725165e1cf417d8b3d0b660dc40c980fb06be216a0c9c65b1572261c241847b10962d2c13b80d7014e0482031cb370e662cc40318179014e1944065828080c72cdc3928b2f04361cec101873903f21ccc598873d12b207ec18c804104ee03fc0ab89d500c6120c0c9815b0b662cf419a8679068e0eca0c9c2df1695018e59b8725165e010439d82030e7207e43998b3112b209e40c98ae9130e07841a3850709fe0ecc0c78159016601b45a58063033d229e0308104913305a413245138ca2144c282488d800607f23b6cb3d02f61944236c0cd02490bee4ac83350e21064e16f819284f322c45718986832705a4133850503261db210dc13f029e1612064cb370be217ac44780c90af21ccc59888a51132086a118c3430491086e328889b01960d1210bc0c50a09018e59b873316621c94597873d0462018c41a821b05be09a4413821680c72cdc3998b310e4a1cf403180df1135085e10b8b328437122c399873d01be036444a805704f1067e59a804f05f6086a064c19f111e2cdc32e86610bc217c42f5846d0b06223459980c9068a229639288a490ef283c43b489b850a2dd4140421790821bca0b0cb35042e2d9c10c40c98192058432880bd04cd032659b881d02f21944064889b0de61ccc59a821704322d9c598488d8056223459b88a58e7a122c42b488d911a226432848a382ca22861718264913f125c3a7487b82d213fa43bc8ed0e35215e5978041092e03fa2c9c49710ad11b623680b70b1511b659b873b04061ce40fc873316621c94438858b038606d405a8b3516661efc16e8877165e11b42388ac5103a08c413380d5051a0d1443d859311da1c6c1af87130a59164e27f8593068e19e459e48778de617e443b8264913b0bac132487b87de125c02083b085bb08b444b419f911e2cdc32e86610bc217c42f5856f0aca0b74599887b0ca211c4450819f04622274392873d0e662cbc598884b113e)) (q (ReplayFast.packedGroup 6 0x20b216cc9eb1b3a0b62089c9eb022510c66ce843088fb36744f5847c8d5b3674356400b9b3a002c6d48dbc8dbb24c46ce89eb10521b721d3c437074d0f4621b83d0949b24c475f4a4b9b3a369a524cd9d1b49291e4988ec0948b016c08f4a438c5218442a249dd93ba1d6a43fc1710c221422070c78102ea21fc07081ea9483012c3194a3f82ce194248bc1710c2213fa099c2f90266245a3efc1790ca10b2e6ce893113d60ae434d862705950cce21b86a50fbd09ae067826a83cb07941028332947b061c16e4a3b868e1612349c693057528e60c58476946f27bc4b7490b96822b944854a358b5a07aa231c35b08c528ce0a980d303f505ee45d89de82bf05ec0af865094572d044ac89128c4f1d9c745460f9b9a1752158c60f168218a43138c150a950ab615882ad03f5203e6df8dcb101d140e2838b910a0526be77d89ae944f010c0aa4a258cb23de250dc8f111e607e250bca17168128665a0861106d614140b48312942f1314506cb410c820f22502c329130d280e24b859e94030d0c0c64741837a1d024ffc6950b6108ae0fd8041045527f61a1860f0a0d27ee34e86de93f30d141fb8438853b374c14e8dd493ef184413549f582e227d23bec4c50c221df24fac2e304d90b464f58b3119da1f2416849f383f222ac32d49f18c82178a421c16902b90a1e2518286859327ac164884293d7330406349e39b6a371c4a049e18a3e3a5a3bec59d0ef90f1e32083f70c2a0dac5e783c69037206440d81f88eab131436842a786060a9c3f542c98592044c3aa8cec93bf273c4c345898b4a16221f4c3e90751015e03080570765276619f82c31722141a338c09d0ce11eae23f89b30f5500fe597812b007d216e324885a939b0d74324885e938f3a7c2a78ea0937b029c4d649bb857637746f949b79d3e246c7504671890a19c24d8c3f503ed26a61fb89a8935f232c7b049ad88be2f0423049ab965e1f9c08089d50fd126a61a287cb08ca02740fd49a782ce13fa33ac1870ce90f8641483e106021dbc02485d71e210aee41482ba85b720a416d45b1905216c215fc829057d1ad641486b484bb20a412e42b990520ae234cc8290d310b2e41482ca934b2ba44bf47ab8f5607ea1a6c34d0ca502a67b68b3d10563de405486d91ec21d947ac848f1f11195659e835d0b9a0314296460b8c1619524d1c31306d500fe597803f0dd1267659f84d10b15265e59f84bd0b3a162a4cac469011a117a43fc78110fd0d665a0895906b1264e5a089630c252636201898b814601f24bec16f0a8214123eeced11dd61b2c47086d30db60e9c3ee83d10d461a7c7c48f790cb223e477f86f70fb7176476e41e583ca1f6c0fd44cb89962cfa473cb350d72239a40acd87102a36224a3ce9f128e3a824a0c42f1bb917ee59f87af128217ea4b8c60d0ca925be4e788eb139125a635c8947124d14567b685151edd259e7c28f87091e3d6437045439f023e0c53f854292cb2b8c44549619046067a4adc65f17ba188a4aac86910ea2d324a6c6b90ff6199a4a5c93b0389234e4ea89cf0e9d024e04988d281df031429b40eb81d603bc1d74945831a166c4a1c0cd0a0d1de6044877892831694599493d9422106a49dc29105162d2a46cc09b11b111b659e818108d924e63fc893785ce17e2433c28d0302226a410c867110617e240fc81f104207e249acb2f0252234a377c49d0ddd20a670082e71bfd071e41481c7126635f20e3c1c71b2924ce6c38d891aea2e9c6b949319d6e3ad44ae45439f02150c7c140df84ca037c133492f89aa205a496c08f11410d3e1a786528f8f166c19c83ae8e5f06f43e3472b965e125c02285ce84ab1cf412a437586ea2d02112c72b0e5e07e2110c22504422d2a46bc013001e2cf4383863f030e0492056c093015a235c05f491f9ac21a2c5998d911b26089c6b98686920327544c148e9915a041c32d488191961fbe77d8efd0bb23b7434e478996661fdc3c486228da32d0430882cc8d631ac46df8dca8d9f142c3f746cd8d9a1b4217ec2fd0da10b4e17e86ce85770aec169427584ea3652414c1c71b2d1b4641486d0905720a47b3468387c23bdc78842db85e21dbc02483010d050b5616a876f05b63a22401c2d51d09147e16a8e8287c30f8441542f79e2a0bda175c1d7100e200c28f42e785ce2ccc1758881165d19fe0d3867e8613192404f83090162118a0f0c95903c121e64ea890082af22c40ab481182be21e23f1c2e30fc51f1e06187c68ef72cfc5558aa50e9720442c7473191d21dea325c64b0e9517ee2fd8b3e8dfb259c37e41a983521cc2389cb4115c6281c565471192ae1c42387ca090e251b9e3738b3e8e030dfc3804255801a09520d6c0530359134e1be84d30e1d246e49f854f128e1eaa43bc96b10ed150e2b08542923320643c087b5064501a64ab8068856b0ad459f468b8d4e1a2a48bcb310136048248acb070bd9244e574854a921b0f1459a490b903a1512484cae3168124160b88b329207134459e490193a603fa47fcb3f064a23f62cd858691f33c4c17b464d8c9a17b22d7c5af0ca903fe597803b01fd23be4a98b4091cf1fec33248e58f221daa109c4cd099e07da063c0c704262cba471cb3102422d9c09148e18d9a1b3a0d6c0c3035a1f1246fc48f167923761f683f11695236e16882d90862089c6b948d99662) (ReplayFast.packedGroup 6 0x2044448415b966601342e88b3f15b6234c4e489e713de13142d2858709da06f4189815b08950bce0638733126a2cc2167c2cf05e5174659f84c5166e23d459f8b330b4a2b6c2c384ed037a1744189844b11ea19dc1b4815b9662029c32085a50e9e161424980c702b610d4187819900ba29822e8cb0f167a174459b8b1191e623c42b845d195b62cfc59988f50b4a161c0de84ed0ba12c3e5998b3f11ea2b6c2d28bcd0b0e06f42768b37062622140fb8677166220441b4466580b61992586c1130d0d2c2e75689509613062c33e4b058c0e212a581cf631eea3e2c34f840b05ae0b145468b0185fe3e141d548818d522202549cb0109462a4c0fd4b0182a60d442304adb967e2cdc392857915b52bf61e28aec95f7279c4b74af78146048a579c05100e12bc659982e304c20582576c069033d2b6e5998b2f05c605840b84a579dd63bfa525c6a90d3a3bec34182f715b513c66d584f1085e27fa3eec129025a04ac3ee4a49939e277c5f2898492cb0be4003c233000d0a9e49d83eb12c90a9615382a50fd5291e010809b094928ce25f876890c72cc412d88629003361c4008d8891d320ac7bc83ab0d6f3e2436c833284ab004c00a82548d6b23b40d588e885ab1ad416a425d84ba0b521d3c25d0d6d0b5e1d382d6859f0e9c16746c3948e1b0a4c6ca471dad25465238ed484eb09d452541c7838e292a15fcdf9057d18266c98a48844318241104225844a2cda1fdc3fb168123965048a568df7254437d43c7878e2d021a0c021003a0d0233fc1a30cfd00d60618034902303044c647ad8f5a23921b9c3731679135626a88108d2b02c451945b18d2a16c2575c5590ab60c62054ced11dd63bfc35480a8888f2cc4095844695cf020c3374081812e0202416c82d0b6129ce5398f8080132c2c00446939bba1a4a099c1331661278e6df89e2955b062c16e4965955a128a2b8c3a112c90aee2b882ba8f3318443cc47658da61d92218c4310d191a56348842f0d292b8632c8f611ef23dd47c48f8507a31a7c1e84add807e0d120f8c04b03f507be0f88b5f03dd247e48f8a48949b3aac5264adb9ec220ac3f044f589ea17e23eec12f097e1f741b24ad387d607ea2f7c0b108c10f4620582ff074e17bc16b83d1058922d645a89b313bd2b462838b8d0a01272e4e589e513912b3e37589b910092b365748b4095872b0c2d8456b9f023e0c20385610abe15aa05bc0b716610a662d882990d292b2e77488cb0d961bdc7b088e1159323e432c87e0958f20ac7bc4ac3952a1a5249fce9f1d42251c49f4865949a1d9c4324abb9de23bcc55cc47b09062d2a0a6ce8b0ba6053251acb33008a28d20a4c14911852ad66fb82be90ff12fc26b887e93ef05c44fb48138c7a07dc1898812956736445244ab1813a121423043fb8c2a0fea557cea91499019e03381fa955b0f9449d4aab8d0e10c2554c07b016213aa553ced11dc908e67788ef314be120c23d82389543060c2f14a7394e63e0a054c8f91df602a254fc267171609a254dc4311b692a663a68511094502a646580a8952b10c43474a93818a0a023d5cef11de61e743d54a8d8bde0f4253bc64114ed2a2634b89b70d352a1e7408e928f5726e43d54a3994720a02542cee515073aa45268ed09503361c6c48237040a20020a6ce93029929ee77288d0932b37cc15d4849886236d46e340818102190a234c469132a212253cc4a304dd010e02183dd07650cce34f833292e318845a5435786ae194a172c2e512e129de109878e94eb18440b885ad042613fa2d3c5a70b611da62d689168ecb1da43b24a738abe15840fd4a7191762b8c0e841e59f0207947c14a6f880222124a6c94d1669236e7698ee50fde236c77d42219666180c3ee822105c207b2380c05301861c0201ac03b006902de05380b694db0ba424e897090f7184443d4a6b8d2e1a6a534cb2f0b0a09dc0a8831894cf02dc59842a19ba60a846ea4009911200222dcc0490b723b742ec86de94cb2bf42f64a6382d2194209ac09d026a11e405f48c1877619923d3c8c10f4d1d4e74f87531d41231646287a694b735cc52d8b3494b3040c52c4a618a22129252dc68914b51bee45886fa93bb172c19946ed8dda277252fc79d03f62976778847f1de525964a9896494b710c43ec830083273bc4779879d0326075a52cc14f08c1295e45888cf0cb5143e32786410a1d2026458897e9003200440481fc94ab05944974a5391621bf2528c64f0c7e17b2156cdd3055a3752527c20503f9175e0b885d6948300dc52049eb8d321a6a4b3cef108f63bca49fc93f03f924c636f804911b710247634829967a3db47ba89668d471a8c1e847dd8c0618245a5476f919a0ea22ebc62915c613fa21bc2f905050f8621b87dc815310dc05443019b3a27ac46d42f1926236744f583e085b724c44f58d9d05b5012649889eb1b3a20a4178876f00920c042eb8f0a8fc310dc3f0414d926210dc0a647f39b3a27ac3f94765886e1d92342cd9d13d624c441486848b5324c46ce89eb105216a234dc9310d3509ce6ce89eb105209ca2b8c9eb1b3a15c2361c9310d850f8e49883e2837f27ac0df42f5926227ac6ce882905e90ae64f58d9d05711a664f58d9d0d311a464f58d9d0d2113c64f58d9d09e116e64988d9d13d620a42dc468993d61a222d3c9eb1b3a169a416c9eb1b3a)))) (q (q (ReplayFast.packedGroup 6 0x19aa4b0c9cf15f61f04202425592b22cdc47a87330e4a2cbc59a85f30bd62754063883506e21012051c0a304a9243603181f691172b944454837903a07e419a823d106e0f123c2c81d03f21bfc3c287749117258c44540c981920ce23f6c725018e1fb459742c79106222416348c7858e2812228c451024a2cd40c587748e4717043f244059662029c185817d0e6d0f163cb8774869b025413b40c98be617842f58b370cba19845e780c9002e005419285a509c200041a6870d167a1c945038b2f05c6161402280c70e761ccc0cf873905e60e8459880a7118e015c1f78405054e2cd43918775078a0712463c4a303f61c8c44d816b017610740f4446985c6128c056816b090d03262f084e115c6256400085f30bd62cdc4e789611176276c3928a3711d6067c5978b310f82284406382e301922b5441384691326128c0538a9f0e9a2432234c5f30bd62f3c59e8a6f06b615dc2968537018a11a2270c17109c10f361e68829951e231a1e8cf6d1ec63dd44148f8b07a12d7e5af8b4096ab25645aa8b408477126c11d4079815601e42324b398d4e2cd46ba8d7d16712dd600f8019013a0d1423240bf88e6027409480be96e70d0c21c4185830a28fa4f1c2c90d4e35f455989e296e32d044ac85448f0f2ccc3d7878684332cd410c88b3043d2dbe2a98192905b36fc41641ef83de2cca321c083114108de5988ced0f921a22117c8cf0e35021e04386428453361c6c482371666181459a822f045109fe06980c504fd05f60be85e29327193c05385108f9f2d0458389928f9b1f3459945ab96660b8c3e7423b8b5608ea5b5cdab1b7e10bc15c472b965e023c171872a96d327245b2c8f1033d2d8e66b8b2f166233b43e484f084d705ac13581f491d33dbc4748b3c918f27444634b618d5e14322c8c7410b4a16425afc63f06d52d760b785410a012d5e5a08ae316ad2d6e3c980ac96b310f477848a182e222825abc6ff0a892d564ae895912a92d4e0b484869287250c27f455b825a04bc18c816f09fe14042ad87b2810302040fb49db929e2bea0c7c55b0322063c2ac831913b607ea040c73d01012d460618632969f1c94597873300b12d36051827c96930e842a24b4787c61b125a2c59507b616122d0c65d0b4118be317829105050a961eb83dd054920fe30a808f092e0c1421c463b8e5e07da0a5c8750295188e435878d0c450aae375883e854b0aac15244ad8c7612b41604241848210cc16447fb8ff618b238bc71719ad0d665a0881d06b110ce2198cd696872ba458b40ad894602b40fd49db811202fa222c30b088908a611481fa8a5f05042974617851a0a3c115414b93b6185a0a2c145029607ea297c0f10a5d244e5a0881d12252a164658a851df5185e56f8616967708b449b4aa9955207ea14ac2950fd5084618582108c3f2cf47b783ab0c3d2c860e58b208e430c8c39081750a090e961c983970fcd0abe1d183a50fcd0aae15782ab03f51016598874d080a04ac2514b3984821a045594655967a18f432a4059966201641858b22897704bc25d4b2d9f221a7a595c089020102b604480ac8faf2cf431e87d692ab19041b547d192aa1f422c4c1af0b1129b631f818904f922f66d988bd132916862d08a6c84831a2c55982410c112ca63088843134719044d14443939e110c3e04b2782de121c069850494c7070c0c28a6291b32cc409488d8963b17e417382768f270a3458e476b8f261daa037cb2f0e7a07dc03e806f10a22c9618c827696472cc425380b695c33b7446d86f711960bdc5704b21838607da58fca8f0c2d2c760b78486963713142c74b1994261cc258bc54b182a151215fcddd057d0b5e7728e8105ad170e2e18b3e85a32cbc66b82d0962b3ab4361493185ea24c2589cb41097e18f41b54b0f8ba639da0b0cb3305c605820d9c1b303ad1f3617187cc85af3a4c54142c585ae0b12550c09d02452a6632083130c0115ce599815b098a0dd62ce891685771ce411e426d9b7e0aea0bdc7410b0d056e0ad8b3f02f601341368573166625bc4f78b31102206b425c426d809a056c59f817b166609b41ba470f9df60bda1bacafb12de03ec4f7864116620c2c05380b700a6013c1898a9884db05940ae417b84da05ec59e8b3502b61c3c59b83c5033d09b65508641166601341718b3f02f62cf459a815b139e22ec56d88eb0e1e2cdc4e480fb13de2cc4053837515c625840648725033e13a406388270f760c7c0ba826d04ca07ec2f3851086eb19041ba4b0590063a5a376cefd05ed112e249893a82f72b6c59f815b154218fc5e6896f01f627bc598817b07ee12cc210860082f7056c59f804d16662b6c4e7844b0eb61bb45e685b30b7a2be4550809102f509be189866f102505ee4b789ef1662029c07d88bb05c62954408817b102605ac14680c3007209bc30689aa95432bec0ad444b82b62cfc5e6804d11762b6c59982e315f6298406484e902f72984225817b14aa18fc4b780fb13de2cc40538811089a204c18c81bd0186048c0178aa08c170bbc3054af786261db21c8c391071e173a3aec99f0eb91dd63a187748c1b18345824aa18b4a161a52ac1b514a9112e30a83f7089512ce32084b294c318a457182cc8e9f190455046fb8e761ce437f86fb03f115ee59880c115ed056e599804d167e16940228b3702b615ec38185d1864a) (q (ReplayFast.packedGroup 6 0x214c0c2416796621f2c597822d05ba060418c8105005e012c0fd83090a4e2672070c079068e08f40b38b2f167a2cdc064873304322cc410183bf166e1ccc598823d167a1cec39c833500f20d1c0b38b2f0432080c0d580c7103a03242f08bcf15fa1eec1b183c502ea1674282836f02ea025459880a7166e20742f985eb0cba19840de803903de07ac07080d102ee0b9c2fc822d05061cdc0c882ba877f2cd41c2c70106df20440fb42bb89422d2a11ec0790685086639d8739012d061618c86e8812f0cd40fc836f0cf1025603c8b37019217cc2f085eb179e1cec04a873316621c940638739165e2cd40d78b37103a16940228701012e258c11e8ae8812f2cf404b8b35167a17040d78963103a02642228b67031229b404d8218812f0e5c22b833f030a07dc04b81fb043e013c03883850e4502561c0896313ce2cdc04a8b690056207439d80790bc22f3c06382bb13aa2cbc02285a5068e067c4e186fd072e1f9a15dcb3d15d20aea04ac16d012a00ac5978b370e76258c03c8347103a03242f985e10bd619743308bcf034a06ac33b87bb1662031c2fc82e7106e0efc4ea8bad134a0af44b1834713aa2eb44d280910712080c022881d0eda11ac3a081f7021a2d421dfcb3d103a1eec0638b2f008a169427a8867077d05b64b18afa812b258c57d802b045a2cdc5fc888716620254597873b12c601e440e80c90be617842f58bcf02da0694238846b08462cf458388d5154a0cd420b447180562cbc0228b37110e2cc439e8963068e11c44ea8bad134a0b8c15e447180561f9a0b6c02b165e01140648b37110e2cc411680950e7a279c4b18b6913aa1f9c5e78b370bc201e40158887166208b44b189e716d227542d28b2f103a17ac2118b3d11160cfc18c816d0a0a0314069884088d7069402285a501d20e243378ae90e8207dc11e8b51167a04241cb8b0904f9108e02285a500f22cdc40e85e10bd619743308bcf072e12bc44583bf8632096c078813d0aee14da1cbc457067e0c6204acb2f13ce258c59b85eb0406018c5b48129013627541418095077d0a8e2488762813b0a8c4b18b37103a2ba404e8b0715aa2854509819e813b0e0403c8bcf167a16fc2e681410caa0d7457482a312c600ac02683470be617ac32e8661094e096c1cb809d08d626840558473130e27541dfc0c710150e5e25380c900c607ec0ee80510cee15ea151c6770bd617cc03c804d05460e04574885f014e13ac063842306f2273c4ac83470df20e5c1df84a7019217cc32e866114ce048c12882f9025e018c0ee876d012203a44c084830d9d108e4ac8ae90bd601e41a3804d054617cc1c080a709d603244c389a5090a0244031866f03b90e0659b889085472cdc2f985eb00f2107c275889283bb0e0431d417d8b920de43f2416792b20a8a04bc0970ee1053e2ce89a681332b9437f8ad480f301e40a78099005617cc2f085eb0846080c031816702fa27540ee417d966e05f457e8b3c884700ac5978b370ba110164088324876b1e2c5984251966204a455041dd966e1ccc59886f1035b2cbc0948959018e1ce40cf880b0dfe22c4055851282cf059c0c6414f80f200ac59785f30bc22cdc24b814f011611cc21c414f80c60c9439980a3166101e60158b2f00f2053c44f4079979e1da403c8b37013200ac59788d30e662cc406380c90be62bf459e817d03ee262a0becb3712b21ccc59887390be6080c0318a1b033e0dc43e0867104f101e659b8959013200ac597873316621ce4063873b008a169440e85eb179e06f40d685a5013200ac597817d0b0a06f459b895911a61ccc59880c7148217cc2f085eb0cba19845e788f106e21f0403c88f1166e1ccc59887390e762ba44ac881d0dfe2bf44588ad50cb62cf4053864a80f32b444a2817302a207ec04e807908ca29a417087f4835b1d0c3b4878515fa062c44d8251035a2cbc173886b020215cc42988b3063106b616e85f882fb256404c802b165e234c06381bd0f8a016c59b87331662290439781ad0e721cec57480450be617842f58bcf11d62bec3e081dd163222b459e89870ce205f437f871b06be216a0eecb370e72031c57d802b165e1ccc598881d033e1d0c1da87390e861cec57488eb103a1e1437f875715fa062c56a85a5167a0b74053864b0b16170c0ee43b5876a04a403c8861167604021dac17d0b3a2cf427f8175063d053e59b89590e662cc40158b2f019217cc2f085eb179e053c0d581a7076a068c0d381ab11d61ccc5988b2f037a030c3e28a4115f62c644568443167a2dd40be86ff0e36144c10a84230832042440543b593b6028c0fb806308862dd20a7c8eb166e25643998b31013200ac59785f3029e234c57d87c1096509560518473121908561af88cd135905f62ce8364829f03240158b2f01461d0459b85e10bd619743308bcf08e611c4031873d03ee07fc01c8a41068a1ce45978b37103a1d0c0a782dd0de617e417386e910a6165c425414f831603143c28ad081332f3c59b881d166a256457480990e4a2cbc469873b029e1ccc5988739018e17cc2f584050bc61d6407d818b167a2da419a87e512322b6a0a7c2bb0e462cf204cc0c704aa256459b88f50e662cc42bb8725165e2ba459a81af103a17cc2f585e302fa1d641858183167a08544b08045064a0ed4100809903f6040c0a7873b047a) (ReplayFast.packedGroup 6 0x2cbc39980c7103a1bcc0d1c22d05ba029c0c0873682cf3b7437b88f91ede2cf47ac86591ef21b641d58ae0824f278c4ca410981f6279c23240e1966e2f3c3928b2f0be617842f5866102120df4093805f1666042459b8bcf0bd60382093c1030b360ce40b785070ca6049c2ad80c70e66232418581fb021f013c082410d951a0f443718b0081c3000439d8739033e1bfc20e87830316038459e835b04e1042608485eb119104260318b370e4a2cbc1c2410386720632080c8eb13ce0e7c466875f0cb5037e4f3838c81473bf4465407f8cee2cc459b85e100be2ccc03f817514021e343c185f30cba1984447826701be0a3c04980630e4a0a341488b2f0cde040c000819e80ff2cdc448802b165e01fc02f8b330bc217ac04780a304ce042459a80a702010426053874c81470a3c0158b2f014617cc59b865d0cc22f3c031832505160a3414880930206004419b8653107e046445284a282070c9459784970e7a07dc07f803b025e0c64285833d0771040659b881d0de6033e1168282816717ac03180b30162226a04aca4103f5023600c808d094901fe04a807f019d03262f985eb15ce07dc03180b3051e226a03fcb3710462af40cf85f3166e1c9459787331662023c33785eb03460324080824305be226c03f80b30d6a07dc01d837f0b25033e04a89590be617842f58b37179e00ac59780cf03461ccc4788b31011e032408082df02061ccc59889790a26106420f816f114a27e2081c0a300fe1ad432d88b112ea125c1b887c102d2166c5ba8325046101fe59b89590e662cc42f985eb0cba19845e7835f03be233c03f8513167a030c23a846f01aa26242d988790a5a02e418c4101966e25643998b3111e217ac4bb897b0f82196c053821481932cdc3998b31165e0404064807e82032cdc4ac8733166223c459785f30bc2196c1a384970192095421c407f966e25643998b310356077c03f40cf80be2ccc59b87250e661ce40cf84c30646062c1018b31165e02542f5881103ee033c121889a819f2cbc0478b3101932cbc24b803b0b9d0256064805f166600042f085eb166e19743308bcf0e761c9406387330e72067c1d08b3109860c8c2fc818b05ce21ac355809509e6038459e835b08a10256134885100020e84261832303160cdc220832303162cbc1e28b3d0516033c12d809481c30e841e28440819f141c2b2853481932cdc2f5822d00021ccc0cf885510b22cc4191818b112d025615180fc80f317e4063806f845a041202fc0790bc2033c03c806f0efa2f3c2ce8917028203242f0802b165e2c9c04481fb01061d040648b370032018c0708b3706fe0da401b81710b3a0b8c0fa805f012903860fb808306d1033e450804c812b2d441c0406f966e1c940374093851a0a3c15383e707de07ea037c38101922cbc03780790bc2018c04488a280df01bc597840480df01bc408874080df2cbc1c080c90e7a0dbc59780450b4a01e42f082e304d60e045e781ff0e022d4459a858b166e0e0403c809512b22cbc02285a500de0b8c2f0809303f604f44ea87390dfe124c57185f30bd619743308bcf019e1fa41a388b107662b6c1d08743033e040c0a88783063e1142067c733165e0b8c54f8101021a043c084873706e22c4459e85b3127501be03c8b2f05c60e0406485f30bc2006400e806300de1cf40de823c813b169400c801b144d025647580790bc22cdc3928b2f012a2cdc4ac85f30e662cc404e8079166e1c94597808f05c6031c3998b310bc2214456e409d939e1f04259816c812b12dc04888a080f3169403c407f8be617ac59b82550a26067a03cc0e1166e1ccc59880790eb22cd203cc1eb138626fc4e089d5166e1ccc5988725165e1ce4063873b01c2027403c8347103a03242f985e1179e2ba40b3804505f62cdc3928b2f03d6273c02289c3137e27044ea873316621ce4063873b01c2027403c8347103a17cc2f085eb179e01fc0de837f027a1be45a8809502520e5c18c810f02120264067864b13720b8204acb2f008a1f9a03fc1eb13aa2cdc3998b310e4a2cbc39d80e1012a03242f985e10bd62f3c0f783090cda01fc3a081f702ca080c32881ad05750c260648b370e662cc43928b2f00c60dba17dc98101221bac3b6880b03de1d04094839706fe026437c8b511236043c084864b07510b8648d83a88577145c28241ef966e1ccc5988725165e031c06485f30eda202c0fb812900c507ae59b873316621ce406380e1012a01e41a380c90be625645748167134a261c048876d03d603242f980c7166e1ccc598895900f20d1c0b389a501221db43a08ae9130e1c9459787390e7603842f085eb0cba19845e7803903de120c15d845715fa1bfc170884b0b66151c29a853703160d7c17d878485c32cbc080880b05c22ae42d982350a8e0e4c2ed42bb890a04fc0fd823d86fe29020f7cb370e4a2cbc01c80c9012a17cc06387331662256403c834702ce2694048876d0e8203842f085eb179e19ac07880cf05c60c6a0f5c1f70406018c50d87c10ce1033e59b873316621c9459787390e76207422b86ff0a261e140c5889b05ba032c06786f303dd059e4ac8b370e662cc43928b2f0e72031c39d80e1012a01e41a3881d019217cc2f58bcf01461f2c2158425083e1d0440581290632018c1c381f70dfe00e40b385130c721d0c49b4185965e))) (q (q (ReplayFast.packedGroup 6 0x1a8c34f8f891ef2196447c84091dfd02e65598605123d02ce3df8b36810335cc59a8b331abe1814555407f81de14b2037c5b30b7a212a031cb31025e12840904057966e015c448405f894607ec24380b91135015e59b80e1166a015c053895900be2ccc3d7806300de067c58c80690b362f3c2f08219068e2514000873914361c945978733018e17cc2f580c9102221ec19281f70492275441a837103bd01e61928a6880df208c18f406381c22cd402b8b370e761ce419a805f16661ebc2f08bcf02ea018c41187830f2e06345d78721166e178402f8b3301c2015c392817500c61e043c1818d018e050459781c501a60c641d28103166a1e5c41182030e661ebc064881103f607dc020804b00e201e43ff884d0565018e0cf81570431015e0648b3d023202cc040805f1666038459a8b370e4a2cbc3998739018e1cec4ac85f30bd619743308bcf00c6045c02b86ff00fe09540fb803b04ce10740c5889b00de04ac0258a41023e15e422d852c80df062c59e84a3116615942d9844b0279015e6f4805f1abe03846b98b33166a181459b872519ae1ccc6768b2f0f921fcc09381191cee39fc5e785e10be6256412b81c71afa2acc6dc8db51b9a175455a88030b02002c35882d51d321aec36180b3167a020403185eb022e36fc2d885bb13ce17647b780c71e0e19743308f590b360eac065823d0256015c59b8725165e2f3c2f08b3d0b3617ac02f8b3312b2038405980cb047a04ac4f380c7007608c4025806f0fcd015e02081f70b261f1c19783391d8e124c283805712a2145c3b186c71f22226c06c806f11c21b4c0b9426794361bea12acb370e721cec37f8001033e0e8420e87ad0316226c12a8ae3166e1c9459780c70006010409583270fce27544c383470e1909562518331069d01be59a87f70e66031c3d789d516d21e44159806e847b07ec19f836484633dbc59e83ab1eb23c1c05985d91bd2017c6af8257038e2ccc0708b350c0a35cc6be8ab31b722cdc3928b2f0f92335c3998ced0fe636d46e685d5156a049c40181191cee39fc2c0800b0d620b5474c86bb0d86020401d85931d8e254436388e10da62f3c2f585e10b36032c6df85b10b76031c32e8661046207c41168f9102e508c67ac8dbf1ede1f246d58b6b085e29341658ed11dd61aa477f8efb11f2232c32c8f611ef21ea430f85cb081607be16281eb951a3e4417f40cb8a82060428280cb113505ce59e83ab1eb23dbc3fe8aaf1da23bac77f88f90cb23de47c4869f08160b1454682ff0c3e3d844658efb0d521a6c34b8e8b094e16fc43185cc822f2cdc3928ae7165d020647a837113aa0df41bf856d166e1c9459780c70be62f3c08b812901021f9c101838b0df621ea08bcb370e4a2cbc031840481672cdc3928b2f0192018c40883251bd2017c6af80e11ae62ccc59a8605166e1c9466b873319da2cbc3e487f3024e046473b8e7f0166129c7458e930bd62cf406481ef155e3b7412b81c71afa2acc6dc8db51b9a175455a88030b02263477486f700161ac416a8e990d761b0c3658f0711f20bf40f581f116c61a5c34d8173179e17ac02f8b3301c22cf408c80b3019207bc73b84a71d162cdc39987251bd235cc59a86051abe07ac0f88b630d2e1a6c66b8ced165e1f243f981271cfe3a4c5578edd04ae071c6be8ab31b7236d46e685d5156a200c2c0898d1dd21bdc00586b105aa3a6435d86c30d963c1c47c82fd0e721cec32e86610dfe045c03f8ec6822f3c1c76e86f711f23dbc59b88db0d3a232c4158f790db2045a0f8cb37103a1bca0f7ce9f1d42219c2a7411796ee128459e8725165e219c0f8818b04fa226c17c811702220a44049893b0a1616142d9852f0a6a07ec0bb81ee83e33dbc59e8b350f5e0acc3fb81930dbe3e4458141ef808201c20f5cb370e4a2cbc4088b3d023202cc2508b770192018c6f4805f1abe03846b98b33166a181466b873319da1f243f981271cee39fc2538e8b1d263b7412b81c71afa2acc6dc8db51b9a175455a88030b02002c35882d51d321aec361873912b217ac783865d0cc208b416e87f90c5e36fc0c5828b0126142c2d888dd0d2e2abc34d898d1dd21b2c37b88f905fa05cc20e819f1436000441a81f700760ec20b9cf0702cf3e440b340c9840a008400f8019166e1ce406387250e76017c59980e1166a1ebc4ac85eb126a0b9c2958727045a062c2fc82b3158a208c1d087b114361e9a059c119167a2cdc3928b2f0e721ccc063873b00be2ccc0708b350f5e25642f985e10bd619743308bcf102202cc59b87250bd617cc17382f300c61c9417382f3167a219c3928b2f10222cf439980c7014e077c40940b390ce12cc053885b0e6e0d7c1ad822d05f217e456288230742286c32d83471162055c05980c90b360c940ef85850a0605cc3fa41ad965e0104095863482332cf46f4805f1abe095c0e38b3301c22cd43028d731afa2acc6dc8b370e4a2cbc3e48cd70e6633b43f98db51b9a175455a81271006002c35882d5018e1cec3d789590be617ac78389cf11d6174c4ed87c11f2206b46d58b630d7a3a042c086c31dba2cf459787c919da335c6f48b371b7e219c25980a710b6273421781190e6e0d7c745869904e60c641168a4d0d36263477486cb0dee23e417e816715c622ec33f87e907422c720efc51103e20ed20d6cb370e4a) (ReplayFast.packedGroup 6 0x2b54571879300e201e439c873b066a07843928b2f0362179c4ac8ad515c61e4c20085f50e66015c06388f10e6219e41a3897302ae166c12c89c902d2141c04680fb03ee0c941cf862a80e3067c10183b5069e07dc0ba81c5051e0c940c6833f094618ac52080710e822cca1cfc1510b0906c602b81b086df1d041ff4323967e01e439987390e4a1cec19a8b2f0e9e0c8c40885c703ed0c8e320873b00ae000420084dd07421804314825f95aa256203cc07906d109662628b330ae6053c19285908443100c18983250b3d01e659f864f00ae01e40d8c4c50f1d01e60d8819f00d2179c2fa80790362067c17040798e662cc40d880c7033e204439282210432166c1a381570a06250c43d825904be01e2110c1b1033e0c8c1108b330e6606c459f819f1582193c04680c716ca08641a386110f262cc44088057157e2b0403484b30bfa131443d8a990a060c9401d8585075e054441a862a86472afc60a873084430b8c3998b31157e2b0455b8045044212cc0b88793167e031c0c68347067e1c9418c89aa84432bb40d8cb3f018e1ccc598822116663054560864f0362080c02b84c50c5a179c1898323182a0d8c48c839f16690c8e3c983b5064610740e2828f16620ed41918175098a01c4315859b06dd18b6327878e86df0dbc0a084fe8c572cc40fd83190096047a038c29105160a3c26284a109521ecc1b784ff0076168419f8b4b012607ec18c8177009601c22e3c70116610886063873304062cc40538b3f044206f4189807d0e66031c59f8221037a080c189805714ed088659f859d098a015c2c382031662029c192840300f906c61018b31014e1ed43dd8b33166a2cfc0d8859d0616015c262858d00c6171c2db8701008a0c4c1108600844f089c59a462790ca2aba117c057111901ae475896b045d0186030806b023d187e5a08611097e2d7a30ac6150c170c7c02b84d10c0102363928b2f0e662cc41798779119202341738b35045a1ebc2fc45af955e2934313869685df127417785ae8bff2d043088b128bef005419c8a74870b0e1431645eb91ee241c49444e985c613a22f2c9030fad178e5a08359182a28aa2f0c3351681150659e81810a820492098cd031a0204dc09889b689e70fdc27945d79682254c48944858cb212122eac611065d139631f84e48ba317442b942c1861e0b022e8c34712fd17363278b4c8ac7158c4c183470bad172e04985dc8a372cd46b9860504610dae4078ab4863f146c5e7836a82fb2cfc18f8bcf02f917262d985bd1695117625e845c8b4f03ec4f78a668103020434744d9939e29c218ac01700222d0426c831486a72cf41a9853f02e5165e30884bf0bfd162635d86bd0c4e3a5a2c0c63d135115ee4f788cf143624922b6c2c90d0d156e59f85a50b1515464a08994846335f455941a5820e25ba0d0c1a1034a06ac41182308a9b0df4329454786fe280a1e2c98713aa0f1229bc7390e762d94215423f8c6a04f411f45338e9a28e2297c0910aa114b62e185c1166a1ebc333452b837a265a293c9d90945110640a84408a2f26dc55744f59b5610bc2d3431f967e17241bc831e89e718f445b43d387a62d02275c1830e59139e5a088230f9d0d2e146834a89c32ccc0b88a34896718a430882488963125c0228704895723f459f449b8c2222620b1c1630fbd126617e88e884b7096c2a3854d1095124659782e710d6139c31c42a1830214d214ec2a1053912167bc86b6870b2fdc315421192b21c4a0f6c33909c100f6599803d070a17940f64053966a072c029821089072cf42d9853b02e511d647880de88e705a430888be88e32cf42df84d10b9911be443822d056d084e10981f706260d5e19c835685470a8c59943d38c7a0f4a235c1bd06fe1ef2232c4bf0ec6141222dcb3f0b362c6a14ec80d00060a740fd44458c5218444ac824884172524403820a88831e845278228847f08fc2fb872888732bac425442b83f223344f944258dfe242a211c3350f9d106631e83f70f95105e5a0895f16ad0ffe0fb84c7147d0fbe5a0895916ad0f9e2d2804502790f4659e84bd0f710f164c084ab012218e21dfc81d07250ed60c5879713e22cd21cfc18b13e10d2659a86bf154a0d221cbc37f0e110e4e17187a481030b2404043018fe60c04599438d965e1cf449a438b92fa2ebc5ae438792020d1c1d74385966600f4429438380ae12c213ac2751b0e071c12b8d611abe2e946c4436f8f6a1c821a7c1a107890cf65948b4085b30b644f1412785b2049a19bc9a316810236010808c8423084459a422f941208ba198c37916890cbe4aa8b40864f136c531431f8b122cfa184c49b0c150bce39282f280132a8c00442ff89b6205a05fc3ff0109022e04580be84770bbc11d417d82fa2cfa0a5ca9702950bee264884285c3257c58c40ef87061cba05cc0b901dd0aee48a8b40854f007400c8228854701143814047808e18e214dc3550631035606a8ab9149109f623c84ba84e3208459b426b86aa060418c4267967e10345ce858e84172a74105408194b6020212acb491681092658b8b4084631e443bf877483bf3e147dd89dc82e72cf429b8b970a6505267c589dc8287230c0a4814309ad046618c829b1095045e1ad832e8207031c392849881df2ce448f40e18dfe2d0206ccae316e1032e77580c98d96238436986db058a)) (q (ReplayFast.packedGroup 6 0xeac7ac8e770b7616bc7688f07019502a66f481bd1abe095c59981cb0a3617dc59b886b1b56203c55a836b1b662cd43028d7310e6335c2b686970b1202cc33b8b631d02187426e8b31165e00c40168027006607fc2e185750ace15e47c880a9093e2cda054cec7015205465a08b3701b2105c508819e81533d6405485bf167a05443b383cf1616047c09583670d6d054633b8b3102a216fc7b68b3d1eb2170c6f482570a3617dc59b886b1b56203c55a8db3166a18146b9887319ae15b434b867716c63a0430e8b2f16621f246768fbb025604a453987650cb20f7c58583671dba11bc774894d0f5610bc77f8dbf05ee09cc77d8627154d0546253811e815321ac6d582570a3636cc59a86051ae621cc66b856d0d2e17dc4078ab516c63a0430e8ec71d163a4c3298f59168225647c885c306d6162426e8b2f16621f24676886910ea3eec3138ed11dd61b2c0a8849d09263c1c470884d129a02a47ac8fbb0b7a16cc1d580cb0a4a14a4053893b050102a659e824905520cec2178ad91b7e075c35580a882a325645988873165e1f9c097812d02a20c641a78b3d09660bb45988873165e05bc2828159087206640cd86868d6f2cd476e846f1dd2253436587ab1dfe0b4a35ac5d91dba3b92355c75313d5054619f850302a20ee2343c0a702350d3e2de897d0c42186c1a7466b966e0d9e39c83668c572cc4061862a884b10945a040ad8042007c00c82e710d621cc0568b2e8c0339fc300422385c605c42ce81af044518c65978b310f92335c6768de9166618146af8dbf0b61119e2308bc508cd0e0e1fb84c507060f222edcb3310d61e1a098c56d152a27fc7458a6b02620b2a2bece810b7508764ae89590439142e1fc89b0869f2cfc285834e839b22bc37e40b3839a02cc59a45499dba236a26ecb150afa18ea260c2c90a36358223cc35d0c92129c4de431183ee13040b483108767189c1f042839ae619aa065cf6f01960f820cbcb0b0ca615f202ecb31014e01720cac5b50bb5053e0fb8115898e053a057c59b015d03f65988055056d02961eb84dc810f02941fc808681631fac1d940af87ae02ae19f83b2813f3db43b2406186f20184253838080c32cf41ae84bd0d0e027c26b85bf018e19dc598806100a20f5204fc67706f22cf42df8b31013e0c3c00c82390a91027e59e86491662129c04f85bf06ba12f431884830d561ad405580af08f202c43fa87b30b1e065c0ca86b7005603f408a82828d6f031c08f46b5966e0da43bc8b308d572cc459e8649052d03de04980f68a4f0a3c26b85268d4f186c4b8410f966204ac0874609897a140a164c2c915661824499856c87c33b1c7b783e08d3708b444380b68d3327fc1148a948d2f10c42a8468f9196176477d468d95661a040894597952a1a042cb468b8c4a24b2343cb3d0b7e05ca342ca910eed0906089824119d919fe1fb85308c8b2d0431e83fa8c47188c59946158bee203a14bc2f9052e026c14145318c7e18521e9c56d15290b0625482c0862b2cfc5a0831507a614c42018b20864f2d0419385ff862617fa2c0c0fb13ce1602149c2930c8905ee59f85a502f514062828baf0a010d9653986d50db60b14351869f1f123de47b684bf06c919c66df842f1b8e0afa337c959168218445aa466d9bd22ccc6af860504ae08c4333411382262acc3048933161919ae2838d7d0c12146c6b08b0c844f15ec54d8d610c0a089c6af436b8d5a0daa333c5f50bee0daa0dfc507037d194e75789508c973abc4c6463b9d5e1b0a31ccead131918b634c8a4c85730ae434d45899006162230ec8031d31147e28f85888c03147c74c427584ea36da2fec2751b71002e13a800a838f071c6db45f7838e36e22fac1c700150c06180868c8b2f0c04347457b860236d2164c2c90d1510ae16486a68227044c345439f802a0e7a211c1ab0af50a8659e827f05410d9e2118b4085b3286c215421386ce084a136c2d904d908be1178a168a5714ac59f44918b2e2d0206cc0d916810dde436849086af0ddc1ab45f195ea17c22e3c7551681105e0d38416842308445a045a9897e1eda18fcb410c82100c18f447d802217da0d0ca1103410e16488890f0c3909763928cd70cee02e66f482c90d4e071c1c280b904b910765988ced0f9211f212ec41d04b9167e38b8cec86d71ac41b5425d84ba167c55a436b86d609722cfcdb9101d0e9e1d381c70d4e044c1648ced086511de6df84768a0f044c35344cf851e022a1d3cde9099e0e9a26ec33f0b09133e6df800b08ef10bc359441d801636e43584385966233b43e481be86a70e145994239967a12f41a942358c5218442f64233847208cc11a8aba87ff170c2e0847686932cd43dd8348873f1c1c3864349966a221c1a4434f8b92163a191c95b1665096619f8a590765088659a8aa511cd086607d88e2840b015408f41e1966a2a944a682a903f90716267887a80e301c444841b181a6121a086cf591ec21ea434f840b021a0b120abc5a90d0a3e1a03cc6a90fdd01c603c80c70c822cfc1918b350e661ce4392873b12b22cbc19a81e1102206c42f3840100e2190439c873b066a06c420085e70bea1c9459789590e662cd45528057018e208c42a885d074208645b280690e6223141a3815704b225140b4859b055225340fb83250a0e08840fe8585106a08140a8862a80e3) (ReplayFast.packedGroup 6 0x79c56f83fd056e1bdc77281d7085e1d4c09581291d1623e477d82db05e229cc32c8f630dc61b547bd8157029102be59e83ab1f220f82054cde9037a2ccc0e58d5f04ae146c2fb8b351682027c4078ab50cce35cc059867719da1814035802b19ae2cc459787c9024e16243188e810c3a13742fc8fbb005a009c01980a91426283c59e8f591f220eac05d81ab045a07fc05740bb9cee164c2dd85af0c963c1c1f040a98356027c059867700d600ac59785f9045a00b40ff80af03962cd46b98b37168202cc04f8677037a2ccc035802b0c62357c676860519ae37a45988b2f0f92049c74081ff006600b401882570a3617dc4078ab50c3a199c2c484dd01523a2c749896b0c2615140f388f1035617e44418889045a36fc7dd80271cee189c32584170b262ba456f8ec71b561d4c768842f107a0ae4775812b02521b2c11c8679014e25cc2d38b68815f2cc405385a7034902a659b846f0bf101ae0e58b35037a2cdc5a080b3013e19dc018802d004e00cc0ff83a112d602ec054806b11e223944788a0f12d62cc459e802b165e20f4057831910ce2944571406b8cee2cc44768a0f12d61cfc03581cd018a2cf423c84d8815337a459b8b41103a072c6b981bd1abe2cd433b8ced161a2ccc30282570a362a6c6d58697085e36fc54a89ff1d023a2c749862703fe06f40e58b35166e2d0405d83a111e202cc04f8677141e25ac39f8823166202a473b887700d62cf40538649018a136410a80fb034902a66f48b37168220740e58d73037a357c59a867719da2c34599860504ae146c54d8dab0d2e10bc6df8a9513fe3a047458e930bee203c55a861d0c9607fc05d83a111e23e44333858909ba25ac5988fbb006200b4013802b165e335c41e812b026204a47698eeb0d9623943e48b3d085e36fc3248867138e297c36e80a905ea3b7452940c596662a443c487b116c207f205dcb370e4a07fc5a08b37074200cc013802d006206f45998d5f03962cd46b98de904ae146c2fb880f156a199c40e867719da2c343028a9b1b561a5c2c4842f1b7e2a544ff8e810c3a13740658e770b7616bc32580bb11e2166c4b58823104a2cc47dd8b2f19ae20f42c98131025604a47638ed31dd61b2c074812b0b3607fc41a8111021622a41d784a5050e0d1c5cb80c481d308e45098679014e0d1c08d83af0b0a03ac18780e9093a172a11cca731eb23dbc7c88238818b025c59e40bb8cee2cc425380af166e2d041d0881d00c22d0459b8677023e166c4b58b3114261c942458b2f09460c6409687930c42186c11a864f11362c8c06280bb061e212c0cac7eb0329032e5a08b370cee07fc1d0896b006200b401388ed0e4a20f4065806105c1032e6f48b37168220740e58d73037a357c59a867719da2c34599860504ae146c54d8dab0d2e10bc6df8a9513fe3a045988725165e1f2466b82730bee203c55a861d1d1618b432586670b1213742e989eb1da607fc7c88f5907423eec245812914e63c1c06582e084731aa403c8f0105ee0b4c2424151967a16fc11c409f966e213c0ff809f02a10ad648e873481533c0477d868305ee126204fcde9166e06f4599886b1b56072c6af82570a3636cc59a86051ae621cc66b856d0d2e17dc4078ab50cee2d8c740861d0062009c24f8ec7013e3a2c74986270ca6009c01881bd16662cdc0e58b350cee127c763886b10e637a46af82570a3617dc6d5880f156a0dac6d986051ae6335c2b686970b122d8c740861d09ba3b4477586cb015239dc0138031037a2ccc59b81cb166a19dc598849f1d8e21ac2178f5910e62cbc3e48ced19ae36ac7dd86051bd235cc6af8f0711c236fc165816d9f223d6403c86a911963c047b08ac8815307fc0138031037a2ccc59b8b41039602cc24f809f1d163b1c2cd89590152357c0168f9102da066e07d896e82db2cdc33b8873165e05b43358b3716822cd433b8b3110e62cbc08f812b12b2092456c8aa51bd221ac6d582570a3636cc3028d7319ae15b434b85f7101e2ad45b18e810c3a3a4c3298f5906d6162426e87c919da21a443a8fbb1dba029c774811b0d9608b419d894d0ea61eac5578eff1b7e3b44169842f13d6292a0b6cb3d097a05b20cccb2f02522caa0b6cb3d1662047c095812909ae140c0b980f1063205660c086490a69027e7638f591bd206f46af82571666072c28d85f7166e21ac6d5880f156a0dac6d98b350c0a35cc4398cd70ada1a5c2c480b30cee2d8c740861d09ba2cbc59887c919da3eec018802d00661d9c585816d1dba11bc25382511dd2166c04f857f1f22056455282a9023e25340958dbf03ae1adc2178eff04e62abc7688ee51df60bdc32c87e11ec23c1c4654159894e3b1c59e8429167a0f740ac84d70732140a04fc59b015200cc3a580b303962cd4018802d166e05b423781bd166600cc2cd877b129a37a44358dab1abe095c28d8db30c0a35cc4398cd70ada1a5c2fb880f156a19dc5b18e810c3a3b1c3b38b0b1dba3ba45978b31094e09447ac836b0b1213743e48ced1f760aa408f81d7025636fc77f8a730d6e10bc1398aaf1da23b9477d82f70cb23e4415a809e82db2cdc6f481bd166621ac6d581cb1abe095c28d8db3166a18146b9887319ae15b434b85f7101e2ad433b8b631d021874763876716160dac2c484dd03fe3e443358b411d8e3eec0b68159967a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2c0e0cb0502a106ee7408e930c4d065e308897c82f72c3c4f5416d804600844e341678376070449f41578032006c4e3415196162c3c07a414f93ae17c20a6ce8b138e29aa0a4c4b909be03040418af6827f16bc76841319afa1a32088c81d168102b66df80ac821b2a6c338410b955e192a082c5510af6371a07ace7f01e902b654d80ac82032a6c21840f58c3a065a079c0a70c821d32078c343072e053a074c1cf05550316078813f08cd02ce1258288813f0c940bd40798032291a035c5d51681019e59981f70e8216aa019c0f301ea1772018c4d70c11009e59780450b4a0f9c03383b0800b072c59a8005166e01e44438b31045a01ac018802d004e00cc0158b2f0b4219040538105016e033c09584a90126027c251407980d613143378dbf0c2206f459981cb166a357c12b851b0bee203c6b9800b0d6237a455a82d5000a39dc28f859b00f23d6459b8031005a009c01981ff01661c943998071165e0b445988ced0c623ef42c980af1d0216ec763861d09ba194c3138ed11dd61b2c06286f310363e4478388e1154a253447882a903ae20f477f848b025223e453986590daa0d94199833f1f120c647bc897d1ed903160198027165e164c76387c91f7a335c2178e771eb2072c59a81bd166618146f48d731abe36ac16586a91e023c1c169816c800b00146d581bd1666357c0e58b351ae603143028de901d62cdc39980e881d736fc2178ac281d32cdc392806b045e3b1c0e58b35037a2ccc6af82570a3635cc06280af1d0201ac03c8b3700e22cbc03580050c221e4c59880a7098a19bc3208f071bd206f459981cb166a357c12b851b0bee203c55a8d7300161ac416a80c5015e162430e84dd139e3d6459b8031005a009c7de85c70ade3e4447585d313b620f43e08b0b1dba04a424583191dd2297c3658eff11c223e432c8365027e03c42304005805a00c40de81cb016619dc03c806b019603a447589cf0c822cc426286110b8e19bc2b789c9000a0a340b78217113500165998b35041e2cdc1b489cf03fe19dc43580fb0d360944379862b138a206c00288ad03c229244f289ed03a226d441783bb064503a6035864100f2032c26283c8819701c459b40c98c222d6a062cb0d0cee33b205dc42f117902be3028a9b1bd236fc056cdc70aa101e60de8d5f04ae2ccc0e5851b0bee2cd43028d730056335c2b68a9b0c1e002c3588de9156a0b5459780791f7a2cf41d5806b098a3d64018802d004e00cc05785791e0e3e4405d8677166233b431887c9024e1624740861d09ba174c4ed8edd015a2abc7498e8b06ba195425383d504a20c0a05dcf07166e2cbc59e83ab1eb239dc2c9851f1d8e0f8c3998ec719ae2cbc59986051bd2357c5988ced0c621f240938e7f0c3a16ec32983b2815f01e4055806a815b3dbc31c83e11dd20322055c4c507822cf2054ca6b137226da04fc59b015501e659b8725167a01ac31e838303fe00b40e58031037a2ccc0358b3d165e01e478389591d8e18f476e8d5f04ae146c2fb8b350c0a35cc66b856d1536183c00586b11bd22ad416a8b371eb2009c6df80611d16027c1d0881d11e21ccc6d58b63107a2cc4676842f10ce1a5c09581290f9216245828e8114be271c1f18e930d8a2c2c55789eb11c23ba40b3409f80f201847458dbf016600b40e58031037a2ccc0358b3d165e3c1c763863d1dba357c12b851b0bee2cd43028d7319ae15b454d860f00161ac46f48ab505aa2cdc7ac8677166233b431887c9024e16245828e8107c63a4c3298ee90d962384308842f10ce027c598863d10ce184444984c5045a1a6c3fc810500c618bc254828b051e04ac3d9823c813f07c42fc8dab015a18b44e389eb02cd023641a823e80f306f46af82571666072c28d85f7166a18146b98cd70ada2a6c307800b0d6237a455a82d5165e01ac018802d004e02cc33b8b3119da1f2466b8b330c0a37a46af81270b1201e45998b37110e2cf411688550c7e12bc308859b098a023411e848b020901e63028cd71bd2049c7838b2f166e015c59e83ab1ede13147ac81f109e218442d48e810f26187426e809f0cee17e405689c700c23a2c749849f155e3b1c3258ed10bb2276c77586c71cee3bfc470859b14d623e4369823d00f2196400e88cb1ef218ac7c8845313f6043204fcb2f0c221e4c4b18b3703fe0e8456286771662027c4ea88f106e1027e59787e70632054408088a880d72cdc035873903fe0fbc7838b370166027c03580a9033e37a40de8b330396357c12b851b0bee2cd44078ab50cce35cc33b8ced0c0a00ac66b8b31165e1f2409385890c623a0430e84dd1f7600c40168027006607fc7ac80af1eb23c1c59b80b3013e2d0403580a9033e37a40de8b330396357c12b851b0bee2cd44078ab50cce35cc33b8ced0c0a00ac66b8b31165e1f2409385890c623a0430e84dd0bf208b46df8fbb006200b40ff85d31f2202ec33583631dba36ac15b842f1d1609cc4f58aaf0c96152456540bb9eb23c1c5988031005a2cf47b783ab097a276c76e82b7014e1924082814d025604a42bc84d705420a6c0b940af9cee164c2dd85af1d8e192c7688eeb0d9623840578ed11682256459b8b350cee2cc40158b2f0f921ce42fc8883111208b466b8dbf19da3eec3028de91ae619ac19a8aa506c61e5c12480a71dba1dac28e88e71b56) (q (ReplayFast.packedGroup 6 0x241c1cc446d967a0604236812501a207a2349c8350c6901b62c2806d098113c634981b702750bde76e877305ee1e7452e8ee5045213c2031c0a700c5011e0488745008d1a664c88edc86c328441b0454d88020ce42a6466b89ca07da2d6cdbf0cd6154215ec2bd0c6a27542a245258b5a04ac2928318841304ac104469788620a0c66b871919d904ee76e8ec70ee60bdc09d87aa8a231444554420980820f7457941c9839208222e5cb3119da1f24348426b86fa172a0b9cb3d09ae12f41e8826b02e50bae59e8b350f3a064c0eb82eb00361ae4159852d03160f42349cec701ea1e8c1d9cec70ee60bdc1d981d68d1f2c3430e46838d062cca28bc4311ae62cd434485168d1b253c4e4468799da0a0c6b98b35046e145e27b87d9109107e628b81f88d071abc3fd4681830e1362338cedd081229ea335c2831ae62cd45998d5f0c0a2c34424466794ae1ad418445f18de20cd2207cb4112b22d0a0b3cd5f04ae2ccc0e68b0b137605b40b3840f0ec1110648888fb13910436360851f02da059c220810c882b13142554163898e1d040b1411587f2105408a850a85af3b1c16b4407880e16ba2bfc0f507c6238436982ed058a0b6c2d785f11449078654181e103750b3e2d785bb0c761e6a129ce8b13c21e8c0e6857f11c21b4c17682cf05b616bc512825311f106ce76381bb1dca06ca1b2cf850c760d9232cc1bb0cab3b9418488f90ca70bf44688363158e0ae2325c0c50949010e02187aa8c8f23e42e8ca250b5d08762c6821d0ba1128647c85f485af1dcc17b84a105ad18ee23b8f58801709d400546398bfa002a316c3c90bf9122e09885fc8147028c217848a84a71dcc17b8ef11de61e7477289b904a5189e3fe8a848c3b04042a841b39d8e06ca004c9e9001117c647c877305ee12842f846178ea62a0a2bace8b0aea15ec58787a28bbb3a2c54385dc899b15f409f4357899a10041ab44f189e22a0a231c56f0fb615fa054ce8b1d8e1c3c3768ef10f3a02a434e41b99dca27fc0dd41b3836606e423141bb9d1606ea0d9cec711a206cc231ce8b08c5183e1d58f6d0f3517fe51286d705820b1415b85bb0d1e1e6a2faca250dae0ae62d782b9078117c62be813f1dc917760858b0f0ab912162428b0f0ab5175e3cd85ba8bab0aac4ff42279b56089a2e5c401022d09ce136882d1d0209ca1e4c42b079210c2098c2830a0e04c2205cf8b081516ee7c58b2c85733e2415c45af9f122cb22d5cf631ee9165e740861c85833e4416042ed9f220bb22c9cf910d410c0658a83008aff18ec18043e387c60c022bdcb150d8915d631d86c48adf18ec36342898512183a2b3ca9b0c1d15762d7864a8ab716bc7694485955e3b4a023c047165d089e1138484876f0edc30b4387900a0e1a115c3b704550f2e1e58b408557165c040401380260aaa20ec41d166233b43e48288854300441504227837e089a1b3c2d506cd155e55a836b06cd152656b8aff15a9151e3a0855a8a8b2be4404453395160b1a292c33f10fd148606785328a3b060416e4519967e16943a082948a2f207c3d64387870e2602213c8f114a506fe0df843082733b74204877282672cc4213813305f204e409044fb961603d40b68167150202b227bc2891b8d13c605687a289bb172413344db8c921c9a26cc35d0c7a14e2260c59b00610a366d58d5f051a15421d1c3a3038904ee7728157150504e67c08f830aae29cc2ae813902750c8e7ac8f9106463c1c4d744b39b7e10bc1e98692876f166c1bc833f07ae0eda257c5ff16810f2e56c8a64855b0f2c5a041379b5629ac0b68157138e0ab409b413b82762d2a1e9cd7307a62cd209bc137059512a628c85210a0912866d5879d14ba10bc34c449f9d162ad44f081510aa1126621782be891711e434e43d39666357c30283d2837706ec768425f8dfe097a0efcf8903bd0d3e7b1834e890b154434b87d9051911e6745817b82f60b2a23bc3ab11bd118e46880a30f3a2a2434e443188561302211cb4112d619ca20bc5fd101d104e0fb850b08c5077e19981de87ab13ec1ea440f888208c21f0ca6b0d510f261e482c887730f6424983b887ab13dc2c243239eb20c8a1e7cb4115fe175a1ccc781075223340cf432386461ea434f82b707320b121e4c68104610f0615b82c487673b944a38a82837f044c34081be873f104c20789a68733102c1cbc6d706660eac7b643839ec20c8a1b3ce8b0d822c3c28f43658dc23e1a1b1c82b0da90d3e4158f7a8667196436a43238cb23dea184ceeb1e010c0677486c885ef3ba478042f58d5a1aca178c5f50d61002e00586b085db3eec36d42db9f761a8a160cfbd0db50ae67de86a4856f3ef435142ab801a2bda150c401073d0a6e0d3842283cf19740f342998c8e0b0214ac7f1167d0a361808289859215ea082cced1abe044c66b8104850f02243088a78837f06fc559426187c61b1a129c5171da1092e39980c711b108fe1a185468473249c605892a81e71ccc079815d8eb22cc20a4c00b08ed03ce079881d167a01c42f140f38e662cfc5a0836916621c0407981490cf60b34130815c842f335c11b40f38e662d0459f8bcf06d22cc4380874f06262d04197825301e5085625084ba83cf168c18441e187da0fc414c41d1852a0c0a0e7c9ff13660a720afc4db02bd069639d81a4832f18440cb823c839b) (ReplayFast.packedGroup 6 0x21ac0798b350f5e04f41d8808d0de6206440d853716ca23342a08a1f04f60fa206fc3951d8e39dc59b825d1bd203cc6b98d5f04ae2cd459986050462105c55a851f0bb22cfc59e867719da16b40e682611d161e8c03e895d0e4a18c47838f6f03920e1c2298b3113ce1e3457c863f10d61ebc06f837f00760ebc4ea8b6904e2206445c85f901d20b743d8818b0c46287448c40df80fa11544ae8b3701e62cd459f8b3d09a219dc06389e703ee080c46b86e516d2170c4ea89c3033e037c466805b075209441f984d687333dbc59e877311f2289436b82c1058a0adc2d785bb1f061e7c3cd85530c4d09c64f38af9166e2ccc43587af130e1d745b4839913361ec440c86230a6617e2069cb31018e279c59e863f166e07dc101818711ae1b945b4889b01a605042e189c3033e0c6452280de83932cdc59987af103a07c437882710e7207221cac3f700f90e1e09f813a861319d419242f7967e137c27642c78272076209dca5711f20bf409d863b0ca90af64f3868c83df164c0f742b98b5e102c7c281ee80fb01f459f4035800a00d214ac8f9144a098e2d783c0810f33b46b98b351bd216b4043407d80fa2d04262806a848b39dc7788ef30f3a29744dc89b3053a150c4ff833303660e0c15c421b95063a7c1f8877d0ed210e41d241f9966e03cc6b984311dba3a2c763825d1cee37a46df84170d0e2ad424f85510a3e0f8c0ec88e1094101f61888b3f00fa01820f2cde90916203c55a8b3701ea02bc344872519ad021e59b857d010d01f659f807d03b72cf430f413b8ee623e451285ff0dae3b941608a83058a055c4a382b703ca16ba08bcb370cee3dbc73b8a250dae0b0416282b70b761e6c0d980878e4a18c203ecb3d010e2cdc163807d03f2043408b837d0e6604ec5984117966e224459e82c700fa021c0fc810d022e04ea0ecc7a31dba13c209dca5515ce019a086cb37103a2cf41d58f5901e635cc59a802b19ae18b42188e8b1ede3b1c12e8e771bd218143d7867703e2203c1388dbf046e222455a8849015e04344f0849f0f46118c0ec88f51e0e238436982ed058a0b6c2d78a2511f204ec2ec83cf06e2295c4e88616827704ec4a382f683b32cdc0798b350056335c2188d730c5a203c73b825d1d1619dc11b810d1bd22ad44f08ec70c0a36fc424849f015e1e8c2318ae912b2207459e83ab1eb23dbc0ec8ef11de61e742ec89b9136e0bdc1ca41d9966e03cc59a8cd7086235cc316880f1cee09747458677046e04346f48ab513c23b1c3028dbf1092127c05787a308c62cf41d58f591ede076459b80f3166a335c2188d730c5a203c73b825d1d1619dc11b810d1bd22ad44f08ec70c0a36fc424849f015e1e8c23180c71662152c59e83ab1eb216940228f6f0d323c1c47086d305da0b1416d85af144a23e452b8a8302da0b8c0bf41d98ee60e520d1cb3701e62cd40158cd7086235cc316880f1cee09747458677046e04340578de9156a031c5988ae912b220742a58b3d07563d642d28045097a3dbc76384ab03b2076c161817f0d323c1c129417f870e0f1418d834708b9056e59881a2811b2cc4053822d05ba033c0c087510632229c0fd407d966e20744ac807d0ce60d840cf407d966e2cf44ac8ae90c9212f433b8549166201f40ad86f111ea0b9c043802b058e02342d28045018e1ce437f817f033e080c202417f9162144c32d82bd078a11fc14a415b80fa0b9c59e82c70a92023459b80f3166a256425e80570cee2cc42d280450c9200ac13385fb0b1e16f40ad83470de21ce437f860b043619f40c5824511360be40bf86ef04c6173a10dcb37018e021c0cf8b650a26196c15e821b052b0d7c236831880fb2cf41638549011a2cdc0798b35103a19dc598864900fa182c14a8b3d147a0c2214ac5f90f7e2bc203ecb3701e62cd440e84bd00ae19dc59886490bf617e403e867d155901f659b80c700ae19dc59880a7033e000403e8518811b2cdc0798b3512b2207402b86771662029c2d280450c9200ac3d781f1045a031c39c84e506120a540ed82450316060449e8737143602322a4c549084e2cdc4ac8b3d097a015c33b8b31058e19240cf8203061213e6133815b09f2182a2a4c427166e03cc59a8b3d0cee2cc432481f10de21ce43c28aac86130c9457342c7966e03cc6b98b350056335c31684311d163dbc59e80871d8e097473b8de91666357c3028677101e0b440568631156a043430087a3039a133423182c71eb20eac18481f9967a07e2184c5311dba3b9418480a985a61b4c17682c505b616bc51280a90e1d14c659e83ab1eb23dbc2ec8a57072b0b4c36982ed058a0b6c2d78a2506533c1c47c42c7966e1ce440e86f1167a25645ab81f980ae16a20e4c959103a0264599878d0dfe222443587af15d2109c4f3854903f21e143e986230cbe2a2c54788c7072a0b1c19488b901d207f42b481c889a708b4053846f0cd5103e06387251015021e59f8087078e0c4659b881d0196103a043cb3f018e2cf4298859b047e166c2698087062114c659f8b3d0d4a14c45a046a5966e2cfc4ac86f10e7214c421246a39dca1954247832288df2cdc0798b3500aa030c23746a187be2a0a34fc44d0c551a6e094817287e701041f983ac882b105459f40a981523bca2c7cb3f0b2a16cc2c7439990fa2c7a1c2c37113ce2ccc43587af070a))) (q (q (ReplayFast.packedGroup 6 0x118c47080db00fa011c59f85a5008a045c02588d50bb2279c03a8f5900fa02347838e77166e09746f480f31ae633b41418417156a147c74589e1166a0e5476380470e4a335c11b84fb1b7e2cc43e485170aa21e8c23188e10bd22cfc330865d0bbe17cc26280c701d2295c19483231dca11642298403080210fc3a080f906660b0416282b70b5e28947b68675023616947b68457166214542d9852915a21414140836f067e078c08c834d0c55046e1928996822f100c20087410f99036e76e81d91126100c20088f90e82045c1918ee515060fb41f8816d02ae1df40c787e31696036c252411784661f8a07ccb31154a04cc24984bb07d625a42b540e9898a086a046cb3f00960c442e34075966e03cc59a8afd0097011c1ca807d166e2cf47b780751e0e045c59b8733008e2cfc03e8075080610043a08f071dba2cf431f84d11ede0e547638e8b166e097473b80f31ae62cd46f48b3119da0a0c20b8ab50a3e278404685f30e4a335c11b84fb07c6046c31d867506261cf4235804b01f203a432a411b9d8e39dc59b825d1bd203cc6b98ced0506105c55a851f1dba2cd474589e1046e13ec1f18dbf16621f2428b855103b223e417e87a31ede2cf40fc8f811f061e7c5b78398822f3d641d580990be61c9466b867716621f240fc40f99de2297c21e854080eb19dc59e807507563d642ec8b3f09a23dbc02385a5072a3b1c6df8e8b00fa2cdc12e8e7701e635cc59a8de9166233b43e48283082e2ad428f89e1011a17cc2ef87251e0e115c66b82370a2e13ec2a882610f46238436982c1058a0adc2d78a2511f2295c54189c705c611f452a838c80eb19dc03a4099967e100c20085190e820c2203acb3100ea2cf459f84d1008e01f404c808d0bbe2cfc2d2804514aa1f340de8336811b011c03e8b3d167e295420184010119026659880751d1639dc6f48b3701e635cc6768283082e2ad44f0825d0a3e1f242ec8b3d0c7e2cfc2688f6f008e0e547638dbf00fa2cd43d780c701321c9432e86611e0e335c11b86870aa213ec3d1826101d204ec22c8403080211543a084830cea0c4c19281ff08d6151c02d85c308ea148440d86f3045a034e031893a81332cc40638b3700ea3a2c73b8de901e635cc6768283082e2ad44f0825d0a3e1f242ec8b3d0c7e3dbc02383951d8e36fc59a8f070e4a335c11b86870aa213ec3d18261013201f44ae8b37008e2cf439280c713ce2cfc26885a501e62cd42298403080211543a08519064a0bfc47a837f040613540f182bd01a627540cf80f90edd026609d809881d339dc7458b3701e62cc43e48dbf19ae1a1c6f485510f4618fc04cca831d3e3a841718867126a153a03acb3d0c7e2cfc268804700fa257459b80f3166a00ac2f984010bce109c1778075166e207459f81f10de21ce40cf822d01321e141018307011901d639d80e905ce01d403e8b3711ea0af40cf80c713aa080c1bb8073064901d628c82670b1e080403b807500e615cc2de878504ee0cfc0c58119050103a659b881d167e1ce40cf80990e861e1410185f9031608b42e6808d864a1462023c08d1eb22cdc0798b351666011c1888e8b1cee37a46b98d5f04ae18141188417156a278412e851f072a3b1c6df867719da16b43d181cd08c6045c73b8b3704ba37a40798d731abe095c59a8b330c0a08c420b8ab50a3e3a2c4f083951d8e19dc67685ad039a1e8c2318b31011a3d6402383110bb200ac318813f14ae0b4c78380e8822f3b740ec872505a63c1c66b863111f2172c09f82451dca0c8a074c8f901d239dc7638e8b0f4604fc59f84c50b363d6403e83ab06660b0416282b70b5e0e0c46886a9087e29ac0ab8779032d03a67b68a250dae0b0416282b70b5e16ec7c08f830f3629fc2b088d10ffa0f82046cb3701e62cd457e80479cee2cdc12e8de901e635cc6af8257166a2ccc3028231082e2ad428f8395167a3dbc0238f59075602342ec8b3d008e0eac7ac863f1ede3a2c73b8de9166e03cc6b98d5f04ae2cd459986050462105c55a89e104ba147c1ca8ec700fa19dc67680c70b5a1e8c0e6846301d23a2c3d18b3107563d6459f84d116663b1c01585f3080207c4318822d027e295c16986d31e0e23e451285af0b260b140f58f850f3606cc22c8453080628f408d81f7005a23fa074cf070e4a238431886d3027e0b0452b8294811b3c1c76e8e8b1bd235cc6af8257166a2ccc3028231082e2ad44f08b370cee1c9467680870c6216b42ae846303b206cc47088f9158e1e6c1b182b8808f02347838edd1ede3a2c73b8de9166e03cc6b98d5f04ae2cd459986050462105c55a89e104ba147c1ca86770e4a33b404386310b5a15740d981d908c623e417e8ac70dae03a459b80f3166a2ccc03e895d0f5e19dc59884010806224c3c68af9167a18fc4358b3f103a17cc0f886f1018e1ce41168a3d05ba033c37f832503ee062c0c083170eea105437588f10e7e166c01687b1016e0ff42868835113a011a074c11701bf0b0431d8262811b01f42008403167e166c06f83951d8e39dc59b825d1bd203cc6b98d5f04ae2cd459986050462105c55a851f0bb22cfc59e84d10cee33b42d681cd04c23a2c3d1807d12ba1c943188f071ede07241c3845508a60d1c069827113aa166c01d8b3f06fe07fc59e84d10cee18fc03e84551666031c4f38b3d166e) (ReplayFast.packedGroup 6 0x2ae39d89e711d6067c45588cd1392241c1d4402d966e03cc59a822d110e00b4117807d0c82029c253846f1646014416e80cf017a144418982030c82033c288895d045a011c59b80ab115a092c0fd835108c211fc52440ab833e2cda043c3df0215018e1ef857a805f19842e284ac805b011c59b80f3166a00b403e802f00c608bc1168887019613147b680a719da36fc3e48de90056335c035868712ba066c2a88b37008e23ac4e789c9018e21c40798b350056335c7838ec71eb2190476e85d31ae605246f48283082e2ad41b38e8b160a073418088e1010e1314320864b06e9021e7838dbf1666357c3028691010e289447c87730cce3bc47798a5d039e06ea043c6d705820b1415b85bb0b5e1e6c7c08f8304fe29f42af8a7f03260a740dc88d080c700b407c402f805a03e426880a70c822cdc0798b35110e08b4065802f0186018c16e82ad0c221fe43178661049a0a2c3d984a8805f032c017402d845a2cf403e80a709ca00b44e6846f062500be11680a709ca037a016c07d014e2cf42688b3701e62cd4443822d015e00bc2ce80870cba198401680c300c603b402e8861024204b40b985c90b66180c055402d805a03a2055c7dd08ae03143154087805a02aa017c087015e00b47ac8ec7166e03cc6b98b35029237a44438ced0506105c55a83671d1601f476e80470bb616b40e683e300563c1c31888e1150e01d41d988f8805b011c1168b3701e62cd459e807d014e1344443805712b2066c05b80b5005a00bc061840d0b0e04842cc862f00dd02be03e80a7167a134459b80f3166a22244418887045a011c0a788bb01b6197433080af01860354076c047139e23ac33787c081ab02dc02e88610242016c096817300de170c2d9820d073a08e41af846710b6257406a40af810e02bc074c22d167a029c27284d101bf0c4c03540db810e02bc05540b5845a2cdc0798b35014e139431f88870626204c060815a815f011c1168b3701e62cd459e807d014e1394443805712b212dc048819b016e02a4017802d082902a6053826e810f19fc59e407d808e276a03bc6d701be17fa039cd6101b501b64e4898703e6113a023cb3f008e2d0459b881d0bc6018459b8733167e021c2d2804500fa02a4074806d06fe160c03980af0f9901ce208811480db01f4036807300ee2cc404384b1005602d44138277166204a405480e9015e2cdc0238b41103a178c59f80870b4a01140b985790f9901b659880e9010e12c4057804716822cdc015881d0bc62cf459f80c7016a1694022817103321d1c03681e8816b0b8c04340a980fa03b403b8e77166e09746f48047168203cc0158cd716621f246768d730c5a021c07880e9015e35841448ab50a3e02a478388f51eb23b1c40e85e3167a2cfc2d28045022e27541c483711dba02d409382a705c60664018411781da021c015810d808a1c2a076c08701e203a4057807d01522cfc1bf80ed0b4a07dc3a082a2815f2cdc0238b41103a178c043810d167d02a60638e77166e09746f48047168203cc0158cd716621f246768d730c5a03a459f808701e220742f181a31ac20a2455a851f0b4a2cf47838f591d8e0eac1ac84cb1ede28ac0228ae912b236fc27b855105c605c412982c30d3205fa043cb3701e635cc0238b4116662cd46af82410bfa21ac3d78959103a2cfc12e8e771bd200ac2f18a2b010e203c39985f9167a3dbc3278f59156a2cc467686310b5a0eac28f857d00c218042ae8e8b08c602a459f859b00fa08fc51e850a81533b1c05784cd1dba076477280a881e32cdc03e80471682256459f881d07f203a42cd823f098e19dc598850b092e0fd411d874101e20e7c2c6861905622cf4037840e81d3011c5a08959010d02d673b8b3d1ede0eac12940af9d8e2cdc0798d731abe095c59a8b330c0a08c40238b411cee37a401583110e6618c466b82d1083a02bc24f81bb0a61021e59b86f10e721092023c677167e021c2d28045008e0de403e8b3701e62cd459880ef016a19845e785e9014a100c200831306de151c3a081790b6a03a43d787cc81d32cc418c85c3014e03a402d8051078614840fd8729053e0a5c37740e99662029c25380c70245036e3e68b3701e635cc6f485b11b0e0a9c11481d503a60a1a05ac07d008e2cc459f808701de0de417b8312811b03d40464087808e0f7c59f807d166e097473b80f31ae62cd46f48b331abe181412b8231082e2ad428f83f7178a3c1c76380db0be6177c32e8661179e19dc0438b3119da2a0c3e484a7014e16b40f2860108c6199c47c82fd016a01f406d8677008e2cfc32e866101f203a205acf59006a0c4c0638447022e2cfc2cd80a7094e16fc43781870dce0be426c889b016a119434a849307b212ea08bcf6d144a0e5c16082c5056e16bc0998a7309260f6413e40f9966e03cc57e8b3481d32cc42538401167a11c42f2825b030e0c4c39e820481b719dc03e840108062cdc0798b35166621ac3d78b3f008e2cc42e38b37103a0c442fc84d3167902363d18773150623e4772865280eb2cf47b783ab0be9012e29289aa808f2cdc0798b3500962a9402386bf06920a6c112404780ea3d6402383951d8e36fc03e8e8b167e2cdc12e8e7701e635cc59a8de9166233b43e48283082e2ad428f89e1011a17cc32e86610bd21c947838cd7046e145c27d85510f46)) (q (ReplayFast.packedGroup 6 0x33b43928cd7009a1f240168de91ae61a2411387a30ae23dbc2ec8dab04ea203c55a89e10aae23d42fd85a113ce10bc783863f1d8e07342b7803d045a36fc03c80df0556271c4ff8a8314d6295c35488f911a20bf456386d7016a224c16e803910221fe40c580270126181449e85b916d21be46af403d829e35cc026802d1b5609d401d873b11e20e840558de912c623ac2688b3500ae19dc676880f0aae176473b8e8b0e4a335c3e48689044e1e8c55a89e11d8e07342b785711ede23d42c785fb0b4210bc783863f023a17e40638739138628440d082e7022e00f43fe8dbf15060aac52b89ff11f229ac17e86a911a22b1c36b80b50dbe1a7434c8039096a024413b812f04b60c64306894b06aa1142055c05709a223d4475858f029e2cd42fd804d005a1684308845b025a12ac2de800502822d4c0fb83810106028449c82688077279c4b187c30e66272459889d5018e04943998b3101560c3c11689e712c627244ea87390f861cec37f89db021a057c0a7804d0b4201c40638b350c7e134410188230f7617e4173803b025e096c29a85b31276226a01dc7e701e609dc01d860b01060c32092c4d10c7e015c3c7804d01ae04dc21f87788157279c4b189c913aa1ccc59887c3029e013459a815b02b2170c2de85b302ba2ccc3d781250156110448785eb104624f43c187d506a5049602687c30e662cc40ad81590b4201c4063863f021a04940798321009a168439987c31662279c4b189c913aa056c0ac80c70e761ce4038810d024a1f9c01d863f0dfe182c20081f70406057e16c819f116103ce44d824701e504962d985bd009a18fc268812f0c1a01bc12d893b06da1124092415d818e00b406b8a5505c6011438587ed0c6a0c94297860d07ce11a20adc04d0e662cc406389e712c627244ea87c30c7e035c03c813682b301c406389e712c627244ea873316621f0c026863f09a2276c06b810d1166128c142410d818e279c4b189c913aa1ce43e1873b029e013459a818b084e048c0cf8743127a2ccc013810c829f2cdc0a4c73302b9050622580f680cb0194598413789a2166c0cb40f9926a03e2096c4d100ae0df4200854d08b6148c3054127803e006c19c84c0807b258c06f8b56804f2ccc1718047030227dc5998a55064a169417184d100ae0a44145828f004e10042c881f70e8216f42d986ef0079009e147828b05220b8c31f84d10b42015c305824f0e4a009c24984dc8247109c1d0412196820cd415d411b87422d0208cc02d022100962518b310f262d4c0fd831903ee094401287e681af04ac06b409996662cd43028d731abe02646f587330e4a2cc46768cd70f9209b204ccb33166a18146af82570a3635cc067861d0131045e571825e80cb04ac03241158dae02d207cc1ad071603e202ec22d110e0172089c6490a3904262d182e4820f2cc467687c9037d04165a586ef07ca085207cc59b047903ce127827681e318445868dab1b7e03ac3c9813681db1c543d881fd0f2a0a4a074c101093102e605c816f0a01037e31f886681b72d044b688250c2503564078556819f044c59a8d730c0a1a3a03dc07b0bdd028e6d58edd014503363d787bf02c1031649a84c0817f1b5c53589fb016902f63088642817303340d840b78efa05041ba40b58b5616ec1b281ee815f03cc59b40ad9666357c12b851b166a18146b98de90b5a02b404ccced086615b203fcb3305c601143a3407d8b5e183c2dd4073916a2b3c400404b8e22067a016cb3f07022cdc0798b35005a1ebc59987bf05c6138201fc0a70c82117c558848d0626081c31540398b7a0a62016c03910662cdc0168039008e00fc39d8819020e206c03e4039805a17e441d8b3701e62cd401686f3007e00e4262804b12ba100c2008073008e01f645680af0de901ce0cf820300cd012e59b807100d500e659b80f3008e1f24016807d1dba00fc03f85d3167a3b1c05386411ae637a433b80c70e4a1cec6768cd7050602e401c8f070b3a018474586c10132206440d8dbf082e069408388ad0d0e2ad407d89ed1492154422681cd160a0c040258047166e0264016803f10321cec083881b139e02bc2a2404b9eb2238403a88f90ee6199c3ce81bb008a01cc10782eb040e0b8c419804a8133011c03e8b3701e62cd40168b3d0f923b7401f807f00721bcc0ed840308021d0433a806680732cdc01680c701e6011c3e4807d1dba00fc03f8b3d09a2273c0538641166a207402b895915d207c42fc819b05ce167401c8b37103a17e417381f112b2015c39284d1139e19043ad809101320e4427c40398b52100c20085e70e82115c33a858d043a0c4c2b98039018a0c6a03fcf071bd235cc6af8257166a2ccc3028231082e2ad459b886b0bf2206440e8dbf0cda176c2e98f6f167a3b1c33b802b041e0694318810513da165c2c48b0b060201841d582eb0cb100fe59b803f00e20f1a01fcb3d008e0fdc0538641166e00fc1fb80a70c8225644b781090842182a01fc03f103202dc305403f966e00b406380f3166a011c03e80b500562cf420c84d103ce0fdc05f80a70c8217e437982e7007e0cac33080bd00fe080c0da81a502be160203fcb3d082607dc20f8add06b622142bb807e817b2cf40de80390dd2061418c825b0aca056205bc4210212069205acb37166621ac2fc881d142d02be41888390bf1) (ReplayFast.packedGroup 6 0x11e59b8047112101ce5638076808f00b4023405d8f462a0c77288d10d9a2b1c04686d70c76175c0b940478126060c59b8f07008e174c74581950d8202b4566804d0f923b1c6f48b37008e174c0578d73166a3a2c0bf89db03521c9451b81191eb23b7407d8cd719da1a5c0638dbf082e145c55a8551160a073418088e1030a23e43b986671de206ec02e8073008d01762d88d61033201740898a5e834723e43668184815b00ac33b8b310e5602b20bfcb370222068c049817f033d02b60168b370e66011c0578b35166e02b44758385168106167ac8b3d1ede0eac0e940ad815e35cc6af8257166a2ccc30282310c7217dc59b816b0ace37a455a83671d1604440568b051dba102403186f3008e1ebc015873b0e7218c478385dd0ee6060c47c86cd030a2a443c68623034603843e98774830b3d641d581b9144a3dbc0c241b9866606e20d4c047012625ba0c1cb3d030902ee6df80ba82d715b42cf8b0c82cb1d844dd8de8827b2ccc6af82570a362cd43028d730ada040425940cb96660b8c0b286568167190406580b50626070c0c180b30ca102de59b80b709260da205bc5a5166e2f3c0ea802b165e0b8c041808913b605ac1f280b7027a0eb41928739068e080c0d4873b0a6e1c7459e416b8b4a06bc10f884503ea0c940b58ad3076107563f68b36839323840e441d38da6074a0e4c6d30391074e2e88172839f042c3d18b4f1d1507263238172837316bc0b9413182620792095c12b0d3506160168311168102b605780ac8233046401685e282e706140b982ec804f1b3401386a2825304a429241b58a8e2cfa0d8c4c5004e0cf205cc0b90099035e06b8b2e806b00d4026406380c615d20d6c611088a2d020d2c63f0c99042632e8108805f0c3c01741a3805a108a0d0c07909cd06660f88b40832f1a840dd4119823201320cac25d009903a66d580e8819f357c067418f9ae62cd43448226830b06141624047808e01320c2c2db004e0ada024c0491681048e0918b4080ef009c03b413b804e04ea03ac02700e90236013808c82ff0d845a0417b8be22d020bcc0270ca905ce01382c082df009c2574161804e0ab2035c02700d5057e013832682bb009c322415b804e0c520acc3bf1681052e013831e825f009c30f412d8ac62d02092c0270921047e01385c6812f025c5a0411d82962d0208bc027065d04560138336821b0b845a040f3804e0fea06fc027141903760138a1881a7009c36840cb804e0b3205fc279168102d601387488157284c5a040a9904a2d02051c0270cf5024e4ac8b4080f328545a0407190462d02036c4df09d501962158615101e10c40e380af1b55015e3a087e280a32cc405384a700ca128c59a859b094a148444d82f9061e016c0c58251023e198c02f8a93025e1ffc310861b032a1a9a013c027167d0126444833a807f0f741eb8468804f009c59e80ca807b03741324027966e01c40138060807703ec1bc85bf0c7e134406f830313ce248449189cd06ba029c21484670a42015402886950d020c4a016c02d0099009e0138b3680733bc47798a5d087a00fa013c14f009a00b42688057004e13cc7638d731b5609d46f4872519ae203c2ab8edd156a1ccc6768b310f922cd411b8227039a0f8c408842f1e0e00e41928a55030e2ccc6af86310c0a06ec3338ee511f20bf401687c919ae134402b84f31bd23b1c76e8dab1d16031c0388f6f1b7e037c26d80a302f6271c563869d022a1b7c0248a5f1cee0e3c06b4039829e013401685a109a2015c01384f31d8e35cc6d582751bd21c9466b880f0aae3b7455a873319da2cc43e48b35046e089c0e683e3102200e4449842f1e0e3a2c31f858f0076208c6df82ab13fe06ec3338ee511f20bf4038819f1ede000428c8b331abe1814051817b158e1a7408a86df12ce2aec49d84368077031c02b84d10b1e053c59a85fb009a00b42d0802709e63b1c6b98dab04ea37a43928cd7101e155c76e8ab50e6633b459887c9046e089c0e683e3102200e4449842f1e0e3a2c01d85f900e20b9c7b78935007a000428c8b331abe18c430281bb0cce23e417e80a909a2015c0a78b350bf6013427988930b42163c4ac80790e662cc401c803b0bf2204401e80010a322ccc43488750e4a0b9c49a87390de225bc04988ad139e298408b8877056a01b2049c1370126166c1d180d6815339dc0d98ac7022a36fc06f89c7126100f62688057029e0134016802709e61c944ac873316622cd42fd88930b42163c01c803b0bf20b9c49a86f11d8e35cc6d582751bd2335c40785571dba2ad467687c9046e089c0e683e31e0e3a2c31f811d0406024c5308dbf01be271c16b88f905fa00f473b819b0a5e22ec4ef869f0151024e30884ab000a2a6203cc4d100ae053c0268b35112623d447988f1074216842fd858f0cee2cc401c807905ce17e4063803a80f3134402b814f009a00b401384f31d8e35cc6d582751bd21c9466b880f0aae3b7455a88eb166a23cc47883a10cee33b459887c9046e089c0e683e31cee3a2c0ec8f0711f20bf405580c7007b33b43928cd716621f240168de9044e10bc6d58f07126a047403881a11ede037c4e38193007a36fc2ea403d9d8e3a2c0d98ac7017d00ee598822d0ff2034a013c89109a2015c279803b11d639dc74589630e7623c41d084d1029e2cd402b80ab0cee)))) (q (q (ReplayFast.packedGroup 6 0x2db407f816e826b2cfc26286110b36182428089d902d204d209dc04d05be0ba446e8b3f0c22166c3b18465167e166c30484c513b205a44fe8ec7026b00b40268b3f098a184405c867716620c640a3802b00a72cc459f8cd7055e014c01a816e80eb23e403e40539eb23c1c0268de9005a36ac1718d5f04ae071c676880f156a0dac14685891cee03d407188e1166e2ccc74587a31506199c47c805300e9033e0678b32814b166c052413381b61ce40bd40db865a23bc2f686f10342036c04b8a1b12e60af2066c0cd0f5e241203ecf5907060e5c03e8172822304444fa41299dba297c3b9411385c628b451787e90f31038e1f187db04c100f6071803c81f7031c39287e681bb27544e985ce81a719a44e480c7043102d602682228147028c59b805c8147011c6d584bf02ba04bc4ae896f13de33b428381c7009a2cc43e48b370e4a335c40789db1dba031c7638f591e0e2cfc6f480d5156a028c598804d0e02057a051c18f039a0f8c47080a3008e18443c9804c8147028c33388f900e9028e676804d16621f246f48cd7008e063c0dd807302520abc519405d80ba1ccc029405d967e0134448881115da02d4012805d01460d2202ec05d15d902d657688910eb20d2402ecb3f01361ce402980690986282c44883b508361e0c59f84d10eb22cd455283bd00ba39dc475866f12de272c42a884f13da0f34159882901a61a1202ec05d0056335a02ecf07008e36ac6768507038e0bc44078b3f00a637a455a8367016a3b741178ec711221d6428d80bb039a0f8c74582c711f21b341da864110ce1ce403484c31416106c0268811040636fc247842f0f9202044ff81b304d605bc1b1873d02e616bc1a78855166a18145528d73008e36ac74582a900ba1ff46af893081a72bbc1dd40b5967e014c6f4873900d2130c24780471b5633b428381c7085e224402687c91e0e3a2c4a789db0e4a39dc66b81bf101e035455a89e11022143c1178ec7033e0ed4505841b1b7e02ec3d181cd08c6026c43380b5166a35cc0408aa50c0a27fc0dd809511f21b3442a82b305521ffc3fe8a6b11020d8c135805702e6357c2d785b9069d026e012811e80a72cfc02685a11122031c06e82f305be011c308828f16a61de404d8089098a190408b80d3026a120421d8115087a1984012876304a2014c3fc85c90a721ebc0c5849481bb224459f80c7008e1314392859b0c22013432080d3000a1984012800f16a604dc06e828b0522035c29d86ee800b1844262881101a604541928025000a290409b40a38e0212e43a780a2816b2cfc26885c1016e056a04fc0b50802204404f40b7804a053a04ac667004e04fa039cb351ae618c2036cb370e4a335c6af82c91bd2011c035cdab017500de01b81fa80cb2cbc1718011037a030c1c6809480bb06f42d2832508d6267402d83fe806f2cc418c81f70e7a00dc349862a804b0094013c22f1d8d009659b802513b639dc7458de9008e1c9466b8065156a27846d5842f1b7e0bd41b3804d1eda19743308bcf1e0e01ac0138b37004a1c94026865d0cc22f3c022805d035e01b405b80fb0b6e24ec089406b9abe0b2405d87a3039a118c0358bcf00e616dc2ca81b106fe072c2c54073966e00944ed804d0cba198408981b106fe0502035c89107a627fc0f0866711f21b34308879300d610fc3bc89c700e5044e32088930e9903ee2d2804d008a162c47a8325018e0af44ea870a815b04ec541816d02ae032202ecb37004a276c73b8891009a3c1c40880471b5610bc6df82f5166e1c9466b80651bd22ad41b38e8b0856146c05d87a313c207342318b350f5e18146b9804d1eda2cf45e786110f2601ac4fa8401138e015c54187ff0cce23e4366805d046e03ac039ca6b0d522204039405d966a1afc443831c804f2cdc0268bcf01962244408805c804b011c5e7804d004a009c59980cb017a013402ec06b0802019a012c047045e3b1c0268edd1b7e3db459e8de9166e19743308f071b5606ac0d3800112ae1ccc0348725166233b47ac8cd710221f2428386110f2601940df81c7156a035405d81cd07c6238402e85d30886031c01280470c2201343c9822f1dba3a2c3b982d70f3a297411b862b036235ca012c8f9144a1b5c0b985af1662029c0268f811f0604cc2af849301ae009202ecedd039a0f8c7b68b3d1d1639dc04682c71f023e0c47c8a7f03261ff402e4027979e19bc0238dab085e36fc17a8b370e4a335c0328de9156a0d9c1178ec7009a3b747b68b3d179e3c1c745861100d602b42e988eb0e66273c0cf8b3119da1f0410183b50f6a1f240df811501761c040e68d73010208841f1823713fe0b5c0dd88f90072009a056c047179e01ac2008611029601343c98dab085e36fc17a8b370e4a335c0328de9156a0d9c1178ec71dba3db459e8f071d1639dc4f080ad16421d046b983d302ce04f44ff83e3058e06cc0dd88f9158e009c36686d71de23bcc0c98173137206dc20340ad8c22052c59b80ad064a080c0cf40ad9bd2011c59b872519ae019455a8e8b1cee2784308804d0f2636ac2178dbf05ea0d9c1178ec71dba3db459e865d0cc22f3c78380c70e661ce40cf8b3119da130c10183b50f9206fc08a80bb0e0229043d181cd0102088452f856b08c607840bc408d9dba3a2c0e682c707c6072203bc3ed07e2055c0b6843508d1) (q (ReplayFast.packedGroup 6 0x2cfc268802f000e39dc33384cd0c7a03cc76340398596156a009c007167e166c2d08497047e004c1824035800e39dc017857d0c0a1f2459f802d1b563c1c7b68dbf085e025416588f905fa121401d84c500a5000e59f8003013600ac0168dab1ae600e459f82a7008a0b8c00c8a5501d600d405e874700ce0c941504039967e1694001803909a200b4171861102e201440644039967e026a01acb3f09a200ac01680070e563b1c0178e771b5635cc13a880f156a03d41d3851f001e17641308f07099a199c47c82fd166e000c31f8a551d16027c449866100ba3dbc01d888100ee29aa019cdab1b7e10bc0b2402f9bd219dc0168dab00562cbc66b81070175006610b8b2e80131dcc0e4400793b6003a001cb3f166200b400280ef0082003c4a780070c220e4c45080bd1d8e024401e8003096a28a451086990426263c52a84e280072cfc02085a506f2003c0168611098a02f401f80030b7e00cc09740038082003c59f8b31166e00b46d58ced0a0e071c00c880f1bd22ad40be80050726253c00386111142024425a899b133e20040178035133200f45188a2915de033408982e313ee17641b58105168e35cc1bc8f07167a3db400480ad007201543d880ed00060324052820b0d5e1f4202acde919da00b46d58d61161a03aa020c059166900ce0da80e7006500be6f4802d00d5001e0178379005a27544e789d30df2042404e8b2f07ae0f6c01f82a5008a0b8c303860d01ba1fac04482f9000e07ea01ec3790b4a00f417180450b4200bc002809101121fa438f834706621614058884b060607444b2403d805a00143038291007e2a7c04887e90e3e28ea01dcac70dae0b3c0b9403981fe15f201ac0f501fd009e3d7894d155a239a007cb37001d00962e982d680332d3c141400f801e224200bc3790b3600b43088793000a0064223804107ba05541ea803c801f01344088b3f098a184400b8b3f1bd201343e4873319da00b401a87010e4a335c0c78027000a2a44066805502ea05c40398683167e37a4026873319da020455a8597005a047c2838dab038e0bc416a8589006a003c38080c3004e174c06684c5000a11dc3088edd1e0e037c33781171d8e066c4b78b0b01c6009401c80a70c822cfc1ae803b1246248403d8520807301740dd8f6f007205e2012cb3f000a2cf40128aa500d202e4491842d033d015659f802d023e00d402680270b361ccc2628611090e1e4c320866f014e0a3c0cd862b003a0cfc02885091526009200bc0cb00ce005a028c33f0a7e142201ac02d009a2cfc2d084c50c220014392811f022a1984101816916a6031c0cf828f051601a459e8817030e15e41b983d10ec6124c06b4027967e009c01a802d009a204459f83251cee37a43998ced01022ad406680a300b63db47b7863d04d62a9403381f70e7a1c0405c801100aa0084028805c80ab2cfc026802d019a37a43998ced01022ad401a8e770146016c7b78aa510223db413581f70e02019c39e80b9129a0aa40eb802b19ae35cc192800508ee184476e8dab1e0e357c06780f500e613343b98ee511f20bf4468836302e616bc1a786df0d3a0394253805508521e4c18140e58c0a00b474580f0817308b407e805c814701341d3851f005a204459f8de91dba36ac5a383e31de23bcc3ce80f5137226dc58589e11d162d3c1ab81dd019d02060168dab0a0e071c407405b806a39dc399802d009a33b43e48b3f1bd2131400284770c223b746d58f071b7e10bc3c98725022e045466b8701031e020407a89ff099a05e4778879d14ba10ec315401180221d0402b852b0f8a1ffc02d852c806b2cfc016811f0cc218440268169090e032c30282031cee0e9c2d08dab0e6633b428381c70f9237a4262800508ee3b74783880f0e9e037c392811705220a2c55a8d730a363b1c66b851f026202ec11b80e301d6133400986ef033e01a47b7848316b205e2009c661005a18440b4848701ee0edc2c1892f0049001659f8013005a184402684c50b42166c59b811f0cc200d433b8b31018e1c941798025000a03e40b48b5309260a2c23240358702047c330859b005a01342d084c50146004c3088811006a129c109847302d2126c0e280b90a02121c0488347067e064418c81fb041205dc07286ef169608ac1cd847b139e19bc4c240758cce01d2082c51f01ff276c73b40a387ee184459f84c5022d014e783888101be3b1a009c0c7167e13140098611002f005c00881148067276c2c240138cee01340168b3f0c222db45988053002600cc01a84a703ee05a4051848680672cfc019809a8147111c25140539662013459f859b098a0cfc281855502a6156416f82e9023e19840824033966e19dc392804d005a2cfc26286110172166c05180330a7a27640a389fd1d8e0ba416f819d08ca05a43048b310632014c1d28e9e8147198431b81248067013409d8493005a2cfc26286110172166c5b680a31d8e0d044238343028a05a401980ff10ae0c1409b848916e5028e02682e905be237409d81350286028c09a804d09262cfc2cd802d098a1844277848700561f9c0208526814704f4019c02d009a2cfc308818d0486166c0e284930066028c1bc83b88147028c1bf816e814701340168b3f0c22063412180330b360b8c59980a3075d04f60268b3f0b36071416f82e911ba04ec09a81430926) (ReplayFast.packedGroup 6 0xafc16a80050002028c47880690e6619e473b8f59166233b400c8347008a147c3e480a700660aac07a80e311c200940068083018202b445080dd104e173c06281fb046a027c53988351eda193c76e812904b237a447c837913fe28940d98016804b013473b8ec7166a2a940b882e30b3a3c1c3a08057146a18146f480eb099a199c47c807d11020094314823500aa193c76e80271dca06cc468837900850096026859d09fe13f426480d103ba0532002c04d0026008c0018b35154a2cfc010801d000a017452188a10106031c39c819f0e86080c3cb804d166a01140f683250e82015c0fb80670c661ffc3324005800a067a011c079005a067a010c04d003a36ac0018d7304ea357c12b8b3516661814118880f00162cfc3928733013205ac7838cd7166233b407487c905aa16246df842f09ea37a41398597004a118c0158f6f007a23e417e80211d8e065c01d888100c211e2010c04d00062cd45998605003a36ac6b982751abe095c118880f02d603a404c873316621f243928cd719da36fc27a859700160b542c48de9085e09cc0128463167e00ac01e8f0711f20bf47b7803b009a00ac39c873b0026008c01f8de900062cd459986051b7e00746d5873319da357c59887c91ae61c9466b84f5167e3c1c04e8dbf085e09cc0108670807b36fc21782730042199a015c0230e721cec0098035001e01a402d4023809a000c6b9801d1b56002c13a8d5f04ae2cd459986050462203c0b580e905aa02642c4873316621f24676872519ae3c1c7ac80231bd201cc6df8597085e09cc012846311c200ac01e804d1eb23c1c0018b351666181400e8dab1ae609d46af82570462203c0b580e901321ccc392802300e6165c00582d50b1237a46df8ced16621f2466b842f04e6009423188e1009a1ce439d873316622cfc7838013011e2294020806b013625e40294041809a3d6409c88f9008201341a1859b097a1304293808a80833db4512839702e616bc2678a72807b3b1c0cb888100e900ae026801d00062cd459987af002610bc39c873b0056024c6df8de90e662cc43e48ced0e4a335c3028d5f1b5635cc23c82cb1cee2a940248041009625bc3cb89e512462302011c04d000635cc00e8dab001609d46af8257166a2ccc3028231101e05ac07482d5013216243998b310e4a2cfc78380c7167a12f4039803d011e0d0c4238023114a090c04584c0807b165c59f8ec702a2038c03081bb0cce068a011c4bd0c4a008a012c0870bb9008e026849701f100866df842f00c211e4242401d967e011c08c8060802f1e6c04040099ede3d647458edd1d8e070404683e31cee00940d1400391221d6459e801d002e000c026801d000a2cfc39980591e0e0c2c0578759167a029c1a5872519ae3db43808edd018e067c0878de9000201a452f8f5905f6008c04280211d8e29cc0044003812e000c06d401d82922cf402e804d167a007405781ad01521e4c02680af1b56004c59f8b4f0e4a335c21581c7167a224418580a71e0e3b747458de91eb23db40118157016a013c03685a712de203c06a8e77156a1e8c4f080ab039e238416388f9144a00ec36b81730b5e3e047c18a7f032623447728a831d8e023c4524023809a02bc2518dab00261c9466b842b038e2cf40538f071d1637a47b68a5f063207ec04580b11d8e01b440780d5156a2d1c0e088e10ee623e4512803b0dae23440b98ee50b5e15ac4a38a830f4639dc4e788eb01a5007659f801d167e17040c480b300ba192445984cb00e1007659e8f6d05f6013400e802100ba29cc7ac8063002600f43148023167e297405480b71d8e224404783450e02142c5b940b7969e37a40578edd1e0e1c9466b8009809a36ac21581c71d161ccc083800880c701340578021003a36ac24b8f071d8e297402e8f5914e62d3c6f48e8b01521c9476e8cd70e6610ac08381c70013203c05d80d5156a07345828063001102ce010801d067e1302029c73b0e72014a058c9f5009902b602684e90106058c0fb4085809a07dc28580848157042c23140a9800604ca052c0030221028e001810c8093000c024409f80060dea03cc00300f1027600181228137000c0904097800605ea04ac0030afd024e00183ca8103000c0ef407b8006056203bc003025901c600180d880d7000c0d0405f80060fba02ec0030421016e001825480ab000c15d40538006025a020c003023900fe0018b56807b000c1244039800602fa01ac00301c100be001811a805b000c055402b8006178200bc0030151004e0018092801f000c48440078006152a002c0710007013459f86771662000c59a800480072cdc4488b3f00060134002c70110222cdc25c8b4f0616029c05b80b28007013459b87331bd2001c73b802f0056000c5998605005a35cc6af8b630afa36ac13a8ced101e2ad4300855d074e147c2318cd70f922cfc783803d166e35cc676802b19ae000c5998d5f0c0a00b45b180071cee00bc2be8dab04ea203c55a86010aba0e9c28f8463006a1f2459f8f07085e025447c82fd1b7e00e4016842f0c0a33b43e480071cee36ac6df82cb0c7e00b459f84d1000a123c00785d9000e3c1c3088161025e014c1b1805d02e60de405285af069e1b7c0098ec70d3a114c21f80170ef2017a01ecb3d1ede00f447c82fd007610bc1178ec7099a22046df82ca807b))) (q (q (ReplayFast.packedGroup 4 0xc6b987330031001e4488007001e01340068b3f003a001459e802114aa0c9439d80c700062cd40178855000202b40088066801f01340068b3f003a001459e802114aa0c9400381810e721cec0638003003e006c2ce8b3500be00c4093807f015a192416e8010800f2cfc0108005167a29540268021167e16740098005167a12f400e87250e5600540488045002e0c6407d89d500ee1cec0078f591cee0e9c6d580031ae609d466b83c9101e022411481010932147c763800d07563dbc783832500ca07dc00081ed005e18a400386991b7e00cc6f48094801f013400a8017001a00840028b3d00262cfc392800f14aa0c9403281f700020ce446987e90e76288c02d4017809a00340028b3d0042004c59f80b3067e003c52a832511a61fa439d8a231162016a00ac04d0042011459f8005167a12f4392817105c616742e780c7093a2254179827703f6014430d806f025500360268021008a001459e8013167e1c9400e82e30402020c3998b3101ba173c39d80170e56003c01a803f001a016c04e81a5014200544788039106a113200bc04d010612f40b882e30b3a0b0c0068015809a0304592400d802a00340564005809a00746d580031ae609d40098b3f00421c9466b83c9101e05c4171859d1e0e002c217868b01623b1c0118dbf0ec2) (ReplayFast.packedGroup 2 0x18415580d5156a27fc74581cd0376038c16b8ee511f20bf401d88d114ba003401b4009809a2cfc00e802105c61c940028b3d000e1ccc39d873900be000c6b98dab001609d466b83c9101e00640b8859d097a0b0c17982290202126416a810313b63c1c59e83ab1b7e00cc6f480610b120022003c0070e4a)) (q (ReplayFast.packedGroup 1 0xb8c3928cd70792203c0028b3d1ede001c4ed873311d6174c76e8b3119da006439d87c9001201ec052802f0c9236fc0198ec7000237a4433842f14aa) (ReplayFast.packedGroup 0 0x659b804d000635cc59f8013003a36ac13a80211e0e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 20, ReplayFast.get4 done.1 0] = [0x8100000000000000800000000000020008020000420000000000000, 0x4000400082080000040000008000000000000200480200004a4000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x8100000000000000800000000000020008020000420000000000000, 0x4000400082080000040000008000000000000200480200004a4000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 20
  · exact hg 0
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8100000000000000800000000000020008020000420000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8100000000000000800000000000020008020000420000000000000 (by simp)
  refine peel_all [53, 58, 77, 87, 101, 155, 212, 219] 0x8100000000000000800000000000020008020000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400082080000040000008000000000000200480200004a4000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000400082080000040000008000000000000200480200004a4000000000000 (by simp)
  refine peel_all [50, 53, 55, 58, 77, 87, 90, 101, 155, 182, 207, 213, 219, 234, 250] 0x4000400082080000040000008000000000000200480200004a4000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
