import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2781f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2444788b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2844e895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e3346588b)) (.fork (leaf 0xf61bc3584b) (leaf 0xced96242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220438841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2d459835) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea394718c5)) (.fork (leaf 0x16224447889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61cc31833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021f43a85d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xba1540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c31847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1111d3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5)) (.fork (leaf 0x1622bc4782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bb)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c457891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca19422825) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7c881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3346588d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844f821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2d452835) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea394628a5)) (.fork (leaf 0x16625449883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d232463889)) (.fork (leaf 0xde1b435863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc59893) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee19c31827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0x12589a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16629c51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10915d) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2dc4b837) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b3)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842e859) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1d439833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e434859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa25449815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b45582d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61ac2582b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844f891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2e45a835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c63867)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc33857) (leaf 0xf15db256))) (.fork (.fork (leaf 0xae15429843) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x20238440861)) (.fork (leaf 0x16e2cc53837) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac32863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c51863)) (.fork (leaf 0x11018f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23a472869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x10a17b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023f478881)) (.fork (leaf 0x1da2f45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbe15c27847)) (.fork (leaf 0x1ea2d452835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca19431845) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a62cc49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2b45588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043e861) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc33857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x79072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842f85d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c434851) (leaf 0x12689c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5582b) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b63346588b)) (.fork (leaf 0xf61ac3184b) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f899) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2e45a895) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14224446889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc29833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f42e83d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xea1541a815)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1a433827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc39857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101a1) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722dc53897) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bf)) (leaf 0x1822e45b839)) (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x102a03) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x1e22c457831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2c45688d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x123896))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x20230440841)) (.fork (leaf 0x1ea2f45a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xda19431845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ca31452865)) (.fork (leaf 0x16625c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xde1b43584b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7a0d416825)) (.fork (leaf 0x1762dc59833) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x73066)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2dc53837) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b7)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61d439833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2544681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1d432845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c48821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x720dc1a833)) (.fork (leaf 0x1722d44a835) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xe619c31823) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22a452889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x10e1ed)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1a433827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be344678c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10315d) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2dc53837) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619431823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d2394718c5)) (.fork (leaf 0x12223c46889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43d86d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456831) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xea1942a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc558a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227448821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xf61b43582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec59893) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18bf102ae)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846f8dd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c436851) (leaf 0x12681c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a632c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439835) (leaf 0x129822))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762bc5588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844f899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a899)) (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a224447889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021f43685d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x85)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1962ac45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb215c2a853)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bd)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15222414809)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d432835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023fc78881)) (.fork (leaf 0x1da2b45582d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba344668c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x123816))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2d44a835) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xd219431845) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39462865)) (.fork (leaf 0x1a625449883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a232462889)) (.fork (leaf 0xf61bc3686b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc33857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x72064)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c629c51883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10c15d) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b5)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842e821) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a473869)) (.fork (leaf 0x17a2744a88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432845) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1b633c6584b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c31843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xe618c29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434865) (leaf 0x120890))) (.fork (.fork (leaf 0x104139) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1a433847) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea35469895)) (.fork (leaf 0xf21dc2b837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629451883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2744688b) (leaf 0x133836))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xd219c32863)) (.fork (leaf 0x17e2dc53897) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619431843) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3a4728e3)) (.fork (leaf 0x11218f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc31833) (leaf 0x12789e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239464869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43d875) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e478881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1b435865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2d44a835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61b43584b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4e899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043c871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1ce19c23827) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18ff1862e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be33c6388f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43a839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11620c05803)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023fc778df)) (.fork (leaf 0x1622b45588d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61ac3182b) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4c821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d454839)) (.fork (leaf 0xd619c31823) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a472865)) (.fork (leaf 0x16224446889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61ec39853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3946686d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc39837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x87)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x63e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e639c718a3)) (.fork (leaf 0x10d18f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61dc39833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be35c4b857)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2b44682d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b435865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422744c821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x19226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1942a845)) (.fork (leaf 0x16a2944a835) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(finish h)⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xca18c22825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xf61b435863) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043f861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1cc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x7506a)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b9)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c32849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744681d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d439835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7e881)) (.fork (leaf 0x17a2b45582d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2d452895) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe61ac31843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39452865)) (.fork (leaf 0x12e25449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234467851)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x112a23)) (.fork (leaf 0x1722c454889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc33863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5d03a)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15629c51883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2344580d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10815d) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61ac32863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da39471865)) (.fork (leaf 0x14224447889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61dc39833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e434867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021f43d85d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x10f1d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c460881)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3546689d)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1a432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1762b45582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac3184b) (leaf 0xce595242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x20220438861) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xde19c17827)) (.fork (leaf 0x16a2cc4a835) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8e7f281cd1fcd0c864e88312863b1c6c5ba431b8d262da2102c20516d90c4e4fb89bc861b24944938b84861322b45ba411b82360682182c45917ae116a17bcb79045e0bda180c917186e245217fcb69109a0bb217ec89715f628e217bc5490a710bce4ac81a085e307342c642ef8a6a2de2176cb6913a21a4a175cb6d031a13bc11e42e996022b92173cb6d0e321dca171c3c50782068a170c1ff16d90b7e48c8c3312390b7650a8a1703410b6e494892303490b660b381a11432285c5068b7916e6151c29942d78d2e2da216ac5750a610b4e34d8b68859b04bc09881a2859715dc29842c5912a29f451d42c38a620b061bb8375033d0afe1b98371033d094e4a08252857b401c80b4247848e398215dc2471cbd0ade1238e5c8567091c72d42b1848e39620e9c1d31af50aae0e98d788553074c6bb429b83a635d214cc1d31ae507de0fb8d6c852f07dc6b5429583ee35a2149c1f71acd0a3e0fb8d6483fb07f46a7428583fa3532141c1fd1a950a060fe8d4884ff07f46a34279801634fa116c22d19d909d61168cea84e708b46744271845a339a0fcc1f91999085610a8cbc84df085465d4217842e32ba0fac2171959075664f81d503ea3242136c1d5191909ae5b3861484d32d8c2fd426796ca0c6a131cb6105fd09664dd8c3b137d09561fd812084a727bc4dc425196da1df4603877a824b04945b5424d9ce622b473a42479caa000472b423d83f62db210cc08700fd084e6628cc70ca507f66a181bf1a8907de6b08d63031f1c7c5b6818f0e422dd20f6cd511772354a0e9cd6f038635c20e8cd2f1a5a340c5d88d04801733c40058229045a34a40e88cdd19da33f4005822d03f234a40e88d2b1a22344c6818d0519f233ac11e8cda83a3346c68c8cd317563352005c247049a08b4677822919c2086466882151986084c0e981ed03ee07f40e8800b202a404c629400b801631820e8c1d118dd07f60fe8c7883ef07dc64341ed83da325a0e9c1d3194d084e1098cb4849b33c46804247845a08a40fc8d151a2e340c6828cf119fa33b466f823d999a33145d18cc683ab075463d81a718f907560ea8c7e845b338c0e08ce4845307e410c8cce83f308a411681f903ea07546508ca31936323c6488c8b18fe033463e422d842e32c2114c215197d086610c8217042632ca10cc2151981085e65480031955085665b81b11971084e0e981f91949074e0f681d3192907b60fb81ed190907de0fe81f718ed07f60fe82132026404462842138016317a0fec1d118d907e60e981f51925074e0f681d3190507b60fb81ed18e907de0fb81f92022403c62741f9801631720fbc1d118d507d60e981d51901074e0f681d318e507b60f681f5201e403462641f58016316a0f6c1d118d107560e98c7103aa07b48059009189107b60058c5683ab074463241d383a60754806900b189507560058c5883a7319c0e8cb6518c5002e5b08c54801300245fd800a839f00245fc800a839b00245fb800a839700245fa800a838f00245f4800a800f00245ea800a800b00145ca8006838700145c98006838300145c88006800700145c78006800300045c68002837f00045c58002836300045c48002834f00045c38002834b2d9c5b18b8083472d945b08b7e83432d8c5b38b7c833f2d845b28b7a833b002c5ae80088337002c5ab80088333002c5a88008832f2d0c0054195966a002a0c9cb310015064645c8006830322dc003417f9166001a0bbc8b1000d05be457800682cf221400141639106000a0b0c8810005057e43f800282bb21e4005415b90e6002a0acc731000d055e396800682ab1cac00341538e52001a0a7c725000d053637c800282931bdc00141478dea000a09dc6f3000504e63788002823f1bbc001411b8dda000a08cc6eb0005044e374800282231b9c001410f8cf6001a085c679000d042633b8006820b19d400341038ce6001a07fc671000d03f6337800681f719b400340f78cd6001a07ac669000d03b631c800281d718dc00140e98c62000a073c62d000d0386315800681b718a400340d78c4a001a06ac623000d034e30e800681a3177c00140cf8bba000a066c5db0005032e00385d90009030e00385d70009030600385d5000902fe00385d3000902f600385d1000902ee00385cf000902e600185cd000102de00185cb000102d600185c9000102ce00185c7000102c600185c5000102be00185c3000102b62d58008814f161c00440a18b0a002204dc409001102662028008812f0cdc002409586660012047c33100090226197800481070cb400240818656001203ec329000901ee192800480f30bb4000407785d6000203ac2e9000101c6173800080df0b84004406d834e0012035c1a5000901a60d1800480cf06840024065832e0012031c163000101860ad800080bf055c000405d8186001202dc0c10009015605d8004809b02dc0024049816a0012022c0b30009010e03b8000808301ac002403d80d20012019c067000900c60318004805f00cc000402d80620002015c02f000100a60168000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x14665368b748a2b29d45ba41cd839a2ce2289c0051175143e5358b748a1b29cc5ba450b8d262da2284c69516d1141e41b8b6e8a0b20cc5b742f580020bd20e3c1c7140d115622a8b728a0706fc0b2450183861cca27cc1b100fd03e607c8b6881e703cc5b44035834e00d2100c20116d9117622e8b7288af115c5b9445b88b62dca242c48516e9120e2418b748397072c2834073800601ca269c4d316ed13362668b7689a313445bb44cf899e2dda172c1bf0df5001e00382e489ab13545bb44f5947a2dca278ca3f16e513ae5208b7289cb073c5a044e395ce2de2004c0091699137e41c8b6e89b728dc5b944d995d22de2091c12316d504860908b6a899714cc5bc44c78d662daa262c1b10c75130e3578b6a896f20ec5b7449b906a2dba24ac83116dd0a0e00485b484e7125424d8b82842f0a0c1398d371a7234bc69681d1096e09cc69b81d11a5a34bc69c86c11a36347c6848cf1042d12de5b481371a32347c6848cf1042d09ce13984b7098609cc67882171a1633cc1388443042609bc0fa846304da32245cc8c8a898709cc6828d0919e2085a25bcd031a1233c410b44b596de20cc60f88368957273412c44a586760cf40cf440996f22c843d98408893f2db40dc8187047912764dc8c39137d08165b681830412081224ccb6b0592014409044979b621e146d942fd85fa2dca20ec41d033d049e0938b6a8927069c460860d0bc9118e2318c9c87230e447ed448f87223f62139c2731a49084e1098cc88887110c66b448d9bfe203c70044879e2a267478b44819bfe2054700447f85a20ffc356812288f323942fc803f16d111de46589ba88eb1e4c11381a5000a068a239ce3b05a238e2238ce0d1bfe2f4c700446f9d8a24ac76340f1935e2e12077cb6901e22ebc077446d957613c45ba4469862e121a02cc0590c222daa20bc2db082e0692101c20316d9119e0c4846590ba2db216ac2d516f10cd62f688de85a32dbc19a82d110ce2db219ac86b16d509e619a8b7884532db438e83aa83fb05ec15a81d883f3069c2f241f7929225140d0412b96d604945d4812a83db3b141b38ec683a726f461e89b8801707b423281d303ee08546af81fd001633c40fc8cf904f20744686400b84f207441148d111a4e002c6a04465836e36220f6cd9b1b3211940f68d8a88cb08546ad829705560a160db8d86842b0a1423282731a4e08541148d1288cb34f41398d231a32346c69d8d2f176634b2139c2151a1e33c410bc1d519e908560ea81f919f50756139846508ce085410b846303a9119e1098cca88cb110c66c446388c62dac64c86111935118e64c80591935118672380071c91116674080051d05114e74788cb1d21113e2278b6b1e8e0ffc7a2444f9e8a28047a34407880e2dcc7d68aa71f55101e7d583bd1f590e461c88fd7080e3f521c8c39116f109d67fb81cf1ff108b67ff8009200108a60fc8cff045a110c1148cdc83f309d4227821303f1113e2218cda842733141098b690126331a0dbcd7d1afe06dc5bb424d9cea09345ba83191ce5112e38e885d1001111e0c28209040511165b6820d00960b82153cdff054e3802221ccd301563352220cd2d1a5e1b7436b81a483ff3afc7698ed51d8a3b1c75c8be11d6107ee46289d10bd6237a032cb6d03f601940ff443f8bea2744192443d8382068a21bc31106760bd2210c8c90625105e44888e6829f192c3ee40e796da1ddc0a780e7034910565b98a3d185e28fa0a7cb6d0756053c3bb440f96da21b438b83aa881b3c5478b89b48817089c0eb440996f22b8c61f8aea880f152c1f9c3f316e5101629b8b7880fb0ec403e83b688071cfc5b743f395fe153c5bc43f196d61ac41f083ef8d7a06921f6c69916d105ce0d781730412077a02cc61300b22db21f5c48f0922068a1f4c431085e067a1f3c4d909c22e0a1f2c939127e06921f1c97f185e26021f0cb6b0d6203dc35743df94722dca146c28d03450f7636c86db17090f6e53f8a7b14f229f40d286d30daa2e121eccf8d15023e3a1e3c9b1136e0692130c261173e09921dec4df16ed0ebe0ba8304867f0cfc26843ab8ee62db21d3cb7709a62f7c26643a596e612440ba845a87472dd4187848f0743121c5df848086630dac198439f93d227d45c2439d8dbe1b845c243978c8a1a4a179c95b05e50e563d887af0727230c0d043919faa3f5c581438f902e20445c2438d8e3a2dd21c2c84d10650e0e5de82008703206c5c240f596d21aec07a869886ff0b6c470437d9b6e3732148cdff0522380216ecb750e360b72094c12916d50dee5b7873710750dce4558ab906010dc65bb842309de0d7a0b1c15f02c6237a1a0c9d106810dbe5b68205177e0b8216ecb7516420b741b6ca6f186629ca1b2c7010df50d8e5bb84cb17da133a1afc4cb16ed0d767df81cb1f810d0e4e8834281eb03d407f86b886b322fc4e043579e2a0f1c78b43559f1a3e3c5468a8f03490d461b58534869f0dac29b40ab8156199c5b5434d9dd23bf21a5cf51038e3d4a19ccfe106710d2644b8b72868f108c2984345883214ca1a1c8bf06250d0645f89bc86470c8c7f5433986463fa219bca7b14f22e1219ac53b179e14c2199ca7116e9046e0b3811a8663151c29a432f8a9a08bc29b432d8f4e1bea195c54d0a6d0ca65b684f705c10c9e7c684931f1d0c9646f8c3711b9) (ReplayFast.packedGroup 6 0x1aec32d84c68c4f225c588897a8c4b17d455288de8ac32da44ef85f516d2194442a850a889b1c743328b2b0ff10fce2b083f286db0db41d84439887211342934623834217ec0fc46218e122a7426d461f88da133a0c9c193170918760ed8bb703c1186e2de81da8c332de42bb82788b770b6c40b85ba8c2f125460e85068c2b196435d86b88c272db455c82288c2317ac0fc46018572141a2fdc7430e8206822fbc745099917be0d9819e86db02ac05484c282df0db45ba40e7922a24640b780e68bd31cf439d81a08bcb17b40fc45e382d6062428145e182d606ac28145b78c8e2c442db45df96d2211c35d864b13a20b5a2eecb731622225c28e45db8e760d922dbc8970b6d17660d282db1142247a2ebcb7309d613c444985d58e1206922e9c9c7139e0cda2e8ca0b141a06822e7c659101617364018c1b0ffd14f6445853c8b8f282c2e345cb94fa29fc0d245c98ca62da21c1cb6d07060b822e3c88f0a7910762668bc709a9106e20d841c865f0c5417a4237865e2de211ac237046a067a2e2c2f905e9170e0c38502885710b4215819e8b83075c5e181d88b7f07842dec209041a068a1d0c3a116e916ee186881105b516e67908f2306ae3c247758ef48b6f272c4bd44df96de1cdc42284de8b6b2dbc3a184948b672da407c8ba101e5165e7b68f7e85673d8479e82b28af73c6479545699de23c2a2b3cef11e09158e7658ee08abf3a8475a44619d423aea229c46108a5156e7028e188ab3381470f4557853237ba2aacddb1bdd154e6ed8df4851f0a3c6e641b7836e36a22a8cd8f1b5111ce0db8da288b3363c6d142b1856215a478d42b18526159c78342938526158c779429384de157c771426f849a11cc766424d849a116475b424d849a09bc14982b11cd509361268ea284df1544137855b1c61154623a85591c3511d615f85571c0d0afe14c85551be10a6614c85531bb90a6614785511b9d0a3e10c82991b7108660db828f1b4906c60d88011057e08620dbc27f036e3642203c78b043e11d21c8cb6f0e86218c418432d8e8228340df87190e060cb216ec0b501620b7218fcb3d0c310af62cb831e83ab07542bd421383aa347c10984071a6909fe0ea827f057a34821aec35d072115b61ae856c88c7118c2b645b19f163e6a2d7cf891f3516b67c58f988b573e247cc45a99ece3de22d3cf671eed169679a82ba8b473c4c79345a19e223c9a2cfcf131e4916767888f248b373ba477f45999d823b5a2cacec31dad164e7618ed88b1b0aa475642479c4a091a2c5ce27048d16266fe8e108b0f37ec70845859bfa384a2c1cdd51bcd002e0058dc48b03002c6e1457b9a3e09fa0eac57b03aa33da2bdccf31a1508b67f7822c85573fb411642979fde3fca142cfed1fe5085610a8dac84db08546d5400b842a002c6d7421784da364a10ac57b050a0aac14b8217042a35722bdc26d1b2d15e61368d94845b3fc411643239fc60c8a1c8cfd3072115b67e88390891f3f3c247456b9f9a123a1aecfa906b9118e7d3835c889f3e8c23144439f42110a15dcf4305750ade7a082b686973cfc1a5844f1e950d2e1a58f568ad33c0c2b3ceef0ac73b7c2afcec908e73acc22cc24d1d3d0aa673882a8853739bc14d42959cda0a52229ce6905250936158845308b2399c1268e7688b31164742445388a63a4a123ce37048d0a0671a828084e338cc13844619c5e09ba158c55b0562118471684731c7911862308e4a8ab7385c2acce030aaf37b42aacdd90aa7372c2a8cdb505333684147c1b71b1909fe6998212836f101c0db8299051e3554698827e836f06dc6c044079a3a0af66798d0683eb322c0fa4275991207d2116c2bd045a09d47fe422d845a401215ec2bd080e09d47fd4407845a400a1aec35d1f7a101c7d9435d86ba3f1a231c4631f76101c7d8446386ba3f12221c4431f72101c7d7444386ba3f0a15dc2bb089e3d3a15dc34b1eb50ade15b844f1e990ade1a58f5885670acc2278f4885670d2c7aa42a985520acc1268e7e8567116474642a988a63a6a14dc29b0552093473e42a988b23a2a14dc4531d310a5614a829b049a39ea14dc4591d110a562298e9685270a4c14a824d1cf10a5622c8e868527114c74a4247848e0a4c2398e4485271184729428185760a042398e42850311847284271856e09c42398e4084e31184727426f856609bc2398e3e84df1184726426d84da0aa410b8d59052909b60db8d848427084c14d82930502355a109c1b71b0507d61388443042609bc0fa826d08c5153e2fb8429807e2da220fc42916ea107c5078b728a973ed42368fb68a7f284c38187ad05c90ffe50083ff16d50b0e5bc8573058505960df81b9030e0592078cf151e2e1034078453d8002231c453888680ff06c4042807e8a772dbc431883088d32dd42b98468886f000421b40a38362031c051807e892320c45b743dd8bde2304472433186622de21b2c1bf06c90ebe5b98491075d0f6e53c8a7b07ba0f6a1cbc39716d10de60d8863a85972de41bc82ca8a731e2c10f8d2f1a5a1b1c360847502962da229bc3b717ba0ee229ac3bb17520ed2299cb690d2a302c16941a9838612440c2820902ea06a2298c1db176a0772182c30516e503160e080c48a5f14e45bc45298a622de2293c53b16f111f623e8b748a471de45b6451f8002221a28eca3b16e5))) (q (ReplayFast.packedGroup 6 0x7c00e8017051a199a3e5c01f003a34bc696814b027a2da43788b6a8ddf2dcc7b48f6f1f0e16c423183230db60ce42b586ef089d1f1e4a5825913951f165b782b90f87126c61385048f830c9c1aa8b748f7f184c5ba47bd9d8a2f84763457b8af60aca3ddcb6b07f6015c09447b98e660e4e46283928a5f2de42658be70a5d1ede4fb87ad8c1e24623d2cb6f10b2210c28347a196d627dc2614137826e1b5c5b4479d929612aa02ac25f00aa09923cccdeb091a1e5e6f98e0889072dd4277848317ba121232dcb691a0a196a31dc44f0e2218ea223c44716d9089e11385bc83c700ec10681e28d432c043504667859a199a146c28b051912066ff8e010902207c5c244719c1e11c46f58df28d23172c28645c586220da42e24425928e1a42197c425065d1e56109866d03491e3e39c84928b672da44e885f50a110be64e689ba844b2da417c87850b6508861108225170513e605284f88f0b031c064819e8efb3c847ca8f311f0a0adc3bdc7111ee51de618b85348eef212455184e4890b2dd42778484894312845408b74824304845d781228eeb0c2429a438596de17a41c2475d816602bc3ae8b6e8ee7217c3fc477181520eda3b2c947139609623b1c0a916d5172642386510a15024e04985c88ec3026c00181a28e5b1cb45b7475d908a17a4282472f8e5e2db23a7c7b316422bba3a6c00307a2068a23ec18908f91d2e54f8b848e9305c412f451f9152147a1b9c9ef06e51d1e5b682011736080a39fc16b0e6b0ad412f473393a226ea398c17108a9100e20184d089bf137c5b7472f80960b2411e42ff96d217d417f472d90ba16d2395c20d0a61137e42e84de844f049402281208303239c06d81810349087e6d88db3043e089c0d146df87f61a5605483b087df1aec1f74135917e27444de4133826604d45c1468d812e068a1a2cb790a8e0d1232dc1d104fe1abc68c463793ee26e2239c1c3034909d623982750d2911ce5b982751f0e16c43778636851f152c6ce8b690d1a34142398b6d06fa1b44147463d84ea196c36f8ed51dce3b3c31e42178a96367c5b68d8b0cfa085c6d38dba8e5309d431b45a58cb61692159c6df0cb60aca221c27508850d2e32d834a8af3152c2bc44538cae114a14ac657052911d62a581f508ea387a14dc6570535163632b858c84db152c13647278a96085a0dbc1f50a9606da10ac54b04290a4e0fa86570a960a4c782424d8a96195c0fa824c8aaf152c0fa8556857f152c0fa82be84df07d42a5865704de3b82392c1f50a9611ca391c1f50a9611d470c47218a9607d414742198a9607d410c427f8a9607d413f41d18a9607d40e842998a9607d414c8df48b07002c2c1446384ea118a1aec27506b915b613a856c889f09d422745a98dbe16a22d3c6df0b4d0ade32d82b68577196c79b82ba8e3f1b7c7b147118dbe3d920c5c18b0a051c3618a83b0807b076401e81de8e0b2dac05f860307e10c665ba81a50b962284199430986320c2237fcb2109c72bec27146fb8de602240d146f996ee13dc0dd835e8d43273435046f78c1e2ae448a46f59bfe0a9470046f387960f4c5c146f19a5e1b0469646ef9f2a3e5c1ec8f7d1f011bb67c6809b1f1d1bae4f789c48dd32314348c9cb137515762ae86908dcf3ae474e8ea48dcb09d47c386930b6215b422786e3864615ac19c86da8dc31fec61087f883ab217c3d881d48b032a042518b748017152c2c0800b0cfa3672005c26d00151b7e5bb8f5d083e3d7a2a5cd5102f6354a13ac54b16ed07d60fa868d16d217e413a46db9fea08b236cc65f09891b5630485e48da3125c6c546cf96ea0c5c276847c8d9700e426e86c982f20762362c64f0d8726dc4bc409b953a2a6c0d24099813602641db46b7815619941da46b587fe27cc1dd46218c422dca359c60903f11ac618783c10a691abe69781371a5905de0bb850c8d5b01444fb8b6a83232dcc44988e70322136a334c9cb0cd11aae02986a9807200d2353cb690d7a17c43168c090a1118b63168b688d4319444bd469f91ca239c2fc869d03b10de632f83788d3b2a9c1de8b7282ff23840bf88de82ef05dc287406b80d6068a34dcb6d0f021c44128465585b6195231ecee51df63c3431e469985b6069444988e689c7282427146538ca6239a1b0c36103451a5e3c081a48d2b3e1c2d886370d273e547cb83271ef63e02348c0910ce1084e6ff88191c01075632f87f883a307540e882128d1b09d401f81f48d133a9475c46819f1a2a747c7467d9b6208446d9467b9e2a0f5c78b4679834616f401d861c8cef3dbc7c046759b621e4c6d946739bae377a338c17904bd19be094807d059919b66ff881d1c010f1e78a83c71e2d19ae0bc845a820b260c082897a89fb13f45b646699132036a333c09d0189198630289188cbb36c43c58db28cb73ce44f08f3a8caf398c44c8e648c7b168c2dc85a51e62169c15b863c8c83201c3204655834a105c448865398022392325c60f16d505463848a7f09b5052e6978d2d029605440d1464985ca0682320c80d170918fe7868f208c7b16ac7b286370c773dcc31ccf851f2918de231844f064615ac1428339055518d640581a48c67377c6f9441d883a2dda318c8e11856238a0acc5e703f1054e0ac8153100118be44b80db91be036c473462d8be21af41f6462b96ee13741d3462996d6) (q (ReplayFast.packedGroup 6 0x1b9646d86e48c7b20e446d863c851f33c4457828e8e53236c39445639072158a23accf1115e11d22cdc8390b350d3641c834c836f33c40db4293907233c445787110525155e67888af0aad0afe67888af057d1c9667887248e4733c445787228e4333c44578720843333c410c41d199e207421bec8af06f90a664578cf10531160e4578582801722bc0058dd51bd10c8e46d83228673236c19c493190723b92497c8af1ba524b64578dd0855b20e4773420b855a082c0ef491d93be17e4285462793be189a48cc1790a92117a023c0470069245e5ba871314fe227231ac8090c69027604e812284df05e42a48454849b22bc41c8cf1049a158c3de826e8dc7236c2b686e2921b0a446f544a18942070404d490796f209e411882c091f3382c6eb85548ab3156413848e393ee213a46ec5e90bc90f8632f88c681cf0f8407347f596f2251c3fa47bd8f7a3ac246dc8db16ea3f745968fde91b73f742bf8fde85a737e423842a585ae2ffc16942a1854a0a840d148af9b8e37243dac7b516dd109e20f8426915322a4402452996f222bc294447d93be11f243fcf1d10fd235e3bd8f84918f231c46481a091a72dcc53e84ea8bdf06d42f7455b8ab6114a467c9d1118a26f2466c5670af522f61dc8bad07750e66171836b073122ee678821f0f961f7a132c54904c922e620c85490cd514760ec817b0a3922de6788b6b1a361abc10c416582e2059232dccf116d63464378821884ff33c413f865a90af37846f98856869f15dc1a748b5939607dc4dd48b393ee2482458c78d1d7919ae5b984dd0cd508de2bb836b0a9a0bbc5f98236915f2fbc20247a98f4e1ea40d048ad88322012454c7b516dd22964bc8c3d12f909fe13f81d10de2346a451c5eb118a274447246d5918a1b5223ec5eb11c910ae5ba842b062e11f244fc8cd119e142a44ec333186a143244dc17b02f20f7a226c86d08990f5e04f83d688e70f444d88472911f00fc472488b8c1a184234ac57d0d2922261e28887813e14da442cb6f108e12d2441c2711c1238721ebc3d70a6d01a603481a291030dac413487f86963dba214c8e50d3e10a2413c2e30d620edc04f81a2850305b422a42718e2209c2123c7110b0a37e41238e0d0b1a38842cc8281069a1e342ce8ebd0b4a3b4c2d58ee7104e1ca2229c71108a521f638882808b171c442c5487b8e22091a126c711049909be388826e88e711cc0d14545860e0bd213acf7b16ea0aa47c282750b623dbc3948f6b07b23e522a0c5410a8a20a2073c9f701cd21e6281887785820bba43acb6f0e8214ea439cb77084613421cac8c5072921c65bb841110df1374268486b831a1222434c3bb009a0ec2433cb6913be17d428542e996f2251c174486593ee272c4de407f84660ddc052807e8db73bd478785a30b4a16ac23183230db60ce42b5844f1f2a3e143bd82b71e4216e442dc4871e0119ce7068471091a19ca18ec573063918c65b580570255105e16d84170be618c2250c4a10b02068a1dec3bd143e115420fc41f16ed181e30486108a472db430385228f3736c43cd8db290af0a4470447618b021d8242ac8c90c1a2452429cb750a1e310c28c484f939622fc4e043619f223e4c1ec8f6b0b2d07b67628ec703da0d82425c9cb10951d8625087608ccf022c333484b93de0d621f2cec507ca3b1a420c71b05c9203658c880d0ff91c4671582b91c51085638882151076369a10ac2151b7d20ee6d88db31b3e2f2c6ce48399dba3b6c4a546cd96e61c2c44b86c789b6310c1ef44278bee2dba115c6c70d9a06920c5c22b084e062a41bc03f056a078241acb6f10ba1d1424a4159918a0562419c1b50d5506c63c281b089e32dcc28e8c2d09e120ae055830913320fec1d84829841e082c5c144c58c8a1312413cef91f2a3c347c28f21056e1dea412cd8b0aa236ec6de867d1b3a116217cc1f705f1208e4a582f880132c9c0044821965a15cc287480f96da183c407481d8696205e78e8f1f090e3c042b348158122097a408c88d0c491aee35d8b68901f2db443682288d77193435d83ec900f37fc1508e00900b2de42a4852e8b132c1c0e645858b1216146ff8e011bee2f4c6f541979396251c4e240ff8a1203fc2854193832e064a3fbc3df032a13d22d4cd1919e207422d3c5cf05be0b6c2dd87151002297452c830086db15dc1b642bb857616a214ac2bb0b4d09c6138829484db09b46df4711842a37022d4c7110b510aa63888f7485370a6c32b82a91d5d1e4614d8eaa8f1b0a6c7544783878e1e443c680f089fb2b0427e45c5817a1e0a20dc4a5033e106c2e2473996de218c25b46d58e721b52382c0bd0e091aae06486aa89c7138c5bc46ff8dfe2de22f1c1ab0bc514f64a2853c858b0b145b941b1801a06c23f4c0510fd11e3e2f6878e8c2f185c5b745c7928a171a2a8c5790aa11fd658084d88fe70bd40cf47ef96f20fa426547ed8be223923f5c42316e90ade79882b68f072dcc2e587090a39071e4ec81c68a471e0c2914129912e1892093cb6b024e2e6c09445a58b4a169a3f4c0c9035a1aa23f1c3d916e91f7e10c872106fa19f46ce47db918e23243e642639132098a38fcf1d06971c7c796834a8fb321343e147d78f9a12523eaca951f1d11de4e584768fa704f43608b6a8fa32da416b8bfd07d91a5e3c186968f9b1ec43d781a08ccf) (ReplayFast.packedGroup 6 0x6c6008801303611176057845c8537162c14d459b90f60a6a2c6c58b0b190c8e43d858c852f0c8c14b428586460a12156c2ad0b3527661568efa925f0ab477c426d84da24ba10ac215125d21f6711887c925b36f4496457f8afe2cb45ba4047808e2da243cc87916f127564ea8b6e93af275c5b7447588ea2dba48ec9d916dd197632e8b6e86a30d445bc48af915e2da2445c91d16d108de11b8b788c0f2314445434f869e2de22e2c7430c0d0d2634e84dd06920c92060c0c10b8923e65088b6e8c8f252432342a5854a2da244ec89d16e922e645c8b7280ff031c03f45db8f5e283438d85da90af215c47c4a298ef61bba512c03b0262083402580728dd7272c3754a21951207324ffc71b0cc9052e6978d2d13fe052a338c2b50ce122ee16881248ee722ec7c746658cca1dca391c54909950f6e5b483db0b96193415244538e46114a4e4cf211e122722254cebd1da5129e25484a7034528764288843066d257e4af8f8c813b2dac3e9809c88eb21743cf849484e311d413845c98b922da2338c5490ce1286e7bd8b7516e63da41ec863894330df42a949a1856e268219cc44f0671285e01f81d8942b077c5cb81dc842f085c4964825904a24b2498ced11261284642f89d8941f217424a4a079d4a2792502c48d1c1109365b68d9f0cfa0932501c30f0a6912be69781411a59123e1be84af1b650eb66978d2d075a052a19cc35d08860c8c2478297067208b2500c3fb06ed115e22b8b7288bb02d417c445788ba2edc22b497182620834039495d92ba0cca448c8911246239229ccd2d028625c227cc46f131d07b60e181ec895f362c29c4087810e13e221ecf8d1f1e0d5425784ad087927fe002822a8c3b18740f0817b07bd24de2f88936824304845b5495792ae2daa4fecd0316d2362c5b58d190de20ac22eac5d50829048605482c90241030e06580bf01860c624f8c34b055225d67c286e50b623dbc7b583d912e920c615b877b0dc9197642f88308a970aa47c2426b80b209aa159c2b31dea16e47c68f8f1e120adc2578a8f0ef61d3443f86e48a17340c6c5865d06fa00142a540d781ae142a4f5c74d1e39279e2b282ee937f362c5b68d9f0cfa26fa4f2ceb9138d278e47c82911c11001e14e8006931b21ec2c6898e879b3c5478b83cd07aa2e0a355ceb108de26322d4c5a904fe1aac68149e18386068a29cc37d056214e46d849dd807607824edce2110f927663cf88470a0d275e3e6885f092909960bc826493ab21743e684948e1b15cc0cf82c10e19274e6dd892c935319d43ca465d9a062da46c5837d0562197422044a39ed23c0478685a30b4a2dcc77a85b91e120adc7b482b30ef63e347c786810dde128c3a6871e86ef0ddc4d449c9856e3c743bd834b0ddd0d462a683508db3101c6d946478c8e1b624e3cecf12610eb60e1822a824f2dac2b283ad0266049a4e2c9cb04b126fe22c837c936b08c4119819e93570ffc4e047298462149439447a3807e237a36cc7a30db1088678a8f17129a0f541e68220935302941d843798f620de24afc95f1f1d202638a8a7f0e12202428049a786fa37824d2c5bd0a61099e03e83b10612099a4d1c07d0519268615d834b04e9267e1be8554933b23e4704837d0dea087a239cf151e2e19ec239499b891e0ce24cccea71d7111ce4db8472932b3b3c4988ef493270a840028794932336c46d9821f03821e2a4c7cf011bee19cc710887d0f1a37cc70485951d7a38747698271055a3a942cd898d9d7218f247ccde111f1262e002844092f31dec7e58978931309c46f08e1d11f337ac3cc8df311f12616784871e93033874138468d877621a4346497f86220ec24becd0316d22dac68c86f10aad25ee78685a30b72169415b85ab0ef625e67c289759f2a25ce22786e292e305145c1496181521262394c2330a420bd40cf4041841a010429842f586220bd22b0cb69108e158231cc5ab0ef618e4394495f895a12bc0d1495d86120ec24adc5f111c11a6e5b6885d0d3512867c684a11f1d1f7e77b8f09102e1f7c78e45fd813e049a18fc31f0bf925665ba8715151e146221bc437033d255e05481208bff158c2b341598bfe0562398cb730a921cc2137c26f16e5158e2af856292ab04845b548cd9dd623324a9c1710a05253e44b8978898b1ec42624939983624e2469cd9d11a62db2331c9f71381035e06b82d6898b198c262493b857212da469c725127507e630681f881d303a40d046278ca2189a06ec0dd11a5253633d81a3127f3c541e88f16927b08c4499493b86fa1b441584939817e030c49b48d381b2076244ac10505b51d3678a8f170cf61d341e343798c8a0de23c9cb73112a234a361c64d0d851e2e3c587930349062e0b5818a854337fc1508e00926f2dd42e5851502de228438a81a4926b37fc704493382d6140a3e8c5cb0e260cca36dc1790db5011e3e883ed0bf2076201bc037008d236e78a83cd1e2d22ee5428a8b170922be2f5850a90732c6428747e79dee3c223f2c30905e907d62bd81f50fbf0d5c77547118fce1f942874437858210da1b0cb751ef63e041b0456b8ad60ce236dc3f315f611522b0c6510ac224740ec4657857214122a5c8af11750ace46d86da84eb236c13a42b1915e33c43ef41f5907233c445787110566195c0fa854b05623caa123c83911b6091a377c8db0ddd)))) (q (q (ReplayFast.packedGroup 6 0x375c6f18df70b0a1ecc682827f0aa2274c6ef86730b1a166425489f71c2a0b7c4c744a98cfa362c13f855113a63a747588b6b1a361abc1588e1510ae276c4c0878d119d095e5b48d0304fe15444e98de51bee161433984cb1b3e26fc42b8de110fa0a6c12b84a9091a385407644a996e611bc758867d1b16340c13f855113a637ac39382151bca37dc339800b0b0a215c43e829b0b3222fc5ba83d91ed23dec6eb8555095227dc70a89810f223af476982ad0d563a9c16f855a8953375c20f83190cfa362c681827f0aa2274c6f58727042a37946fb86730016161443e829b0b32346c5258a4f0951095e27b846f1d6219f46c58d0304fe15444e98727042a37946fb86730016161442b887d053616645b48f9f1f9613bc5ba8b7307b23da47bd8bc708da09e412b8b2d1bae3a7428685550f1a156446744cb89de2dd45e385a684af2da42b088470ca2132c445825685bf084c33682de919f3af44d047b39b161c9c10a800b1e523a740a88dd71bc616146f58df709ee22fc2378f0109de2dd45b983d91ed23ac47bd8bc70cfa11b42868e0d0b1a166470a89db0f1a3af44d089811c1237cc6ef89d31b4e367c2d3c1f31275143644b8b75042619b416d847d11ca174449b415196e6225c27b846f09de2dd41ec8f691d623dec5e3867d1bd6362c3938215001611b42468b110b0e143445f89f702a114365b58d1b0d5e074470a85510646274c6f2898f1bc226fc15881f31276341222fc4d9145611b407384ef0a9210640bc845516ea117c540894b128e149c59684fd03ee30f45e38a55112e143444b8c3d02f20ad40bb81d90a2a11e447681d28a1b2da42f588e511be287c28a88ed119d13f65ba8a0d0e361432271cb6913be13f20a8cb730f3e217c00485cf05be05440608aa30ba2182c2d344d996ee2de44a380e709de2de45ba8b2116de1ecc2718b7309ba1362236c46d16ed29ce5b48d05116d29c600c8017003619e2537ced3055925f677585668de3340c5b48b6b1a3225f437882938ab6123422941f5852607d2535cea703fe3ae41568a6b12f529b65bc84130ae60bba533c4530aae299a535c46f138d29a60e883131a35299e246855a94cb225c13749a19d3a11bc7528ed3055a1aaa43dce9d12e60cbc4ec87df1e1a16e44d044f988b2165a076ceb11bd63a7427c40e796da039c5ba8abd16de21ec4e287af01da25143cc4a5d8d3a296644b88de91d3225c47448af883218aa43dcb6d16de21744e28949128a17ec24a4803865a375a3d0ca1f11bd054e3fc8153100113f645781f6865f3ac4237856282a703ec0a940e7938a2dbc3d0880310f62ddc5b687af142e1ed44a5885d09fa13b45f884c101ce07dc0d3860d065e0eac0c78933033e01fc3038b68942f1d0c0fb487b96da2dbc42e89c5128a25242fd8494881f19b437a86d881cf2db442e8b6b0c1e103c1f080e69007200c4e287a1129615cc13c8bf116ed200e4a389c48f4327144a38b788dff058448a45b19ed224bc78685a10b4a16c22cbcdd71bd624b431985968db70ad43644177856a287c0bc8a170649054e286817702a6069226ccb790f661bfc5b98b210812136420f86da8c97192c3d0465996d6346c43d463d8f2a000c150448f8cb2200a14bcb6b1a32123a116c297045907be7e5863c83d707bc0f5812a8cc7074413f8d1b1a0a27343314a5591961332450c8a10f2927ee32f84c28a7314e469748ab915627ec37b4a51891a15624c1c60d0c21041608281811305293e6f58d0304fe11641be855516d2156452482708bb301fc3f483e885bf0b6c2ec860505bd293654f8a7909d5158612482430ac112a63c884a90559292e6818b6916ea0f647bd867d1b16107c20c83191ed238544c087911d7a18f475c8ea70ab6114c524c213088124ee42e871d139617ec30385d103421f34172893b02f6077c0f085f90691039e5b68b6b10c627dc0734a478f223af20f6c1ed07c910de1f484368f331e645b649f9865a0682324c5fb0c9100264fc8008926706cc49941578d3a137427583df02ae0602522cafb0e9d0f6e5b48a1d07b521ee6f58dd71b3a362c681827f08b22da443d8b6c873b34bc1ce8d2c94831a740fd418b8366062a43dc50b0aaa21ea44dc69d11351dc62bb8770947f06842e8870307bd28f61f98afb0a5d28b63ef89a08f3317ec0d0860d10ba08a212dc79f0c6a1f7212bc25b04ae0762155c7990ab50a1614282aa92732dd438e8a2c86332dd449c80c28387070c18c43e196d60f843d04a3b93363c32195c36b06550b0e2b9890705851e666f585548f131e644c0422b9a5e08ac69647878f0e1e245c249e396d2277c2f585c890f7156c10986f510f634bc6968441028200141504739908e1ce24d4c1d108b1267675e899b9da624ba2cbc9e3133a38241be80051351110e7b88f811f2e113c1ae8297045a266c2218f911f260c9c7b4859694733a744b94a3780fe10da519c6450f7120762b4881c8e9f28243a74a3193de213a516cb75165622ac4294a2b939609624bdc9d912f528466eb8ddf0aa6278a4e4cf0f1e411fce3f487f2844736c41118db292e7118423789c688a7375c15f855b121a114a43dcd8b0ab6114c33686d98db236c23b0cf8d0ec23e3a3c5cdb10f1636ca2d8cef51391162e15486ef1f0a0c9c7ca85b112e510ae008800f0855) (q (ReplayFast.packedGroup 6 0x251c52246cd869a1672332c7b50a090a3614681828c4b24141f0454f96e61c0450683de8a732dcc55289cb112e13dc29c895710be1eca29ccb6b09960c5c5ba85db131e0962265c05707f6290225ec1af0b7a081a24fc833033d12165b98897133911264a089f310ad10ee164849e875326d4391412993be04a212bcb1104ad0e6e3e6866485d32de43d582e884af2dcc55286cc813b2dac04e825686cf277c2fa832480e72714039894716f10bf65b98aa50e02284c17e435b96ea06342424335835e21c2178c8c506690bae4fb88c703a50b3616482ea853f06bc43741e5918e094a093cb690ca20bfa039c073109a049c46589cd137611744a285e9070a309c24d412780e6189420c889909ee277c0d785f50eda237c26e833e80e7226403988cb139626f447b865280e724dc5b58b6900e601fc1fd86250832015c44c84f713960d6c03884b30f0a1db40df898f04b101ce49b8b6b16d201fc3128549083214e444c8127119601d443b84a5096620140df895302e2272c25d817d0ca601cc047845b11ee2a944c789c080e7272c3298b6b00ae0b343dd8631013e07940d18367007601ca093c539126e2dac3128b690996163c2c884f700ae0fec041807f0a92106444c89cb06b601c409384f711322dac02b83fb13960d6c0388b69136a06ec354412789660bc419f843b09ae049c177839b07521eec098829f02650bc627b8625083224dc5b5807f1132015c1fd85390996272c1ad80710966152426884f711322dac02b83fb06b6163c2c88083083212f434e84d70892237c093854f05de00d41d482c110f21eec0be82cc853f0a7c17844b3837612ca3b6c69d09a10d6e1ad88bf1256194a265c07f07f6106402b89cb113213dc26a84cb0d3a01c452042a3831e1db411e429f85460a7c0d1418383060a1a2f1c2310bc518965b9893716d6226452a88cb154a272c473862516d201fc25281bf131e23dc4e04a758cfa274a52acb7309ee226449b8b6b00ae0fec55289cb14820c5c5ba85db131e2712274cb6b00ae0b242744a4f9f3e113a525c5db034124265ba890f1212233a3fdc7fb184e1ff2520c35b117e24ac47347d58faa3e32312c8cb0c4928a61c9862493ff2a944c7456f8ade2e0a4f3cef71ed21f7c784834b1e460adc14a8a2893432dd42b986ce933b2dcc55285db131f30f44a481f707260cd249bc93712af25244a285e913ee074c46287cd0cb924ee117857705dd24de4fb884e8f671ecc30b4877846208cc25247a9908a1ea4282485793960e4c4e047f39bbe1e5c4c047b38f5e1ba41ca88b482cb08bc2a481650aee21da2d3c1b9046206244a9442b96ea15cc215408380f6020c1ad4539928e272c12c44e996d60fec4ab44cb89ee1be41af84b38372067a253c8470a0902b645f80ac81cf382443e40ad81ce02b427b8b7682ef34bc6968141094d036e0e8827f1a3623e468240ad81ce19f46c580db0f662ddc5158c3d14d215444e98deb0e4e08546f28df70ce6002c2c28e1513b60a6c4a08f01128e3f2c4a489451e5213bc7bd8b750b1e12cc5f984e9178e3e7c758894b015a2dbc432846f16d6346c2cc817716d2340c29c80db0f662ddc5158c3d08da2dbc0bb8b691a063ac4073867d1b1629a42a889d31bd61c9c10a8de51bee19cc00585851c2a276c14d846f0b32219468d8b6b12823c044a38fcb1292251479484ef1ef62dd42c784b317e613a45e38f9f129602b413785491232132c1ec8a811b3e26fc42b89810f223af476982ad0b4e251c5ba856113c60bbc0fb8b2d09f9169e6eb855503ce3a9c75c89c713b23c342d185b9056e0aec2d58463045a15ac2278f951f0a0aa41a587df1d3a0cba29ccb731ed20f642658d9f137e215c4c0879114d6079c2aa85571bae14e42b085438a86279a253c7cb094e14e20f3c55b0b4e0a4a0bbceb101ce19f46c58b77145630f4534855113a637ac39382151bca37dc339800b0b0a38544ed829b08de16645b788651a362dac4a08f01128e3f2c4a489451e5213bc7bd8b751f3e1abc49d846d01b61ecc5bb886516d6039c5158c3d09de2dd426084b317e62f1c4a5898f112e0ad40bc891900fe077c540817703ce24f449b87f2931f036c5bb87b309662fcc137493b96e63da41ec8e9d0f1a3af476982ad12f6271c75c8ea51302215c4df82b10996341223ac5fb08e924de18488cf8a2a306c19947b39456251c5bc47098bf6260a06dc0db16ed1af659589fe8bb31e344ce45a7854e14e2286cebd08bd136605e870904b512c615c888a89532da42f886bd0a11117e78089a085bf01540d142578282068a0a8c8591001036e26c8b6f01ce28ac12b84dd16e6225c34e84b1129613bc5ba846d128e25044a28949187a22fc13c88e701b6248c3ca82df1bd6362c39382150016161c13c84ef16ea2cb47e584f71e522dcc23783d91f3e3a747b48eb11ef619f40a887b31bae34146f1827f1bee154470689d30b1a377c70a898e85bf2da452081f70ba21c6c41088ed0269095e07384f7117e136451589411e02251c7e58c3d1292251479484ef16ea117c5b983d91ed2252c7bd846d16de19f46f58d8b0e4e08540058f9f04ae22fc16f84bf0bb221945b542df9f3e13dc45f846f1e023f2c79484ef16ea2dcc1ec8f691d623dec33e8deb1b161c9c10a800b08da09e45968e9d02a2) (ReplayFast.packedGroup 6 0x249c47988ed0666064c287409d960a1472040cb77117e2a5468d8b6b16d204d435683ff10ae3c042558949128a069c0fb87c708de340c13f8579042a002c4ef85c91bae378c2c28f291c2a1d947e585910b1e2fcc0dd8f9f05da14cc07f896512de3c5c77584031b1620941a4867d1bbe24344ed829b0f8617ec0a38d9f137e141c2a98a0505a226043c88595069a02045b585770152081404e40819bd6155409287911e0211bc5bb81bb1f3e04f40a281430dba05044c9855b03fe083c41485bd0aca0f3c1d0853506aa0c2c03d830f01023ac448c8f7b1ed229aa0ffc32906de3ac474e8f7b16ea0c8c2cc834d0f1a3a940ff897300b50496696812514ce00b475384d103fe13bc27b8b751ef63ac44f2805a813b048c03e809c8807100c3e142e796da183c55c82e6832f27dc0cb456f96e613741d7455d856a15722b2c5650add05d60ba820914291aae0d086090c4509b61368db1042a1c9c6c58bc91b6509a65b4803f04d109c6355827086c302c41b0409d8d8202720b2c16516f1219651f8b728853194c214469f8ca61a7a390c72110c924e63908a549027204c5b7470992722dda26cc0af0e11032e06584d885870b0c5bc472983361ca2166c2cd16d9263e4c78b7688ef213423b451f9416147a19ac4ef06690a7e14f8b768c8b2504322493b92762de2253c4a716dd169e21685a693071d0c4c147398e722dba4a1c741142d0cae1958b78888729345b9433988860ce21e2ca9316dd023604683c48f871f0c5b74833867a20ca262c9430989268e00d8017043d2586010801d043d0b5e2be83b2808f0b5c15c804692bb25845b548d593460a1a035c45b00d6077a26acb7706be2f1426a489d8dfa13c23d4c4b306e101a644e895c8063080c018806888af2dbc2f487a881d3053407442fb85f6115a11ec8d905b6235407f406b807a01aa027c04f05c1013602e804d050d00c6101803104792a564fb81d29527126c611849495230ad40bc86db1786075a004c85f156a002228ec2b9143a1472543c69d09992a161ff89bc95071d145b7451f911a147a524ca671492156a53ccb6913a21a9a502ca05142129564328980876f0ffc4f783b694a33c7c1a5428b939609620c1c28b03052916168812a946f274412c4a3396da06bc27786b1088a284a518cb85066e2a642344815856a2052509cb6d0b7a068c0c28746941f0634164828693e3251c255449f894a127a4cec08900f61ad2350c9470d410a061408b728cdf19bc5b543a196ea082410685bd061e0e820d8c0a50361021e3c287e9010e067a4c7c4f7053d216634e84d0907f2dbc41f88590a0d255e5b785fb0a75254e41a8b6c927313dc14f43618e32192219ccf7b1ee23e041b08f970671065e45f81968a7314e45bc44cb928e132c5bc443b96da13dc02b843a8dbf15dc36f4417917e105a02dc92f1e1a3c842ce82b705763bd42d88f091e3a27c2022c05b008a0eda49bc57916da367c6d38a74921b377c6fc867291bb007400b809f05c60eda45dcb75157224e243ccb690ca2273416b436986d20c5429a43c5878a027c09780c490df2dac04f853700b6048a1d0c68d0741219e3e584af0345219613f85791b4e274c6f08299140a09c234ac3150d29204e2fd8a0e8fdb3e54371c44f0dc51d6e2fa8aa50eb51eee34e85308f67276c4c0850d9d621e44286477392521fb2355c2bf14a117f65b5812f0bf903963b98f8c81c7038c07281d889af3c043554085810a135a3b6c2fb0b791cd65b58d1b0d5e1c921cbcb6913be0e5a398cb7308220fac3354729902616ea365cb77082213bc26946c99d3a0cba2dbc94b128e15cc293458b929216da23bc2b902f20762212c50505721b22204c2b50d950ea67be858b16e909c613f85791b4e274c22c837d1422375c15f8271121a156212bc25716e50bd62b9831714021292039c2f5119611dc2128b7900e61064211848516e901ce17a833b067a232c2128b7908ee25244a285e91296272c03987290e6a0ea425d87c3109a2da43b68409146e17b437587308edb21945b5473596e6225c55285db131d1ca617a833b067a232c2128b79136a11dc4a489450bd225040e983ff129613dc5ba842b0ae60c5c25282ef06ee15245b58b730cba225c55287af131d1bae5528a588a7315d4177440983ee06fc51b42f585ea14e4375841f082210245ba46eb8a7213dc14f4645917e1baa2a1c64510cd135e0bc87348997252c4a3893a88071cf439d81f709950bd617a839513961ec43d789bd137625140fb85e9122217921b1c9cb072626ea17ac2f516d22134282873d0e7607dc26542f585ea252c4e242f58f661db45b585390806106403989cb0f760d8c45f82f510f202ac26b878504b2074c0df89451292244446e81f689af2dac3f4841909d2163c2c8854916d6015c51b87290eca21bc39889530a8615fc26b818f026622ec3fc487996d6015c4aa82d10c2d21be3b2872905dd0d8e27b87b306c614e242bc94114611eee3b683fb16d51ece29c876d16d6106403981bb037228da3b6c85f0c2d132e5b48a3305fd100e3d9876d09ee14e420c84030d3a132a3d9c85f0c2d1db629c841900e613dc3d9869d09a206ec0dc876d16d2197451b8b6a8f671974265476d909a1412151c2d10545132e44b89cb16d613dc265831716ea176c4c789c48e47))) (q (ReplayFast.packedGroup 6 0x6542428949128a38542378d0304fe15e410a800b16d2277c2e48dd71bc61614412890d0b1a23c4758859911de377c5b98f9f07b23dec7b4892910ae3c044f88fcb16f222fc79489db0a1a260450889bf0c461c640a683f30a9a047c775866d048d05360b7857f080a252c0a689c0832b2da44928b73028624a455183db0666306c28a40f79a0609fc2bc821516d2277c2e48dd71bc61214412890d16e63e7c1ec8f6913e23f2c42b8f2908de23ec55c8eb1137e1664508887d0a1a38544c040f196d23c5c078896510860bb2062c4ab16d1011e0628b69008e12ac4b4819b0bd61a2c0ca81f6808f2da44f88b7901ee106406284dd027a066c5b485eb0bf20bfc0bc84dd13be12ac4a2819905721a0c02385c10f9a254a0cdcb6913be0c920ccc4e3032b05243e140c596d227c45bc80f7083222fc4ef853d09ba06540e7885108ba12ac09a87c7152a051c27288f311da2dac1f9896b02f222e413782ff054a222c271808f0e361f0c41085fb05de149c5b68591035e082c2e081dd048208e4104820d041e16f437d809f0189065607b8b690332067426e89f116f210642a48179027a027416d864d136604d43e388f311da29b4177857f103614540ca819a833303dc5b48143061a210c0cc82db013a1ed43d240c58fa603120cec4dd16d227c45bc84190f6a06745448715163204d447988ed14ed067616d81c10c9a26cc17f854902f204f41178b191036112c5b681af03362c1445c826f011e16f403584b10a61066e0e688a514f62a2c182409d93e204d43e388f311da02720cccb690c9a1b4c152414d91e6053208cc57f0ae6214a07bcb73112e2da445f845d01ee07ec2e840f7924a2dcc5b481431252051c1ed84ab112e249c45f819901ee13ac582896b061a0a94271815b0226046441e414393ea04d207bc84310a224945b98897143a050c186409396d2277c2e489f116f2152420c84ab099621444938843026a0e7c58c88f511da23cc3e38179057222fc536825f04ca024c40f83ed013a0b6c07b81450e360be4308882d105e1ffa0a2c8530a322a2c22d409d8e2a2de42a4841914da0bbc2bf895910a622e2040c5c716d2277c1cb80ff023e0682011c14516d2277c44b832516d2277c2e48b770326108c5ba81450b8e06ec1a48081083e106404e84cf1ef6069c0118b6913e23f2c42b8f291a0609fc2bc8215104a37946eb890d16ee13dc758800b0b0a0f647b4846f03763e7c15c819b02f6077c0f98e9d137e163470a8a110b321eca0cdc843153e2a8c4ef815d073e26f2011c397004606820ccc89716d2277c3fb83df082a2c2c1ed819b033905765828a7b09e102765b489df0692225c0dd81a71196009c52c88e50ee62a8c54f89250a6208440ae8843033a066404e419d873e26f20aec5c716d22a7c55189df072e0bb429980ff047a06842e586fd0e1e047c2808b0512d605741cf89c0832722fc04081251d6211bc0a2889716ee06ec7cf8d0304fe15e410a800b16d2277c0c988250692379409c84cd09a616145ba8f7b004e0f642988e9d11ca1dcc79489f110ae08340f989231f963c0423989bf0b9237845088dd71bf211c443e858d0f1a166475e8ed3055a167470a898108be3a947b4887b100a08bc3ca82aa832705145b489df0dd505160408b7703763e7c681827f0af208540058b6913be2dcc7b584191d3a0494758846f028a232c0138f2913e2215c7e585c91bae20146f187b5045e38542c28deb064637dc2cc819d0d3a04e423b8b751ef603fc1028b7716d22dcc20c89df03250816472877312461e541aa8e0d13b614344c08e091be6377c412893703ff21741bd419d96d2277c1928193869204f20a2cb770832137420e412596ee0cf437c4023912e2da44ef808116ee06ec45f802308320c94472869d143e289c09c84d316ea11b409a871b0299008e45f8b69028e0514092889716d2277c1928b05033a066444b80b516d2277c0408b770376069c552869d02722dd42e88a7b09e205ec08981190a0a195c28e84290ee61a745528b05033a066444b80b5034e2da44ef85d114f6047c278864d01fe1aec089811907da147424a86d700460094522414d91da0cca0a3c9df16162a8c42884e4828b2da4421853302b6141c0a3849a82732ddc277842309a504965b488bf13be049454f839f137904965b488bf13be23a4493839f1379047e16d85cb113902065b489df16ee2fcc0dd81a70956215c45f81350f8e07dc54a83ff0d5a27d404082b9109a0d2409c8b7717e62da44ef85c9010221341a4813d1a0609fc2bc82151bae378c412890d0016161470a89db0536377c33e8d8b1086214445f8a951a362dac09a89f513d21ab442b8f01095625244a281a703ee11bc79487651f9616442c781bb1f3e17ec0a4811f1b3e26fc2a98a0513021e442ca812509de21cc1668027067a37ac298847711ca1dcc7588555041a083c5b98f69061a079c2508b0514d614747be41398272053424a82d1028a28345ba84ef10e615cc4378027028105160dd8b7304de22e40bc8425011e077c0128226827321344ef8b77069204f44218851057206ec09c817b0222076401384d111ca11b427788ed061a20e45ba41398376051409c8495054613bc4208b74828b1ebc1724143960a13aa0a0c3a10a6104f644c8a64824b210c42889df11ca) (q (ReplayFast.packedGroup 6 0x26d401c82b5104a08bc6c58727042a37946f581a71c2a08cc4df800b0b0a0ffc44c85210752107c5bb8f9f084610642f7849f16ea0e9c0618d8b1a0a0ac468d8107023a03e401a824507d5064e5b58b77084617bc5ba871d053a1bdc55c860f114e0a9c05a874105ce064c3bf821103c10a9e5b589fb03410a763da8b6b137e08bc5bb842316ea10645b982b510ba0ffc290841f1b160fe41fa8877053a09242e781d907c61a74155429d96ee37ac6c58551104a375c2cb8ddf08b237cc6ce8e0909ee37fc70082a7099e0a741f343e39a322dac53f8a7d0b9608ac38283e287d712e40ec43e39a0a0ac21f0cd8b0e4e085400588251bca16141178deb137e01e44da81a71c2a0ffc44c85210752107c5b489fd16ee3e7c211841916ea0e9c1fd80c393a23ca45ba871d1ed22dcc7bd8e9d1d6211bc55c88bb01861dcc3ca898d07b6200c6ef43df9b3a13e21edc1f7109d0ef670a89da85570aac5b943af845e38544c443a99f9614b47e443a79f1a0f642198b7287431b1c5b9439b96ea13ec21543979a060ac21c6cdf71c190de6257899286e73ac423789e486bf15fc27e435596e6162c432434792920de21a0c5cb02b506560ca8b78866b2dac42f83e0838b061c2e181c504050cbe46286b2863b1a1433f83e2860b27bc1a042fb8e0e1d6a141c4ff05050b36595839a855713ac60a84f4854b26f462089ba854711b4269404f96da08340274265917e0c4a12fc5490e91090623684d4844f2a9426d4205856e0d2c15d83a883bf02bc05888c713de24520e7cc2d11c1073613f8a6913a234120e3c0db137d06ee7c285ad0fd905c65b681bb00a20b3202ac171002a26d42a480548383223c473869d0b8106765ba84ed084611a20cdc85d0fad06660fb89c4832b15cc1a34193834205ec0bc8649141a2dca07dc80101f61fe20c2cf7b08f63df20b9c5ed0dd502760578393013905be02c805300a20dcc5b6415d96ee12941af415b919e2dd20a6c9ad038d00c60188185034505162bf8573071a1b8209dc69d074d04ae2b9836b0d61024e1d78092823f012c095411191960dc207bcc2d11c903c626e86ca81d324a433040e586120c02062c9cb14b1027639e85e481272dcc0d183eb05f502062fc88e480b715fc2b9831d02dd011e05684d2807b2dac2bb80a9059201f409180450345008e5b48143117e249422e84ab026a23cc47688f500b62144421830d007a18440fb808116d2008c255813511ea22fc01e861103ee050c02d884310a20c344f88857008e23645bc8bf30f8e2a545b588ed11e60ffc4a2869d0a92024c0bc819d0f6a145c50f83bd02762c644ea8495117205145b682d1011e11ac27781af088a21a4509408196e60cdc2e8815d02222c6453b403d924a2da40a1805b10a2210c072830d10ae249c02388d9004612ac07882b908de3a74681827f0af2085400589df0b92375c6f1858513e22de470a8323026a23dc7588599117e2fcc3e380c5104a24344ed878d1d7a3b4c1568d8b152a346c5b583ff128a117434e8fcb1e5217ec7cf8b6d1b3e26fc0c9867d035e05cc50889811d4a3ae44e380810a92024c0bc819d0a2e26d401e8a1f077a01c434688b881033c044ec8f0d0b3a3da44f385b112f60cbc7758f7b08a615cc257882680b711bc0238e9d1a0609fc2bc821500162da44ef88d90b92375c6f1858513e22de40118e15064604d447b8eb10b3222fc42b8bf309560314412890d13b61e3475e8ed3055a2a545b583ff128a117434e8f011f963ca411e82ed12ca25bc78b8eeb010217ec7cf8b6d137e064c0d78a1113023a9475c89c70b62016c04e8f7b0f6a08c411989b509de0cd4386850700ea027c1688919088a0faa040cb690956011c46c82ed12d608f445f813511ea251449486650a0a184404e80e901022dca062cb69109a100a011cb69008e249c492814313e203144a589451292008c13c857f023e22a407b884d15520bfc2d985e9047a12dc4b2896b071e056c510830c81ef05345b48047028627c45bc88b901ee2a2c547823d10a2210c18640f7829a3dac23780471d3a340c13f8579042a002c5b489df11b217246eb8de30b0a24a449180c51296215c4f880230c321e546f58df71c1a163470a89db0f1a16545bc82790ae615fc34e8fcb1e523e3c4128ddf1ef637ac2bc82151bc63e7c07b80ed15721c744788518829b2da44f880470046047c4028b79018a252c13c85730afe050c5518a1f144e06740b7830d0e2a210c11e411f808e3a74681827f0af208540058b6913be23642e48dd71bc616144948923018a252c42b89f1004618643ca8deb1bee38342c68b7904f215cc7bd857f128a1a7449281431f9622fc794846f16e63da424283d9154620941ed8ddf1be6382443e878d0b2a03dc26c8ab909fa07da07bc579042a378c6fb8e0d104a377c6f98e0910fa3e7c5b689bf035e15541d385590a19008e0628d0304fe15e410a800b16d2277c02388d90b92375c6f185851d3a249449189290286215c4f88fcb16f222fc794841f0832108c2178b731ed212147bd83d9154620947cf83db1bbe24342c680f7023e08bc4da8e15034e008c3ca81f716da03b438c88f10665047e46c8f7b1d3a340c13f8579042a002c5b489df0b92375c6f18585090a2094486858d124a2dcc0a1892915460f6c07b892701e2) (ReplayFast.packedGroup 6 0x15446eb822f1bbe38545bb8deb130206d46f980350b2e382400d8005042601ec1158603043234144fb83f08007030c01380c91a0609fc41283af16ee10645b984231c2a26045b48045021a0454012802b0f6a000c01685f1110a01ea016c0450186009c01580c9004a04540868e151302340c13f8825075e2ddc211841916e6000c4fb80c3004e03245b489d11a0609fc4128e15130201140868115004a00ac28d852b0f6a00dc02280c3004e2dbc43180c916d22744681827f104a045c07a841f16ee10645b9802b005a069c290832d0d4e211c2e5831b0c860e4c0d089c1111a0584155802f01c900de03d822f0952113415c807d00f1000e681827f16d22dbc28d852b083e362c3da80030036268c1be84591b3a00d42ef87390b961dac3b38068806b20946eb822f1bbe37ac03c8df3047224d2017c69d0c3d009e5b7852b0a36030c022802f004e107c4318b77084610640da8b73006e00d43548b691a0617e413f882500c6014a08bcb690d46180c284884700f50396022841f16ee10645b98d0304fe20942118863045e38546f5829d1301018e5b485f913a22ae430789f7117e03d4031892911e21f4416d4063839e11e2029cb6913a22ae430789f7117e03a4180807b114e0cb442386ab0c860c6a017c059023a045c4fb805302de0ec455c80e4804f030c0068063004e12945bb4027808a030c01780271196069c20f87b5157227dc3db86f701d2248c4538b6f16ee12e409680c3005e2ddc25c8027005104b66eb822f1c2a37ac4c087951c1237cc6ef88250cc6008c1ed894903fa0d82084c02900f50386108877e808b01145b9841916ed01165bb8d8b1a36074441283af16d6011435782b11a0a03846ce845906fa268c33a807b0f6a2212070c04516d6030c6c58d1b03a220941d786af056234143f488cb13a2041c061804516d61fa425c81b51a360744412803900520382083c773125217c40e740e18e5601ea022cd1b03a220945b58d8b075e340c15884af16d234b469786dd00f6030c0d38b6f065a107c295850b08b2367436b8b770846041c0d081ad0f96146c02280270972162c55c812d0b7a14c2022cd1b03a220945b58d8b075e340c15884af16d234b469786dd00f6030c0d38b6f065a107c290852b0a1611646ce86d716ee108c20c85cb01c2041c0d081ad0a36064c55c85cb0d3a0aac4e8858b11261a6408480448327133c0f98b69034e0cb40d08643108e06b417685f90a6104b62e58005034a0426389891706660f043ba41078b962ae4453815a81c3106468d81d1104a2dac6c583af1a060ac42578b691a5a34bc36e807b01862dbc20f80e1016e231a070c1a703422da4321884705da227c46882aa818726d42178b7680f7375c1178ddf1c2a37ac6f989811326382200fc8bf003d01e66f58d8b0aa220946eb85971bbe11646f98d9d01063822014c2430492076200fc01f08462dda00fc079005234640e88825136a0ebc4df8d8b0aa22dac061851b0a562dbc70a8981003e14ac28d8b7516d634640e88825137e27f411781ad16de218c01c8899083e1ed46f5844d00f6038421a8b730d3a0ad40418e091be6377c6eb85cf0556172c33440e19bd609146eb85311bbe16f46f986f51c11007e6ce845906fa0a5c6d88db31a0a03845b58863003e01ec203899d0c5103864c8821f16ea146c295841f0f6a2ddc20c8b7314fa03843da822f089903864348309045e165c0ad875f0e71020e6ff86f5047616fa014c079136a00a45b68217075e26fc13f8d03035a00e43f480e10052020a070cdd7045e0ad46ef8e151bd626046f98b771c1212e46ff823b03b1020e10b83af137e09fc6818b6d0fd200e412284b916ed00a608383af018638544c080291a36074403c89b5001a2dd428d852b083e362c5bb84190bde2dcc0418027067a12e455c88bb063201ec4c8826306fa0c0c22c82bd1b3a099c04f89a481072dd455c88bb0632011403dc07b01120eea022c1d11b1626441be84591b3a1fa45b48d0305621f2c25789e1088100a603c89b516de146c29580630f6a00a41d3822f16ea11345b7807900a6003442e8b75083e362c55c860f13ee2ddc20c849f0bde2dcc5b485a9063218543c5837d08b2367427b8083008a0c2441583b110d21ae408683ef006e2782022c92102b624a42e5402980f226d4006885d16ea1c7428d852b083e1ed44558ab90c1e03845ba8ab900f226d40d3810900f226d40168029004e00bc0c981c31156146c295877104f609dc13e8089025a01142de8207097e2dda0e1cdeb048a375c6ef8df31c1237fc11d82390b810426407874113ee0f6a070c9f716ee1edc37b84190bde0c243ba8b7306da0ec443480890156043435c85cd006e038408481c303450e9e19e8b76853b2da45ba815b14fa29fc1f786150d72172c3888e011c1237cc6ef8a791bad091612482430b81064e25c8b76820f20940e88d1b13ee2ddc412827f1a0a074468d807900c6340c3c2886d16ea030c28d852b083e362c393841916e6041c01c81b510661bdc4558ab90c1e0c64184877510d218543c583b10112274c08b8da70d52367415a84b90c35041e03c89b481f3369c4e940c3818609fc68283ff0269030e03c8b6f07fe22643da8825075e26fc11989b51c2a069c4c0885d07c20ad401c819307c201e403187850d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec43d787988337066c5b742718e4209c20b4c1b902d1073650681cc837706ec5b642a7915e2dda03dc18900f50a76586877681d322b45bc409d8162027200ec01d16d901560748b78801f003c02a42999182260a14bcb6b1a361abc14c421d9186254428f40db9c2a367c1368deb043a036c2cd8937052d071e6cf826d042e0a7470a859b13b6071c15341098b0a0422165c9db0b350426084859a852f0a5c4ed42bd83a215e2153cde51bc20b4a152cdeb091a0e3214ec00b1bca161214bcde51bee19ca149cb6b1a361abc0db422184da375c0058de30b0908766f5800b0b0e16142468dd71bc5086e110821b043a0f32147cb6d0e822db443182e6829b1afc0a64283857e0a4a140c17b074109f64e882a484f72db455c852284ef02442a6808484c30b3c2008282810b08c439f400d802600344da8084835720dc1a48a1481ef2dcc0b681ab05021db450a406d80da0982012c2db01ee00920e0c6530381099e430815080d7092403542638ad2205a125cb6d15721e62124c08f08a909164a382ca82fb2c444a7416982d205f42188502848727cc4e0424188de3ac474e878d1d7a3b4c1568f011d4a3ae44e3897a84732da42fa80fe84571e7c42f85ce845319f45b642238d222dd20fec03f0bda07f210ccb6d105206bc3a3421396f21524209822f0a7107ee4e389310f7a157a0f8c9a30f36264a0f0cb790a9229b20ecc9df0ee5073e44985131361054601781510619073653f889c838727dc1ac41bb80ae0ca200ec1af0042007400c84ef142506d63ec8b6e835b063c38e81938fd626820b7cb7905d2311c3fa416196e61c0c2ee414b9e2a26bc78b40df89ba037a0a2c02d1d3a1e3209ec77b037504b62a4893a824b172c2e8805a823b23142e2411590da045208bc3b90a6a02ac2bf87f8822b183c4fb8614821b2db46ce849701f1042648689da81eb0d045ba40e9880a2fcc17740e5846a0b5206fc4190279020644c808081972dcc3138a3d112e25140fd8354818707a441b408391a6155203dc18f08ce0eaa031c0cd03bd00de21685e2805b164c2ca87bd1d7900ae2b988808007362c0018b6b1a3207444128551075e2dbc4df89fd10c600ac6eb822f1bbe38546f58df31302165c70484590426201c6ce814b056234145bb81af0106006c03d802d0e0900ae0018d1903a220941d789bf1b1600dc0018d1903a220941d789bf0f6a2dbc5b5839110ea14ec3b58769005500de6ce8459052e34143da8884805b27dc5b5402b96d6218c0158625152900ae5b589f7066a18dc37f82a6800700ac68d81d1104a362c1d7802d0cfa0df4539800316ee06bc031802d0056346c0e88825075e26fc6c5867d06fa00dc53940639bae08bc6ef8e151bd637cc4c08e091bfe084c336823b0472018c6c5801b095e020c1cb406380f62ddc0d788bf13a20b6c2f8869f11c2226434e8c2d04dd00de0228b6e805b00ac68d81d1104a0ebc4df8b6f1b3a21746c584590a161abc147837d0cea268c48e807a80570394682827f16d200ac5ba8b7701962ddc3da802b16ea0394682827f104a0ebc4df822f089a38544c08deb04662dbc431802d16d2000c6c583fb094a127c00083750622030c28b8063006e255c03c88690cbe087c2e6837d0f9211646eb8d9d1bbe020c3cb40c396ea26fc2268b77093e0c441ba84a507f61c746c585510482135427b84e709e6367422c837d0b2e36c46d986750446173c20380c310d208a43528144819720945b783af137e2ae470a8981045e218c6c585510f6a018c01b80cb0cbe17343e480df07bd032e43a860f1572032c4ab40e593ee04d206fce15130208bc6f589f71bae377c6f98e090106006c03d88bf01d1020e15a82a10076020a044c02d024a022400989b4819727dc45388c71229030e04f84a51066127c16080c3062215fc1dc81530de6138421340c3833e0b044bf408996ee13dc0ae4079860e15140448534805700ac5bb81af16de2db43a28b6f10ba1ed4248406984fe1162031c1af16da1ed441a402b805622fc0e640539132115201ac8470ca22c44065402b904a0ebc4df8d8b0056367422c837d0cea268c01a8d1b0a161abc1478b6f10ba01ec4238036808b217448e40378f6a141a01ac8bf13ee074a017c927124a1ca41c085ba805b003c00a89b48057362c41283af0cfa0df40158b691a0a22dc45f8a94805720945b783af137e08bc42e8deb00062ddc277802b005a069c4e8882516de0ebc4df885d0f6a125412c874103ed00b64658825075e26fc3da89b50002204c22e402b89a221c434e8b731c2a24744c08dd71bbe37cc704802993a222fc109866d0049009e4f78134804b0b6c4ad86988007030c0018217075e26fc0e88d1904fe34146818b6d0fd2232c01c81ad13a22ddc20c84b916e614c444b820d0ee60422001c00316ea108c5bb401f83ee189a001c7b5008a000c117844c8007009406180031a32074441283af008a2dbc431801f16ee10645b9832d045e10645b981b513fa00e468c851b0a2214ac20f8d8b0f6a00a42e784b90d3a090c125824903c2009c015802d07fe0f8c1558896805b01f4055864a805707440d38d8b0f160eb41be821908b234146ce820d041207c435480df03ee0e64313402796e6224c53e82aa804b030c0018d1903a220941d789fd007201145b788631b16) (q (ReplayFast.packedGroup 6 0x1f4c43c438f96ee10644c7437f91d623d44de437b96f215cc2118526841308241068b6b06f600f21bec22f046d0dee1fe83f70a8101360268666850f2de4117837a849f093c143437b848a28aa096c12d16f10dc60cf85ef08110d261ca87af11690d063be86e286630a4444142959bae029a09ec2950279098e7b58b7304c615a41a58f231ede20c218dc4871e023c220bac4dd02e90c561ff89f713de1d8c03e42e187fe0482161cb7508260e8a15ccea506350a2e15a817909ba078e0d781e2844f089c5b9407996d60b445b7807908c909fe20c8765066109be39b869a84ab08e41bf42539d4e118211ac4dd04dd083e277886a837b06f45418b6c8407094c5b741e59c2a276a0efcf8d15323e3a0e4cb6f16da092c3d78812838b3c043ef419594de0544156410d81d604346c5418b9b3a0d220aac99b068205463de8eb8828b13742054133928e252c0ca411f96f208bc07440f396d604c408f40338b7a068c019853081d709fc4e9892d107601a2072c79f09bd03462ad821f133d029e50c888306060a441c040a38cfa274a050c2a912ea1bba04cc67d133d01be42c8a4080c716f450180158b7a0f241e78828800f107c5048a0d16f22ddc00380ab028a028400a84ef035e00dc32288bf10b203140cc89cb0bd6069c5428b6900fe1c32021c3a7051500565058a0d16de092c057819880232dbc0508a6314b6282c504841f008617440d38b7716f20b0c00880150f520792021c00701d622fc12a4013802602bc50681988027283450580430ba20284504841f00c6004c5b7879f0e59004e5bb84ef002617440d38a0d118e051400380ab14122de42c78591035e1f1c1bd81d307fe15cc29b807d02aa043a031c1a716ee2de41b881b90585010e1258b6e8027005400985d1034e28344638007015628245bc806314b6297c53080070316283446380430ba2298c62189ef03be247c0688b6f13720f143e1879f130e21843f088490b120542031c70d07fe074a021ca0916f2010c1ba81450ba2069c0218a0916f208d40508a0d1416107c0d381c50581010e5048b790aea17440d380a10316051400380ab16ee29845068a5b1416107c0218a5b14c228245bc80150ba2069c0c58145141a231c03180a116ee282c20f8b6f049613bc0d784d10d3a0312021c0e5046a163c2c8805516de1e7c12587f10e5a07140d784ef031a0b24507891d078a141c101819f09a201bc0538b6901a20ae410781c90146010c1f3813303be026407941c596de2ddc3cf824b0e5a06bc27782c9038a1342087c747021e0f4c2de41e5815e2db42fd81e481430dec4e588cb0316051400380ab16ee28245bc8a61141a296c20f857305c213042c7859109922dbc0cc81d30f8e2a141db83b108f60c5405081a7141226d45bc40a180aa0284087898316d201fc499839086f7250442542e194122de42b9841f04aa252c13c42af920e28f212ac9cb1375094e426837a843315cc18b8a008317062c2e88a0916f2051400380ab0432062c2e889410dd108662b983fb062e0ec44a586e88397072c5b7418b800e03ac5048b79015612741ff89970ae60c5c3e383b0828b2dac0a285d10cbe001a0a2cb6b13ee23140e940fd8c9e03f44e5817c82072de42b983508063276c0a24007800e2dac4fb88bf03a5001e5b7800714122de420f857306a222fc0e989f513d227bc1ff800716ee28245bc8573141a1f1c02a83f3117e00c45308a6314be296c62189c50332250c0d3860716d201fc0c581030ff5062e054818b0e190796306885d0755073e0fb84aa806322fc0038a09141a0e4c5bb8a6114c6297c52d8c43083e06645bc857306a22de42b987c700aa0fcc5b682531396074c54289e913ea040c3fd81af031a00c20e5c5e9036900c6164872f006105560c4847b06ee067a087cb6d0e8e08641e483cb0b7900c62b98b6d031a02a43b8828700fa013401841039396225c5bc85730202040c0aa81e109b62a7c551838e82070b6c47285e7019a069448d81cf0ef10406081810f114902561ff89ef005501e602b8254800f0e642e881a714122de420f8573120e0e6452f87b514c60e5c3fc82d10ffa0df41c98a0916f215cc5068b7703ca14942e881a7136a0c5429a8233118e074c1ff82310e1a027c2c8858f16da107c4e58259112e0e9c00e81af088a284c34683c9012a0f3c03c882909760b8429881cb02020f745c18023055e001a1d4c8971396239a1d3c89713fd0e6650680af03310e5e504822f16f1018e0668063122a0ffc160869486fb1ed45048b7914c6297c117837c872728345bb8b6f09de0e4c057819887272834505824a8723069c42a83ff0e190e066f5899e86fb21743fc436d87fe12721b0c4ef09790d665178a3506490d564a38b790a92132a0e8c1d113a624b441d89a886930af46d3892d021a362c4d4422985ce269c6c58497045104262c181088597002c1808585054a0b2a092c0b5024906de15e81b686833b5449743359daa2762156ced505590cce76989d8805b1e44016432d8f223afa194c78d00590c6e3c68ebe860f382c43e43039c162602136c26d1bc5085610a8de2860308546f2400b842a002a158c2b10aa50bb6158855485cf0ac46f0427f84fe154216ac27f0af107460e88550838b07145b64117917a045a018c03116d903960728b78859f) (ReplayFast.packedGroup 6 0x2dac5b489d1009e22fc542891d05a203fc7bd8fcb08de3ac468182d51b3e369c53a83010cfa362c03489a705a6002c2c28e1513b60a6c2cc8789040a38540278b7716d22474430879f107e06bc20c84dd017a22fc5b489d1137a27a41f88b69117e1ccc42389e30ca2117427185d100b615841a840bd96ee13742a38d9f05a22da44e888bf16d62a141b581af1ed602f45bb8d8b0cfa06bc68182d51b4e29d41808069134e0b4c4ed8eb10016161414d846f0b321e2426e8f9f1ef63f2c5b488470ca2035c794809f048108165b98f6907b23e7c794824081ff0dac4448392813f2da421e87c1041a03fc2fc8530809f2da4027879f1109013e0278b790f5605ba027c8bf009d01965b98b690c4e19441ef84e2809f1e7c5b484a7013e2da410488f916d6015c5b489d116ee06bc27b891d05a2013c0328733040908265b98b6913a2211c313858b13c6194458884e30ba2035c16241bb83120bd204fcb6913a22ddc0d784f7108e10644c782a7067a0cec2c8858f11f224744118733137a2dac16883ff00ae06ec22280650ca2138c04f81bf034600540cf830b014a0ee2102c9e316d226f41ff884705f219444b6809f0226035c0d1800504b507be78085b902963c320a8cf010b42167478683571dd605520a5c33302a20cd2092c40d029604920e2cd2f0dba34b20d4c7d503be2e12066cf69019a2dca0cbcf7d16ea128c23789c6819b128406641619b16367c164867d1c2a000c49c818310cd04e67808f0d0b42169477582b2824b1e1c3c140f596f22dd42b982c308de3a742468eb11f963c044418ea51d72271c77a85b91e12081478e867b056a078433c823f03510336239834080b33ac45238058817b104c44483a50126012c1b740899c0220646ff4079817602f41f2405988de266a023c04716f2251c4e2404780f208bc02c8c050c1618145bb81af0c8e011c02c8b77032e272c21188bf180a15cc1c88278808f2dd416e822b0b8e17440d085db024a02244e580cd0722106426e8439008d022647f890101e9016603c822f00f22da402c8b77035e2dac4198b77011210bc4da40ad9d3a28e4230833480b3016445f89cb112e058444b8b77035e04e421181ef0ae6194c26e82fd11ea02b4427416196ea176c32983a711ea213a056c94b04f1016642b8f291d6201e468d8d0516d20b5414980a306020a941de8003148e002c2c2829b005a11bc53788bf1e022ddc0d7867d1b1612346f58b6b0d5e3e7c4e5805907b21c8c7e582091ef63a742868ea51ed23ae420c84dd138e134c19a80ad1e1a11442d185b9142a0adc0f982bb1b3e09d40b081c484231b242b341c586961b240e24209912e2c445bb81af02720fb40f784dd0e060e8202cc897139622fc5bb81af00f2000c7588b751efa04e41f68e9d063e3a941348eb90ed20162103c1c5069507be44b8b77035e04e41f6831f11ce23d41ed405996ee13747b48f291e0211bc45f8b6b1f3e2da402c89cb112e0c7c31787a311ce09a449588f50ede25c41ed84a10a7e07ba0f2c9cf053905862ab8e150ab50406405848e81fb0adc7e5863881ab2c4412d85310c9e084440481a481a7269c17387251b16137c6cf408789de06bc103407996ee2da403c8059010e1064122884f11c60b82043cd0505aa002c1f78b750b8e2da403c8857010e162c1dd8d9f1b4e19f44e983010b0a3e7c23783d91ef601647b482571b1601a44d382d31e52034c45f8a9481a72dac68d84e902420a5c3578eb107fe0ebc70a884f053624e44a385991f960902043c5770b8e01641b581af010e065c195408796d604841ff884f128e2524122834f077610bc2188209010e12fc1c1407980f2035406989cb112e22fc472407987de2dd42e380fd0b163e7c68282d50776367c6d38eeb16d2215c03c8eb10e463f2c237800b1bd612342c383d91ef619f44e98301054a3ca408085c70e46238c115860b019a252c2e581a10ba2016c294410196d6346c39a86af0782079470a829b0f121664523834d0202106440241019ed2095c26b8d8b07b903f65b483ef10ae01e47588b750e463f2c2378d0505aa002c6f5848d0b0e0f647bd836b068a3da412b8d8b01d60c0415280cd14e60f040f28e1505361e242cc8a471e523e7c22f40cd8b8e08ac30586470b9606842e8816080f322fc5ba89cb112e06bc48988fd121601e444b89cb117e23f4485891312221c8c1b5884f1292239406683db05b21c6c07e40798b16239447380cd02761744217843100f203d207ec821065501e63cf8897162203f4115810116d6173424f8785014a01e2179c1af117e04ec06242dd95fa2dd43a7860b04560bcc2e582dc87e3174c14e833687df2ddc4e58897035e22fc1f68133109e23d447342439282090a1f6c69d02710c7e06689cb14b909ae04d85d684d318bc46f826b063e09a21f5cb190b110f8e75c83ac87c3153429743df96e628340b042e9854e18ac20f82e887bb299c75343d3953e19021e7ca1906610f2e0fd8ef48793369c05143c18cfa269a0a7c635029d0eee30689f8858b044c162825a875f1234073414f829e06921d6c9c706690e5e1cb8ef482ab3a940aa43a3934e28621ccc5ff0af50dbe1b7820d005505561968154868316ac1a043978f12281a029c0530ca50e4e2b98a328723252c4e0409f96d60b4404f895508fe))) (q (ReplayFast.packedGroup 6 0x259c4fa89e9073e0fc432083ea80c3074c04a803b041a14c202dcb7916ee1644012801f013e0c5c5bc836b084615cc0d7805710660fec500812b0ef223742de8389070e0efc1e182ef086e0624030805b010d027e0158b6a80b7285416383e6804b00944e58264805722fc54a402581422dd40158b731f3e171c1ec8f69117e2de45b5809f13961e7c2468f29003e1abc68d8f7b0cfa362c7e58e1516ee20fc03e8a850f8e09640e981e5129227a44fa8475066e367c02d83df004a073c682402b8142027c5bb81af16f2007c20c84dd1f3e134c0158d9f03e605e450a402b813e2ddc0d784dd1d6238546c587270016346c0e883010b0a3a74191846f0b323ca400f8b6b0d5e19f47e58f011352269c16989db116229bc0158179142a038c06e81ea8057341449c80c31d4a054451c802a8187299c08f8dea8143027c6c58d1b03a22dac33e8b79003e38545bb84e901422dcc0638789134e26a40618d9e818f3e7c5b98f691c2a362c393800b1a36074418085851d3a0c8c00f84e9054a276c1948deb16d62ddc41984f716f2027c7948b75035e19f47e58ea5065a06540a885a514360adc0f78a39018e367c061c83309ee06bc03f83e902ba0bcc49e816b0185031e3578b7914ce341403f83e902ba04ec11883e1019502865bb809f035e0ba204fc09f16ee007c33e80a11f3e2dd404f8b7307b23dec7b48f291c2a362c3938d1b03a20c0400f84e9054a276c74e867d16d61abc3cf807d0f120b2c1948ea5065a06540a885a50b5637ac7e586e31f2a3e143bd82b703de28e43cf883f16e6079444b89cb1c2a171c45f825903a625244f489f511ee11d419b8d9f07be299c0cc847d1a0902865b98b751f3e22fc2e381e513960f647b4879f1e52362c68d8b6b0d5e3dec70a883f00fa2a140e989bb0f8e27a44fa8949066e11d41ef8d9f004a066201ac46f06e63c04537833303de3c3415b85a1027900962378eb10e4e074418082d3001616144ed829b0b32225c5888fcb16f209043c480ff12721dc468286c5006a17ac012409f9396027c45f8a84813f272c7cf8b77003e13745bc8bf30f3e3ca46c587271a3607441808b6b0d5e3dec5ba867d1f963854780846f117e027c4dd89bd00fa1f1c4a4894505a611d44ed81c701aa00b40508b6b018e2de41c784a511ee05b415a80df038102867588a4714de02947538373066607bc78682b70b420aec050834b0d921f7a052cd8b1292251423a8d9f0cfa385406b8d0501b22a4204fc46f013e3ac45bc89cb117e26ec4a4894508ea071c2cc8e151b161c9c68d81d1060219f400f8b6b0d5e1e7c03e82d313b62ddc5f987c71b3e03545238a6f1f3e3ca47bd8b751f963c040768b7916ee2fcc6c5867d1a36007c5b586af0f3e01f43e389cb117e26ec4a4894508ea03542378eb1038e166470a872703a20c0416989db0bfa06bc0ba84dd1f96247416880f312be068c00280a481db341406b8ea706e60ccc0f78f0d056e168415d80a106961b243ef40d794ce04b46f540d59c2a04b43c440a5908e22fc4e5879f1e5209047b58b11006a041c0a7870306b207f40fb409f9c2a362c3938d1b03a2007c27482cb16f22ddc74e8301054a276c1948deb071e22fc4e58f9f0f3e3ca45b586af16ea19f441f89bb137a01f43e38949128a27a44fa88f70f1211d47528d9f065a065404f8d0514ce25cc05680a503ca0cdc1d48a1f121102965bc8f7b16ea3f2c7b581390bfa2dac4198057035e05d426e8bf30a8e03dc20d81b1014a145c337409f96d6015c26e81af123a0b44318895501c602940b684a480fb074417389a71a0a26a44428d9e80cb2dcc58887930b96175202dceb11c2a0b540058d8b01d60c042c28e9d064611bc2cc867d1b3e01a44d382d301da276c0548577048201f40b0402b83de1b24516401f824e2da400f88bf0e66251a00fc79f16f22da400f879d117e016c5b98847096a129c28382d100560c845b5402b96ee06bc5ba84ef088e108c2b98b6913a2211c2228a850056189c43c865113c6222c588889703ee05f40a4810b02ae0f5c0a0405b96d227c45b4801f0f3a2ddc5ba84dd035e15840f0401f803e2de43d5816e803f007c5b488470f3e12d200fcb69026a22fc00f873302862da417f8643117e17d44e888470f3e20fc0e588a702ce057c0b18653155208f4479830d0e2a2c645448a76809f251422b401f9b3e2da442389d100b621e432880d700ca2da45bb801f01be1a8200fc67d1a060b546d38a751b1601a44d383011f962ddc26e8419009e3ac41698d0305aa002c2c28e1513b60a6c23785991dd60d340d78f011d3a22c44cd8f0d0b42007c5bb84dd009e2da43ce88470ca2222c4f188bf08de06bc7588e151e0216442c781d31e52050c01182f913d21e9c2538f9f022605dc79082b705763a745b489d1108e194406b809f01aa3dac0f28b1107520f4c3ee40d59f963c8415b877b0b5a1b943718f6f1f2a0d2c7c28f1d1ef63c241098396803f0a8c7cf86cb003d01965b4865113a22dcc032817d0216172a00fcf7b16ee13745b488470ca2222c4e880d713c63bac23781af1a060b54005848d013e0814423801f0e06283418c80d4840b3dac102867b127e16f429842059e023ca41234177843614c207fc37d0f1102f62c8858f02ed016e45f8b6906421d945bb837d16ee) (q (ReplayFast.packedGroup 6 0x3fa06ccf6b01b22dca079c8570021036606c8693089e032c079822c821719f407c4105819608b207bc0cf01ed040606a8f090b4a035c080407d8cfa01f2080c5ab056e25e207ec59d0c7e169407e40ff819e3e5407bc0f7050903d606782b701ea0a1207dcf95045a03de22780ca81eb18ec06540f386ba03c62d780db064e3dea076cf6f01b10396758846f0b31038e15485ac81bb0aa47c340db8ef616b206cc77b1f0d035e7878f2281ab3c342d040d39e1a3c8a005c00b0b09033e7e58462819b3f2c2b640cb9f9615aa063cafb055d030e3d48b76818307fc5b740ab835e03c2052c23516e5028e1378b6c81430df45bc409f846205a2046c08d0561026e0e68b72811b03ac17340878d921f9a03ec1b713a501961a6859e804b3a74012404f8ae20982025ca9f11cd010e34e84d2806b012c1b0401f8d3a007a00ace9d1d6211bc2ec40118eca00ac00840139296238a008cb6b00222ddc5bc88bf1396005400984230ae6211401a801516ee004c5bc801101ca05c42118164806b2dcc12b870b16221bac552889706b606442f9862104b6193c32a401f9396105a00ac04300222dcc552870b1ed2039406d8e1516ee005468d82bd1b3e369c0518301054a276c74e8329003e3ca44228fcb00e6095c4e58b11112e3ac47be8367064a22fc4588d050be6064439a83c104b61e243278ea50dda3e7c01a40438022013c3cf88450a0a1cec021404f9ed6004c5bc801101ca036c70a8b77002a346c15e8d9f1b4e028c18082a513b63a74194801f0f3e1d747948fcb1e0201cc75888bf08de22c40278a6f1a0a1cd41e087891d4a05441b985a503de0adc03e834b0a92021c5bc857304fe151c5b5823f011a0192043ceeb1dea3c2478e867b00c901f63bd8f6f1f3e1b92032c28b0e610186682873480b71cd404c401396ea004412b801300b62de42bb8b7708320bda02dc8bf152a2dd4008825700262ddc45f801f13962dac0548b7917e605941aa80c91356126200ac79f0029013e22e804f0955011e3a9843e804b3a941b940138f3e0044009801590be185a009c01101ca036c74e8e151a360af433e8d9f1b4e274c18082a513b60ca400f8b6b0d5e1e7c5bb875d16ea01cc12b80131a0a034c3c480151ed63e7c5bc8f29117e272c7bd8b751f96090415a828b02f2037c21e8929038100562ed8198802722fc22e8a37128a0e12008c01316ee2de40128423050e00444fb8b79004a2ddc0d780130222108c2b989cb072209e2008c01508de385474e8d8b0e4e002c6f5848d0b0e0c8c75885991a36074418082a513b622c45378f01008e2dcc0128b7916ee06bc009811107da2dac4e5862f003e225c473892b144a11cc2ce8f691f9607940088f7d1f3e016c1b58f291dd6169451d80cc80b72ddc009802516f2108c2b9827880232dcc44b879f002201941558a5314ae29ec13380fa808f00945bb81af002603c200acb77003e0094009801500b62dac42f8b79035e2dcc1f68423117e1e7c2b989cb05e62c4444b862f0c8e01845b5885f16ee2de418b857306d60dec1c486b50d6e131c2618687008d018603086cf033a063c3108101020a026c0c0826b09b605f408d87cf019e12da030cb7304560044032405b96f206bc1f683fb00ae2dcc18b84230ae613bc4e5889714820bd40c4839b0912004454082aa802b004c5bb8025035e03c2009c01316f22ddc2c78591004a00ac5b580a9117e272c0c6857316ee13bc0d787c704b2074c4a48945062a0edc23a810e802700947e5805b1dd601840158b6b1a3600545b9858b1e02385474e8d8b0e4e002c6f5848d0b0e0c8c758846f0b320d340e88301054a276c458899b1e1a16847948f690b4a2dcc44b8b11003e1abc4e5879f0cfa2ddc12c807d128a1e2423a8ea5003a0dcc75c81ef1dea0adc784877b1f3e065c3778013069603044f540159f3e2ddc5bc805b00c200ac68d8d8b139609644a4894508ea37ac33e801f16d61abc3cf807d1be622fc0e989e913ea2a143e3883f09ba3c047758e151d3a1c9c005848d0b0e0c8c758846f0b320d340e88301054a276c458899b1e1a1684794858f0b2200942b984ef035e03d404381e51622225c0098015061e11ec3a3810f110e16f200ac3370a6a21a41d88015015628543a3817b031e290c406874a810f3a7470a8d8b0cfa2de400f8b7700b601840158b6b0d5e1e7c68d807d0f123a94758872703a20c0415289db11620dcc0f78f011dd6002c6f5848d0b0e0c8c2378599069a266c78685a11e520adc15d8ef51396096445f8a850f8e137401284231f96098c36480a50bfa0a2c2a4873080c32de4012805b00562dac0308b730b161f1c1fd8057062e2ddc4e5858f0b22108c2b984ef035e1de44348015117e09640e9894511ee11d41d4820103762162030cb6b16ee272c21184ef035e137419f83fb00ae0c5c5bb858f0b22108c2b984ef035e26ec4a58949128a1de44348475002a08040c482f5053d016e6c5879f004a19f47e5801f1396016c0158b6b1a361abc7cf808716ee2de4015801f16d622fc01281af09ba05d4030408796e63da414e809f16e6225c58880130886021a04fcf7d1c2a1c9c0e88301054a276c74e800b1bd612342c383231d6211bc2cc88bf1e5220fc0e9807d0f1209043ea81df073d021e4e5829d117e1e7c41f825903a6) (ReplayFast.packedGroup 6 0x3dec7948ea5065a065407e814b015a00940398d8b00d2267c2ad8035028622fc093802e824b3bac44b8115069a3c040748f69024a19ec0bb893f110616f407a8073117e008c47384790f7502f642680bc805f2a7c01741259a060b546eb81911d3a0c8c194804716ea0f647bd8f2916d20d3407e8155014e220c0348d8b154a00a208ac9d10486131422483950d79039e5b7808110be37ac68182d51bae064474e8e150646021c7cf8b7716ea2da44e88047042a1c7406c811d1b16039c0758ddf121a03a46f989db1ed20ca40928047010e02042a6832b0a5e15fc20f8114824b3bac1a6812502aa220c55c88bf0c1e008c4598107114104960a38f0116ea0f647bd89d11e5203f40a181c31572183c2e38125129217ec3bf411596ea1c745b48ab9117e049c08a8222825337ac68182d51bae064474e8e150646011c5ba83d91ef63ca410a8b6916da3674086871d01b204744868d8b025a276c0348ea506520cb40ca80e71e0205440748f690b4a03fc15b813d16ea2db438e832b0afe07541478128827b07bc775897302aa034407e41298b8e092a073c21d059902066f58e15010e3e7c5bb8b7516d227445b7804710ae03a47b4808116ee021c42b80e91ed23c0468d8b6b1bd6340c16a8dd703223a7470a83231f3e011c5ba83d91ef63ca45b7854d06560d5c297857f083e039c33e813d13b60ca4094804716ea2da44e8885d0e3a2ae445f82990b8e041c0a941299b3e042c6ef8df302523a94196819501fa052c0568025028204e2073cd1b16d637ac68182d51bae064474e8323008e2dd41ec8f7b16d227447948b6d01ce059c1948ea5065a065407e80ad0cb222fc0b040819dd6225c040815902ad020668d8b6b1bd6340c16a8dd703223a7470a83231e52011c5b680e702ce03641948ea502aa19641a68a390101056642685db02fa28a20abcd0305aa375c0c88e9d064604f44ed8329069a06bc02388971e022dd41ec8f7b16d227447948d8b000a055407e88bf004619ec49f88e708f216f43dd414180e6362a094cd1b16d6375c6818b690282029c0c7888281b321745b489d104061cdc1ca881101b1020677a808081b321745b489d10bea2a94101884d047203641ca87cd02fe05640d240d98f020bea043c04716ea2dbc391403387ce00ca040cea5065a3e7c5bb8081090e05440f780e9056e021a05ecb69025223144e885f50d76225c55284a902fa172c51485d10e021052043c2bb1ed203fa040cf9f16ee167c4e482b7057603fc0748f68806b02b4014855a802f005c01a404796d2011c45f89d10625011e5bb8d1b16d6020474e81691ed62dcc68182d51bae06445b48411036a2de42a481790cfa06bc26e88b901be122c42b8f0102de15cc7948e151bd622fc191813d09561174023815713b616dc4a28d8b04161ed400183290b22163c05e83cd10263a941768d9f065a06540f3815112e616940f782b716e606c404380d8836f25140e541b593e22da2093cb6913be07644bb862c805f38042408795005e049a0c7c1b70e4902065b489d1117e0c4c5bb81690cfa2dcc0bc8b69117e2dbc13e8f011a060b546eb81911d3a385419181bb16f2346c5b589d11e523dec5ba8f6b083205bc0d784dd117202946f58899011e04f43b989db0652011c6c580051d4a0cb40ca80230d3e02040c781dd1f3e367c10685bd027210f44c987cb12e602b4080824d1ded011e02381b483772da44f8413d9a362dac68182d51bae08545b4890d071a04f403e81b78112262a0d8cb790a922ddc384887702ad067601b8219033d065e784846f132904f616a8dd7042a24341c6813d00f9055e51b894b00a900166eb8d1b03a2377c6f98b6b1a06055c4418303000a0a8425782ec82af07446ef8d0316d237cc44183030112055a06ccf6b1f3e0364794887e83230854005418f96de21743e286010e861d041ca82f883033a74752814b1d3a3a9475c846f138d05f62a18b6881a3375c33d893f02ee0342096cdd7021a377c6ce8b6d1b1601a409641399bae340c034899f02722da20bbc089100e1d320b4c17716dd03fe5ba8f7b01fd03de7be8f6901eb005474e8eb111623c0423780251d4a03d40f78ef51f1a3e3c34082b71e1216043a680f682cf375c681810d1bbe37ac6f98d9d16da05a45b440e79bae340c0868ddf1be60b5410a890d16d2039c18381670105046e78081ef1dea0adc784810111ae1a040ae83c7019e1c7c1168f6f023505de5b68b6902ee1d043a181ce82ef2db45b48299095625144ea416f96f215dc11785490f3a015209bcd1b16d6029c0a48d2f1a5a1f2c09b86d882db009477a4169825a1c944418167838a0de209cca49017e04e20b1c897154a0d9a0a9c7cd02a505865b4884d0e6e17d4552823904aa05fc34b82fa82bf3dc406e4149825a05241e786d10119057606d85af07b23df20abc44105d9053e51187a0829b0c9c3f14149866204b20a0c0a711061c9409ec4af054104e66eb855b06f20a0a096cdeb1be6220c20780a6821b0b54086412b9dd60052093c9ed029903de46b859f0e3e16947b785af1f023e5c07b40fb81b63dbc06780dd01f5047e436864a82373e040658f97089d044e7b4867681ff235c1ec80fe81eb291c75281511d7216944e385ab03de03d2088c46f14dd043e38f855b0b5e0e6419c40ff8b56)))) (q (q (ReplayFast.packedGroup 6 0x19da055c2d502160432053c18b057a0f2204dcf97149d02667ca80cc811b3e5452740819f3e033a03eca6f01a901e61a680d480d329bc2ce4063855a1672027c1fb0669011e4e38ef6805300a40a440458382001201ac029006900f608f8b6a806702640414029804a08a2013c10901c9006e00d81a0804b01f408640119d4a0f8a002c005060a2da2002c00516de00445b4804516d9008e33d871e80133c041ab863e800b2ddc5b48063117e011c002804f16f22dbc0148b7500460ea434e8b691f3e3dec79480271a060b546eb821502c6362c075890d077a000c74e81911c2a0c8c1948ea5065a04440a8867d035e00f401281ef056e0aec01982070d9200240408d9e80c702045b6403d90ee13dc267852109a100a65b48069009e2de4013857316d200145b781431e52340c16a8dd7042a011c0b18d8b01d624341de80031d3a064470a832306523a94196811102a222fc2378147112e08bc6f589d11e021ed433e81af00523ac401281ef056e0aec03c8525010200ac09a858f0b22367c5b58d1b0f4a27a409c81a90d92081c0718f9f006600f47be8f95004603741d484791ee21a7454f85310902018c3e581f480f32da40028047009e2de45b78029035e3ca468182d51bae064474e8e15064608540b18d8b01d624341de832900063a941968111117e2f3c013837b07da0dac1d48eeb00463e7c05580f680d302045b6402989de06bc21188bf10ee21641d488f703a500265b4804702c6362c45f89d1020e00140278b7916de051c70a822f1bd6375c68180690de2267c09c855b1a36002401440338a9616bc019803c809f251c2558b68807b033c2278104806b19f414a40339f2a3e5c0a68112804f009c5b4401b8e2e0d92002cb69000a2de44f840178036005a017c0a90afa283a002cb6916de009c002801116da2da45b7885d1239001674e8d0305aa2da46eb8047042a06440198b771f3e1d945f98f291c2a274419180791d6205a42378135004e22fc3e382650cfa16641ff8f01020e2dac44b81631b1603ac6ef890d13b622c4537800502de24ec11b85770ee23da41f98eeb062a1b0c00a86ed011a040477a8025079e01a40408d9e800b01e42378eb11a060b546eb81911d3a00cc5bb8e150646166410a8b69008e3e7c3b28bf31e522dbc4e88265004e3c040b18d8b01d624344ed88b114de346c5b58169035e19f43e385910b1e37ac04080051b3e3a940128151030201a409c81ef133e1b2415b8ef71e1200d45b48163112e22fc4e88f291ef63df40f083d900463da41d48479005e1a7410d8530806b013c01e8eeb07b200d2046c0a907620b247bd8185002e235203ccb6900f202045b6404f83de00f40278087829a3da2040cb6f09560a644a28943033501e60198b7716de13dc0d7802b16d62da40238147112e2fcc1fd8857026a22fc255814311ee243c4f48945075211f40cc87cd153e21640df87a514620cec19e8353094a06741af8376809f3c0477a8f0903de0adc06a85a50236040446b80bb00f21d8433d86f5021d012e05c89450f7100f615b82bb0b56033c11680cb089e3e542a5820708de158a01ac10316e900be2cf871f0b4a03ea014c02f005100ce5bb803316d227440998258806700cc01a8d0305aa375c0c88e9d1c2a0c8c0438f9f16ee2dd45b78047042a215c07480a11dd602b46c580eb1bbe24344ed8329069a00f433e804b052a01a46cf804f008e2dbc5ba8b77010e00d442b80a1015a362c6818dd701d6377c70a8f9f006603a4775803d0cfa0b5410a890d13b6064474e832306520d34025829500d2367c5b4865b002622fc011860f15721b7c18488b2809f22fc4fb802315721eb2025c8971ed23c045ba83d91ef62da44e88f291d3a055407e8f17038622fc01185c71292258c08388a30342026c1e3403d96ea2da45b6811d051e27dc1ed4033808e020444b8eeb1a362dac01a82911a060b546eb81911d3a385419180871f3e2ddc5ba83d91ef62da44e88f2916de085442b8f0101d215dc0548f69015a362c075890d13b60ca41a680331106029c04682c9030634bc3e584af129a068c07e801507f6015c185803d0766252c1e888bf00460c744724033808e2dbc5ba8081015a2ddc043885701d23da401a8b6b015215dc7758d1b1c2a3e7c7948dd71a06012c164818316d60b240d780a91e020b540c88e9d06462dd41ec8f7b042a362c075890d13b60ca40aa834d01ea03f41fd804f00ae3c5478b867b127e236c4a6812307aa04fc019404b9d3a3a947808b69008e051c44b8d0305aa375c0c88e1506462dd41ec8f7b13a23ca410a8b6d1b3a043406c890d1b16276c1948155065a0d3406a80fd0b4a3c5478b867b081a03fc4db86d9056e07bc4b98143117e008c141804b073902b644b8b6913a20562053ce15008e375c6818b6d1b3a043406c8ddf1b1601a409b4081806a021c11b8b76806b340c16a8dd703223a7470a8323010e3e7c5bb804716ea3dec5b489d11e522dbc10a8deb010204a433e81af01ce367c0858ddf121a37cc4ed8329024a385468182d51bae2dbc5bb8f9f010e020409480e71b3e042c6f58ddf0cfa2dd45b48047006a2da45b78b750102045201acf0101d20d5c7b48035014e01a405e8d8a806b2da40238dd71a060b540858215121a276c0a381911d3a0c8c1948b7507b2) (q (ReplayFast.packedGroup 6 0x224336823b003e0b6c029409382362ddc0028091028e04fc0508deb08de3ac474e8e1516e610642a48f6b1b3e03cc19185990222276c0a58d9f027a346c04980a701fd024e0028091028e04fc7588e9d08de2dbc42b8f291ed6385407983230b322dcc2a48b77083202846f5811113b622c45b680e1029208cc09c8b6b012602ac6cf8b6d16ee041400280a11bd622fc4e58e1502722dcc6eb8f8d1f1e12b4546863d0ab6016c68280df09ba05e40f18773087902ae0028091028e04fc7b58f291d6211bc70a8e9d01e60c8c2cc885716e615245bb8419014237ac08889db00fa16944588d9f015603fc05c409382623dec2b98121014a13742b78093007208920a5cb751efa0c9c0158d1b014e03fc008413d917e2a5207fcb77020a02846f58dd70c6622fc4e58e1516e61064441810b017e023c31e40b99e023ac474e8689017203fa055c0ab014e34141a18d1a822304b45b68111027903fe02380fe82930414002855d16e5051e09c8b73020a08c412f413f96de2ddc0398b6d10ba04fc0d381438692185a09fcb6f16ee01cc5b6813f10c61b541a48616827f2ddc5b9841b16d601fc002413d871a025c1504139856a001209bcb7700e6215c03e412180a206dc25540ff856e026a07bcd9f014e362c5b68d9f0cfa03da078cd9f01fd0216042849e81373dac5b980ed01e2026c040401b8b8e174400d411b8f1e272c5b78737017b09644a2819a81472dbc5bb80731e0238544e58e9d1e5222fc051827b02160f1c05e4115811619c207ecf01129a18fa033c06705bd03a62a6881480cb01e442d8064817703ac1a18d04815306bc0354097800a0a2c5b940479e021b240238f0901d1014605780b5033100467588a471e523a7423780f5002101362d2863f056e021a017c22f13ee2dac164811b00a201fc05483e90229008e75886890242008a00ccf291dd6016475880d3056e3da478080790b4a2dcc0b680231efa0f6406d80190d922072011c0591d62034c15b8f691e0201e42d28b7301fa008c05d83c708de033200ccf6901da023404c4017815215d4117818d005e00641648017009a0a240d1830f041e09cc04b83f705ad027607a809d095638545f9802b020a375c68282d5042a362c075802701423bac48689db000a2dac3578f29026e04f204ec143005603d400286af16ea04140508bf306aa2dcc1ec8f69129225147758f7b1c2a3ca46eb8d1b057a085409c8b7517e60d5426583f3013a2dba09ccd8b0272009c48689db027a072433e813f1b3e26a406e80590261050e0158b6a827f2dbc2fd8607033504f66c58d1b020a341453980351ed201645ba8b7307b23dec09840879ef62dd45b98f6907b2021a09ccd8b16de085c0e880eb1a36341425589cd0842250c4eb413786aa271204ecb73187a22fc44b8aa50a9e07dc2f6809d06fe23a2065cf011d6201640698079019500261d68008817302e400441359ed62dcc5ba8f7d064e021a008c01102610486237899482370ffc4fb8120822b15dc08d8115058206e40c3824f0a0504ce15a820d13b904c67588e9d00fa034c065c5a50195021e2d58086819716ac0654087810e0202070c3ad0d1201cc75840cb81c2020204cc0cb013102060658080807300e400240938126001200dc7370035036620c876502c900d601a80ac809702dc025400981b20022018c90d021200c2097c707153a089a056cd9d16da1c9405640cb819608b2079cd9f16da03cc110412d9b3e2db40798dd704d9032e3b280ca82571d945bc40fd8eca03f2011c765004503363b280cc81031d9404040998eca0262050c765014104a63b281e080ab1d9402a41278eca29b2092c76506a1048e3b28906823f1d943f7411b8eca14ba08ac7650c31044e3b28278801f2dcc2a48419001e06cc035406d8e3e121c036406b800a0ad403540c39196030a088cb7309ba05e4124866a804b2dac68d86af004903fe05580ff042d01f62378eb11d3a3c04458806900fa0d5c095410f8a060a0424140e793261fca01cc03b00720b8c073410b811219b432a40fb954a24a407d40e994a203a44be403d96d600f432f82ea820f2254329404180822892081c03f056a040c41b410189ba1b6a068ce9d02a900362a4800c80db3c0438f8a5101a20842033c06700d9023e45c808f014903ce0798b6e81fb2dcc7b48681020103367b48b731d62016431f82b70d122654784871f01da057404080fd0459026e04680cd013504165b780f316da04143a0874303ee272c45f89ba820b04141e2402381ae3c2415b88d70b5e020411680cb011a008c04d40638dce018a082cb6f01e621745b64103978a075a069c00901a504062d588d701020234065822c81a71a2406940ff82c63412069cf011dd6065c06940fd8196023404d83d91efa19da07dc5f311d103de4d480dc80d72dcc26e817900d619aa049c131025e024a07ac9ef117e272c4a089c281d33c041ab898481af272418d80d681cf0da40cf4021811a026c010867681cb220c0f880dc81c30adc043c8d7011900860438f6a8033008400c822f059215dc054828c81bb0e8c19883810605036631f8486817b156c05e40b99d62266405c40d584a60f2a067c0e1075503361938f7b0ced02f638f825307963c2205cc46f0759011e237804680371f3400d40ad9bae00a2011c7610046) (ReplayFast.packedGroup 6 0x2dbc00389cb0f5e0e544dd81f70e86000a003c9cb10ba1cb424a874103ee0962001c00316ee003c0038193035a21740268049002a00f403d8052800f001c3a087430331001e003800f00062dac55c885d16ee272c0058495072a26ec4a282ce801700dc029400780022ae40018007000a004415a8b77001e06b42b9885d001619743da87af072a225c1b188b5129618241978055019e00fc1f9810311360eac06781af03b50056024804d075500460008aa50e6e225c4e582f1002225140cd401193960962007c00f0e6e1e3c4e580bc801f003c3a187410331003e00780b3139602f2007c19b1c2a04146eb800b10ba12543d782eb1b1600143e187db03f21a3c5398d1b16d61abc682802916ee000c21185730f6a04947758727042a00ec48689db004e00447be800f1e523a740114011800615cc5bb885d000a000438e80071572004415a80150e861d040cc4015801612543da87af0fb6171c0cd824b034e18340fc8037035e0b04067803f00aa076c1f9869d112e1872001cb750006004639b800b00021f0c008860d0035004600085db118e2ae439b871d10ba1dfc3aa81f90035002e05780b70335000e5ba800f1ed22ddc79480110b4a000c4e58057035e00540828dd71b161c9c10a800b1d3a007c70a8322803f0ca400f804b1c2a34140758030802b005402e826516d5005678086cd00ca3baa001c00f1ed23ca400885a5020a375c6c58727042a3c040018e1500b23bac0e8890d004e276c00a807880bb001403f883300a60fa4118809f0bc2017c099894c80af3a746c58727020a375c10a800b1e02017470a8323065201ac74e805d1b161c9c0828dd7042a002c70a83230652367433d893f00ce087c15c80f900ae0372035c6cd00ca3baa033cf011e2a3c5c33d8357136e3bac0f6899b00f1015e02c89a880233ca400882b7001e021a008c01100ba3a7402b405d803e04146eb8d8b0e4e085470a89db121a03ac0258d04803f04146eb8d8b0e4e08545bb8d1b003e243470a89da80af01745ba801100ae22fc54a405780ca3bac00085c710ba2dac02b80671a0a12ac02489490bf6184a033c00516d61abc68d810500ce268c4b080fd1c2a02b40aa4067800a2dac3578d1b1b163c040828dd704e20afc0aa863f01ae05dc06a8e150ab5019600085c715721c7442e8b77000a04141b5827700ca22fc54a406596d601fc1fd883300ca10dc1888387022e272c02982ce80cb001408280910a9a01fc04240099bae0374344846f0011012e1a3804b023a17ec4eb405d8022367402b8b6b1396099202bcb77035e272c002883300fe0fa402982310bc2017c0f481aa80a706bc27b800500fe015c1fd8833094a127c21b83e906222264037401196ea00140008b770b8e01640018eeb002237ac04e80530002171c5bb80b1015e2324125802f03a5014e3e68199016a204a008ce15020a375c6c58727042a3c040e88633121a276c029888302ee005431f400396ea00042e38b771572001408282b50e3a21740078f690a9a02441b58277000602c405781a70e86232439681f90c1a092c01e87c30f6a00fc06781af00fe1a3c02a80ef03b60fa40cf811f02320e2c25d87e480072dd40008e15020a375c6c58727042a171c02c81d1121a276c013871d07b23dec3e681990e822834172817b01d2000c00840599a362a5446487db10ea0662029c05902da035a026c903121e074a024c9051222074a01dc1d10176346a012c6cd0099007e0c5814103a1003e007878f0e6e272c05e400f801e2ddc26e885d000a1d0c249860d0b6a1f1c01f87b5152204a43df400f939606643a080bc800300ec07a80490a2e2ddc00f8b73000a04140068139001e0dc420c80a5004a2db43da872d00e2000403b8b6f0a92066c41a805280772ddc0828b73000a007c006841916de00945b6885d0272003c1b880a500ee22e404781790a92049c08a806716ea01ac01d871d037a05141284053928601ac1b68868809304145b98005003e003409c8b77001e10641b880a500ea00945b687b516de217426e85f7092900965bb810516e6001400f800d083204e400789cb014a0dc4038807500ee226426e88b9011e05e42a48097035e02a42e08067011600fc12e805d0092215c19283b50a2e2a1a00fcb6f16e6007c5bb85490832132c4e58258803f272c13288571e02024c775805308de007c74e8eb10d12265478481211a0a0b540828dd7042a002c5bb8e15064616646f580051ed63ca4012890d13b6005403e80d30b4a0adc04d88bf16e6385468289cb1dd604e400281051e521c7c03687351b3a05e404b80df008a24a4239405380a62dcc5bb8419020a023c0498073024234146f58e15003e272c74e8eeb000a375c5b58d1b0d5e020c03280d50ab60224336863d117e02fc32a406581262ddc039800516d61abc0828dd7024234146f58d1b01063dac79482d5042a002c74e8e150646043448689db06523bac00f815500ca16945b681ad0e6e215c06b82b70136028c09a401f803e014e5b789cb16e62ddc42f80df02860bc439e87590f85007e5bb8b6f16e610640028b6b0d5e346c09c81050a92385400f81211a0a02b404788b909ba05e40f18066803f385468d8005020a375c3da822f1bd6007c4418633004a029c6828d9f109a030200fcb73083222fc4e585491bfe))) (q (ReplayFast.packedGroup 5 0x11c06d80ed011a0262009c3a908f21a742988041043603347758095137900460008897139622fc54a8b6b000a0ad45bb800316da014c0b581d311ee0112007c8bf0002003c3a987510189003e00087c30eae1d64062400d80062db433e8e151b3e00040828dd7112e003c552836701e200ac006400f800638540828dd701ee00ac68d400d801e0372005c00516de2ddc0018b6d000204146eb8e15001a01cc0d782171396002c07b8d19106601fc02983e9087605ac09d88bf1bd604cc31780e68017000c5b78b6d16ee003403981af1c2a04146eb812d042e24344ed89cb02123a74194800b04ca2daa005c0051e022ddc0038f6900062db40828f2900a6002c02e82771dd60344012400d80022dbc008800d16ea0f647bd8e15000a2ddc001812d16da04146eb80f1139622fc01880fb121a042c0b989db0026220c2ed863307b600bc6f540139d623a74458846f16de2ddc0038f6900062db479480e1026100365bb84230ae6044c4a588e3001a000c5b68b77084615cc0898375018612cc1b5894b002238540008013020a375c001812d1b3e346c053890d13b6009c5b580050d5e2ddc003800102e23a740b18deb139603ec682800f0c6600cc08580e50ab60062009c2c10246031c0c48b77000e000c5b680011396225c5528107025e043a008ce15000a3c045bb80071ed2000c0968b6d000204146eb8f29042e06bc486802713b60044211857309de22fc74e807d0226010c4e5889708de16941b5801311ce3bac5b58d1b1256007407b8a25129a0332008ce150022272c13240119a36002674e81051bae000c0968217121a276c75880f7148e367c6c589a900022dd41ec8f7b004e2db433e8f01000e3da479480cb1dd60d5c03185a5010e002415b400d800a01fc5b589cb04c9001e00280031b3e00ac68d80111b1626a40828dd716da19f45bb81af081203646f5899f02ea0ad4538894d0002272c080803f112e04b4053890d1c2a276c08480f7005a3a7415c800d16d63ca423788bf10ae0c94447814f11223c0451389290f2a01a42ad8253009e18fc15b82bb000e002c47888fb02b5001e7808001029a000c5b68f290d92011c071800701023dec04685a70ae6057c01c88cc80232ddc20c802b16d6000c5b688bf139600441aa80d9135603244ae401196de2ddc0018b6d00e63ca470a8d9f005600040b1800f16d61abc68d81051a0a00d46eb812d014e24344ed8eb11d3a215c23788b101c2034c15b8027026e0aec34488bf139603ec0858deb00b6156c023817300223df400340118002171c00080511495003e0308b688007215c00140078a9616bc01080808007) (q (ReplayFast.packedGroup 2 0x346c74e89cb112e11bc008807d0012169400e80131e5200340088eb11d3a2ddc0058e15020a375c001812d001e085c48689db057211bc34483ad01a60adc5b6867d1b3e362c45f8a951a3626a42c88bf316d600142c78009002e37ac4cf80071ed20424016807d0b4a0004494892312561e54512855b0942) (ReplayFast.packedGroup 1 0x256215c45f800d020a375c001812d16ee002c70a800f042e042448689db005a2db40d780050b22163c78080071ed200047948a9516d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000820a000008000000400000000000000048010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000820a000008000000400000000000000048010000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000820a000008000000400000000000000048010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 87, 90, 154, 183, 205, 207, 213, 219, 234, 250] 0x40004000820a000008000000400000000000000048010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
