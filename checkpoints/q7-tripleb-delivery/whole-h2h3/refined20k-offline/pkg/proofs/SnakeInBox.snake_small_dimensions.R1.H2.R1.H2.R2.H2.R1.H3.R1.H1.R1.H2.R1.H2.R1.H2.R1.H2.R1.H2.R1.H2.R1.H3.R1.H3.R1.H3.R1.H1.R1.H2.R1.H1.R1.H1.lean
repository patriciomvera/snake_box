import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1025fd3f8)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe6dc638a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdcdb224a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf55e3258)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbfd782ee)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x128649276)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd5da4346)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x108e0a264)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xeddd4254)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb6d66234)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1398c2)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x11018f) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x12789e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x79072)) (.fork (leaf 0x1ba2744d895) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfcdf225c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0xc758723e)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13065927a)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239464869)) (.fork (leaf 0x12622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd259d338)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x105603262)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe9dcc252)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb2d5e2ba)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x138840)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10e18d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x110619430)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12e82c)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12c651278)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x10ea1b)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbbd702de)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x124e42274)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224446889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba354668c5)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x115623444)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xcad8e240)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x133e6027c)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c54869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x101147) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xe7dc838e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2b44680d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12681c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x7)) (.fork (leaf 0x1762744d81b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf7de825a)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x11e80c)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x12a64d276)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11e23445883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd7da8248)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x109e0c416)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x111197) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12b826)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x122e3e272)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf24e)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x17e2ec4f89b)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x114621440)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfe5f525e)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x120810)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd45a1246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x106e06262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12a824)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb4d62234)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11ee36270)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe05b9370)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1111a7) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5d03a)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfb5ef3dc)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11f80e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d84a)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2744688b) (leaf 0x142854))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdbdb024a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xde19c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10ce12266)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x126645274)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe5dc4250)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c668cb)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130830)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x134e6227c)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 12 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x102dfe3fa)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe75c738c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x5)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12d8aa)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x12964b276)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124818)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f821) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10960b414)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xee5d53a8)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb7d68236)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x121e3c272)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x11518f) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe2dbe24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722a452889) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x113e2043e)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc7d8830e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13165b27a)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd212422809) (leaf 0x123816)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea19422825) (leaf 0x105e04406)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xeadce252)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11a804)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x11de34270)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xdfdb836e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x110e1a432)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x5a034)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xfadee25c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d653278)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2444688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12589a)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x20230440841)) (.fork (leaf 0x1c629451883) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1338b6)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x125643484)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16228448889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc214427811) (leaf 0x128820)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de39c678c7)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1368bc)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4d88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xcbd9031e)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13466127c)) (leaf 0x1d239c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c244)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd219422825) (leaf 0x103e003fe)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14685c))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1298a2)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11be3026e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x2023e440879)) (.fork (leaf 0x16e2a4538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13c8c8)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13623c45883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd8daa248)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844e891) (leaf 0x153876))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10a60d418)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x112a23)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf05d9256)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb9d6c236)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13a844)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x148689510))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc024e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3945a8a5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x114e22442)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfedf63ea)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xc9d8c240)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd55a3246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x132834)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xecdd2254)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb5d64234)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11fe38270)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e27c4780f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe0dba372)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a453889) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x6a054)) (.fork (leaf 0x1422744d895) (leaf 0x14c868))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc658523e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12f65727a)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x10d613266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc70881)) (.fork (leaf 0x13e2744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11d88a)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x13b846)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13625449883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe65c5388)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x117e2826c)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x13f84e)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcf597242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x102dfe260)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe75c7250)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac728e3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13783e)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdcdb2362)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x20238460881)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc05792f0)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15a29416825)) (.fork (leaf 0x14227c48821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10960b264)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xee5d5254)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11b806)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12163b272)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218f) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe25bd24e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622a452889) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x13a26c4681d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfcdf23e2)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xc758730c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x130e5a27a)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239454869)) (.fork (leaf 0x14622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e33a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda19422825) (leaf 0x105e04262)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xea5cd252)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb355f2bc)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1388c0)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x110e1a268)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12e8ac)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12ce52278)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15a2444688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12581a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x133836)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x110a1f)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf1ddc256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x125643274)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe45c1380)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1be35c678c7)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xffdf825e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xcb58f240)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x133e604be)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 7 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x107147) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x420740c815)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x103e00260)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x101153) (leaf 0x129822)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb155b2b4)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12689c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b452825) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x87)) (.fork (leaf 0x17627c4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf85e925a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11e88c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13c848)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13623445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd85a9248)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x1822844e891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10a60d264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12b8a6)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12363f272)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe35bf37c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2d4568a5)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x114e2226a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfedf625e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x120890)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x132e5e27c)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd4da2246)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x107607262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12a8a4)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb5563234)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e27c4788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe0dba24c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x17a2d44e895)) (.fork (leaf 0x15229c52889) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x111e1c268)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6604c)) (.fork (leaf 0x10f19b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfbdf025c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11f88e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d8ca)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdbdb035e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10ce12422)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023fc7c881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11d80a)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x126e46274)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe65c5250)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac668cb)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11762744c)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f88f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1308b0)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c64869)) (.fork (leaf 0x102a03) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x122894)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1035ff260)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe7dc8250)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc738e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b3364)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x85)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf75e725a)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc157b2f4)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x129e4c276)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1922a444809) (leaf 0x141852))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x124898)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844e899) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x109e0c264)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xeedd63aa)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb8569236)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d22a452889) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11462126a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc8589310)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13e84c)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x106605262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xeb5cf252)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb4561234)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x11e635270)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e2444788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe05b924c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3345688d)) (.fork (leaf 0x1101a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11161b268)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10815f) (leaf 0xfb5ef25c)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc4d82302)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12de54278)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdb5af24a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19426845)) (.fork (leaf 0x1c629c51883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10c611266)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12c828)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbd5732e4)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1288a0)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x116e2626c)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12222408809)) (.fork (leaf 0x14227c4d81f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x121812)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1346614c0)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1318b2)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe95cb252)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb255d2b8)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11c63126e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x143856))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110619268)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf95eb25a)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x12be50278)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf0dda256)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x13a8c4)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe3dc037e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c5b8a7)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11562326a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x11620c05803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xca58d240)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13365f4bc)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f891) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1328b4)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xed5d3254)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb6565234)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x139842)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3d479873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12781e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a453889) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13583a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6b056)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfc5f13e0)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12fe5827a)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2744888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdc5b1360)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10d613424)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023e470881)) (.fork (leaf 0x17627c4e89b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf4de2258)) (leaf 0x1be344678cb))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xbf57723a)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe6dc6250)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11862926c)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4781f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1025fd260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2372041c08311ae129446f44db87ae238210fc21f04320ae2248c49111b9136618f8327010a0d4416242238456088a26bc12b067d132647084b990fa21a20dcc8d7023e06e225bc2dd0a7e14e225ac8df0cca1d5a259c75f12ee1d72258c8df0ed2224c3ac417d82fa234a257c69110a21b8a256c2f109570fc41e943f587ea22ac46b44838ece120a253c7870f0623b2251c2bd0556124e141828505711226132874709071dac164448189de2332111c223057111f646b83f108f302040d743f387e20fcc2e7447781ca11d607382c488e7223c43e83da88e31c5c38d82c288df235c0dc8929036910462478411057a2332132c8dd0e8609943a3446d84d209bc162446b9aae359a203c407175511a62038ba888cf101c5d3445f880e2e92227c40717450dd61ba8ac2889b0dd4560444b86ea2afa224c3751579111e1ba8aba87070e0c55a444387062aca220c383156110fe1c18aae88770e0c556438b87162a5a21cc38b152910d61c58a92885b0e2c548442b87162a3a214c00b150d109e1e18a2e884b0f0c5164423878628aa210c3c31451107e1c28a0c872f0e5c4fe441d872e27ea1d5c3ab13dd0f2e1d589ec8703277c1e5838113a1106e1e589cc8833232c25344179196117a20ac8c70899104e463844a840f232410344118922123c4668041016d103616d84870e4611fa205c0db119d101e5cf800117410fee54c854b153505e60bc88d287931f5c3ec82c2805b236c124802d04a10efe468858512a6160a1c7c4a311bd0e2e54582dd15190e0e5548aab025b04b4469437b9532248c54d4375956e0c1c55c436f89922362067ca7714ea292448e8a4a8187297c0618a608017002c5388a5f14c20d7c00583c1078629c40678a1f145e290400583c3070a29c40678a7314ae29645248a4b147a28b41fd8a1c86bf28cc48d8a34819f298452f8a151222285a005c407019e0f0c51883c114460efc509839714060dd41b7837b07060e2c1af800b1aca358c4c9400b801626821afc35f135d0e2e1c589b887070e0c4e3437b86f6275a1b7c36f13cd0dd61c789f4819f0f0c1e08385072e0eac5228a47146628d45178a1f1442285450b8a0f13fa27bc067838106ea273c4e889cb137e077c4de40cf93be27644ed80cf0791101e1e183c1070a296c52e8a4914960f3c5208a2f14420fee5068a05121a281a1e7ca4b149228cc48b8a3487970f2c4dd82d913790f2e1ba89be879313f446743c3944a0c1451343c1870a0efc508438587820f0c1c2838106ea27844f189db139e27444e589bf037e26f21e1c3ab13e10f061cb89fe877f0efc1d5838f13e50efe1cb8a00875727a400189ea872f27dc16d89f8871f0dbc1c289e486df0dec1b789d486f70e0c1bd89c487070e2c1c189b687170e2c1c78d631ac226421c7c00b133d0e2e1af89ac870b0dbc1c089d286df0dec1b789c286f70e0c1bd89b487070e0c1c28d611abe263a1c2c00b13390e0e1af89aa87030dbc1ba89c086df0dec1b789b286f70dec1c08d5f1aba26321c0c00b13350dee1af89a886eb0dbc4d8837506f6356c6ac898886f7002c4cb437586be26921b7c36f06ea35746ad898a86eb002c4cc436f934e0d7e46489a2801723144ca400980122544005432f8012253c00543198012253400543158012252c0054313801225140054007801224d40054005800a23f40034307800a23ec0034305800a23e40034003800a23dc0034001800223d400142dd800223cc00142db800223c400142d9800223bc00142c99196231c47442c59192231447342c3918e232c47242b9918a2324471429f801622ec0044295916e002a149c85b00150a4642c800a85171eec00542898f72002a139c671000d0996337800684c319b4003425f8c86000a12ac63d0005094e31b800a848b18d400542438c66002a120c569000d08fe2b28006847b1574003423b8a6a000a10bc4b9000d085625b8006842712cc0034211895e001a107c4ad000d083623e8002841311e400341fd88ee001a0fdc475000d07b6239800683d711c400341e988da001a0f3c46b000d0796234800683c7119c00341e1885a000a0efc42b000506fe2148002835b001c21380048357001c21280048353001c2118004834b001c21080048343001c20f80048337001c20e800482c7000c20d800082bf000c20c800082bb000c20b800082a7000c20a80008273000c2098000826f000c2088000826b1034004413388160022098c3fb001104be1d58008821b0b74004410b85b20022084c217000903be10a800481ab084c00240d384220012064c20f000902fe1068004816707b400040b183d60002049c1e7000102460f18008811f0784004408d83be0022045c1390009022609b8004810f04d400240858266001203bc131000901d6097800480e7024c002407181220012037c08f000901ae046800480d3022c002406781120012032c0870009018e042800480c301dc000405f80e6000202ec0710001016e037800080b301ac002403f80d20012017c067000900b603280048057018c002402780c20012012c05f0009008e02e80048043016c002401f80b2001200ec0270001006e002801d000d0066002801b000d005e0028019000d00560028017000d004e0028015000d00460028013000d003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17fe2ff88d88bf717ec46c44bb860a12ea355c74911b91aa63af88de8d4f1d6446f46a58ec2237a351c74511b9106604184188d4300040f7469f8e8e237223dc00308f50c4e18987bc8d3b0b74087469b85b601e234cc0b711991a5e05c88cc817b02f446642498492236a348c2d9005105fe0bf88d28d0b091c46d43ad862a0eb20bdc17b11a505be0b788d082d305a4468406d800601b20b2c16511a105ae0b588d082db05b44684555825a232c2aa453985ba14e20d9c1b311ad06d60da88d6836306c446b41b7836e235a128c25111b5093e12788da8497092c46d45858b0a23422bfc57f11a11a0e19788b48d031d7446f46738eae237a301c86b11c1180643788e08013002445c45fd8c0223622fcc5a511a9143e43688e08a1721a447040d981b2233a06bc0d7119d0f561ea88e0896712cc46f447f85b611fa284c509119d10d628788ce8847142c467440f8c0623621d5c5fd11b10d7e2fc88d886b70024207435786ae0d6c47540418082236a04ec435013a29fc5408a7714ea033c1af809d14fe033c53a8a77150214645308a65149e0eac519836f14690d7e46680ed14be299452783ab1466028c51a409d8ce6108c5308a5f06be108c52f86810ce602741d58a51146e108430c8635083a0f2c31f841b1392240c4e546818846297c33988cd1496293c04e83aa86bf2924527835f07550276519809d1469157e632855f18cd19fe2fd88d882cf059c468467d814e029415c44e18b2e120a175c2eb0571016602c802509c1037606e88ce8cf7233404d80eb017119e601f82c48c7f18fc4ee4423884629a21f2c3e51a5519de1f28d288ce7108c53546358c6a282230cc619143119c646a848d0cdf23542ed85a88cdb30441388c128cd72d242ef8b4a8cbb23542ec85450b59195e632876d18cd195646d824901aa092a328c0050589193e5c281dd1705192e5ab8b5916922d2c59e89331669172e2e588d68c930aa448a82b28c87238440d8868849b093446d40b5919a02dc48980b48c8313442fc46298c1217ea2e6c12b068d13ce46d825112020932255c49307bd117646b81b7035e0d1c03382fc80af015c22e88ce88a320dc2e941818302234a217c1dd0c42234c46783a300aa05e2214c12711a51096157893b0551107e3b4876511d90f3e38c871d078712ac47043c183ee0d44191438b873e05041bf4385916211420eec8d9070a077446943858c52233a166c2cb059a233c1c1c4a10a110dee1738387063d0dd616c842e818723542d6896d0b5103062a185a48153235c2a885d90b99002e1bd864106ea0e0c1cb8aa70716109420f800b070a0f041e18a8714ea2a2451983cf018228d45198a7714ea281450380a909ba2332060ca0d1442030c51a8a3314ee29d450a8a17018213cc46740c3945e28745168a4314ae030c536441f883e28f421480cf14a5109621480cf084a295c537800b151119065628ace86f72b8c570864115a20dec5694641872e2a8c221844d08732b145664397887219042118a6f072e109452c4641950a108c5348a5f14c22a0c53b891f14e9108e1cb8a5514a60f3c1d5c38114710e5e1c0841f147d0e0621186410c860e5c1d5863f0701190e31a8a0a8c83186450d463f8c7e233c4ec845d13b518fe4ec805713b518f65c88007172518ee5e5800517990b4646d8bd904522f6a12fc25f119e32641688c9a84bf326412f8c9a8ac733ec1ca8cfc87cb158c69383e51a49158e2b188e08c6f351c1978d48884f353c0048d50884b107c52184270c320f0450f441f884a18dc31a841e8c6f186450e4635940a23542488a068c67237c5de8669177d06be0d788d68c4b15242d24619942a020c50b461594ea29dc2978529059117de6058c1f184230446098c0512822ff22f7c43709d117ae1648305058917a621e85868bab000411085d48b731bec2dc45e7907620822f2c84d106220922eac1f503dd174e413897d104117062d588d486c333741b08cde8b731c0416445a3906e209225ec4bd086e10ba2d0c74111b9167e2d188d48b3b0a0413d82c487b30f64470459b91c2226c3e888668b331f243e582c28b0316044684595857a236a2c9c8db04a200b4193831f0212021416245918c16182430788cd11a200f405c458d807a23422c5c129035d160e344868f058515f604d88ce80af015c46942fd86a20d4c16242fb85fa0bec15c45718e862372280c8d90c0214042fd4395872a236a2b6c353022e0c8a2b5c353022e0c922b4c349124e0d0a2b3c8d70246070c0d845659692071c5a545318a6214cc47645639a4a349c43f88dc8ac318442fd455f8eea1dc4164455d924a05fa2adc75b11bd15663ea87d30585150657f8b128a6f1eac3c045358cca1d844b0875a81bf037c467452d8e962372293c76112c61d7a290c8d30306249c0be451f9a1e0c54688451b919e03860ea80e0871f038446740db919e243c06d408381060e3c4674515986a312a288cca50626329a286cd310a190ea62e988d684170ea410544f989f234ea286c4f91a71097e3da88de8477097c11d44fd8cb61d7a27dccdd06aa337a27ccd35063234da27bc943056113d646f87a50ebd060e0c188d2842b085411f82c8847708ec16144f19122226447644ef91be1d7c4c0875889db2d240e08b4a89c304ac1ce8184894b180446c44898912) (ReplayFast.packedGroup 6 0x15fc0f585848fb720c441d88ec8f9f33143e6ccd519c9192616586488f7b199c42886ec8f7734141d28d068f731bcc31a84f90dea10e4286844c869b0d3447547b78bb60b223dac2af127a0aaa3d8cb2716791e9e243847e8f4315142fc479f869a0e641a345cf8bb612642e7479991be120c164865b0d491e5e1c4838a892b223c46e42138bf2084c2e040a1892a235a04fc09f01420ae23cac07100de02f23c9c84d105a20a23c7c2ff062e0f720dac1b3124a06d23c6c09f01421d6a3c5c19f033a1d4a3c2c5510ba10b96429800885230a44149882282df23440b4892102dd050e0a182b885c70b9417182b885f31f6c17c88e08efb049c34e4779849624dc12747778a8e169a3bac6090c09085e46e848d0b52085c34f4495892a176c3b9c3a912de173a174c7c305d11dc63ff8801059119160a0856111a115760ee85fe82fb234c2ae817c85d70894050875685d3193432241d785d20baa0e7c1cf03ae23aa3b7c031014204fc348476d833e067415c476183ba0d7a3afc61f0c0e17fa3aec1cd0bfd0496092869c8eb70bdc17a82b882cf059449581668eb3061c0c582c48eaf00cc0a486908eab132c23f4753846608d415c47518f9a1f3c16146fb8cc219d20fcc1f911b5119e65a8c9108cd1bc66358c7c8883110462d46dd987e316a369cc3f18a91b2e60b8c2c8d932fb4600463d97da301a319c63d0c651af65a78b628d772d3c5b446b98c522ce235bcb2316711ad65918b3e8beb17d4589442b88562bc2359cad715e11ac62158aea8c9f2b5c575463b8c761bc463f463b889e1b74636444f88821b4c62b444188821b2c620444188421b24617442185a2193c60c42d185a218ec60142d185a21084220844f17690b461688bee88431ac421086bd16f51ac631b86bb16c918de31786b916a118be31486b7167518a631486b5164918a62fa86b3162917d622386b11601111e215844715d910ae21d842b15b100a646c81410c522342006c00f001a0b64028821f00510b5605c82d48bd70a0437f870904f617aa232c7b708c912a645684a88ac722cc3174557916617d228fc8b30aad1186459846087030e0437d441b8702299420d863714f910ee1c0843b0ac6299a1f2c51f07c91bde28f86f68de71bcc37b474f99b633aa3a6ccdb19d11d2e66c8ce88e9332ec6654747997633223a2cc890a211d0e6318c788e83318463c473798c631da39acc6118ed1cce61a8c4c8e633034611472f981e308a393cc0d18491c966078c248e27117c5fc440796de101a388cb71080d1c3e5a38b5a8e1b2d1c5ae470b96362cba005c00b16191c060058b0a8df7299421d43818df60e0451d46fb946e2942213cd3f084d113669e8426888734fc6a144399a7a350a04ec09d15e9107604e8af2801702740058af6872f107456d409d8df610e42268443013a0e5c55246fb883a2b7a37cc41d15b9109e6a0842689f334cc27c43e59a460f9237bcd2107c919de68f86768deb347433b451f99f2147a379ccf70a3d18fe67a863e8c6b33cc31f461999de18d2288cc970c3111a664a846884bf324c288825f193d14462888caa8de331a436ecc530da730f4365cc2b0d933054327cbff0c770b445f5445f9776117a225cbb9089511265db84488c672ecc22042d1889e0b4431d8bb10c662f0231dc63b179d0b461688bdc880f2e04203443f96fe10fa216cb7d085918f65bc8420889f1af4227863d16ee193c5c3463d8c7a2e5235ecb610d772d3435ccb370d6f2c8435acb110d672bf4358cae9088f10ac56a443b94f6106a215c6370d62111c21d8a9d14f210aa358cac5158d18de5318563946e29321e5c9cb079511ae4e483ca884f11ac21386371a99109e2138d5488d711ac2b186371a95158e2138d528a3f147c68685631a05147e28f8d168c7f18fc68585631a0118fe28f8d148c6b18d4684856319fd18d628f8d128c33186412f8ca28c331444657446988d2097c65044698a2232b2233c46704be3272233c5111951117e22f84670c662f22233c63b17ad117e1688be48897112c22f8633178d117e31d8bd488970b445f144498892112c3198bc4889718ec5e9444985a22f82220c441089218cc5e144498c762f42220c2d117bd101e20384410c9e2e3a220c63d173910fe234843f0c9e2e3221fc63d173510b6233842d0c9e2e2a216c63d1731108622f84210c9e2e22210c63d172d107620e844b013a2a84220441d958a2b2a20dc41b089210fc2168a9e88372b1456443cb8842186431a841d0796106c31f4445888a01044664247991e0afc64640b98f62237a05bc8db119a00f405c80b7048e242c2ce410f85ba051c092810e8c8b000434386630c891abe16e82e50226043a03cc2db012e020403c46ad8c82236225ec2d9097907be00081f505c607ba315c7a50f621ebc2be82b08b5b226c44f88a109ae235a2d5c405104513ae0ee862a895b12b4470440d89a61032240c8cd09d6257424043db91aa16b44af85aa82770c1c1a98121030e045c09d43d791c20f6c4a183d681b7036c06f4095860a02521e9c3d311c10f761ee88e08ba3174446b45a98b5223522d3c5a711a918e62d688d48b9f173c46b4007800e18e22c3c58711a119d60008644862b0c5442e4319863222ba204c0050ce90cbe1978408817702ec46644e989d22332273c4e71199))) (q (ReplayFast.packedGroup 6 0x256e467807f01b9255e34a86930585255643e850e92a70bcc15c49518a7e17e2293c52711bd246e48d8cc4929f321423444c991c21f64264485991c21c6443e8858929b237c38c889f0d01251638c89449297150c29c49458792232643e88c892830dbc161493d85da0bbc15c490788620dd247dc48711f5216e16582b486df057409c885a8147028c1b788cc81bf233c06e890701bd24ee12387468063026409f80309213233c06e8909071d24e66378935912a320412f49258c2217ea078c0f10a32233a0dac1b511ad248e310860489c32be457d858f09c1247e00c801714ee29d408080f1119a219c467491d8c42233a443c8870d05246e1fb87f398ba1fcc23449179826304413f88da922b30444a08c128de31bc4233491389aa134c2ac49118faa207a3d5c7ab0f121e02257c667095d243e46c835f12ce17f2294c0ed0a52233224ac49511a924361a98123068502ee05d88cc8f4f11c43d342298452236a07fc34d01fe041417e490b91ae2ccc3358903967a2d4a454c8cd149622a2480cc850dea11a43e7c63507ee1f3a276c56509da23aa04ac47701290cfe19f80d3068d23f646a86130cb91cb6394872d058523ee396849f08fd10be214842e86af03a4075835708ed192e5ac864b16662cf22f1c43706e917862f085e3059123e65a485ed1695152e1c388da823304642a588d091ef21f446e48f598e633946428cd508d223ce1fb8cc48917122c16448f1873a0cfa477c39d068d23a626a84d30585239e06b891301b1239604186728efb051c3be48e391b2135446148cb8906237a08ac8d50226045446886090bf1232644f8870918f158446c48c391862362025c04b01b52316305848f09d1230e30485fa918321f443848bd917a234a1bdc1f906f6236a45fc6650ce906ce46b81b7121e06ca0bfc8d302fe241c0c048bd809222ee0ea81788f831f0444d88708c1f2334304860f11a200dc34b48b991a204640b548b78c12183c0b448b58816019406b48b397fa30745f486c8916323841fc88df0e56143a035c69900d61a5a457c0e901d623aa456c8d10a9220dc2bf485f999a1d2c37984f919aa339431a86f50a1a217a454c0cf0876083452f4845860e0b22406c8dd10fa215a296c8dd0a5a1a8a3ddc8d9098e19fa235c46b10890e5e1fd8ae711a62344569818f072e2bbc58147b988d620323a2c46b0f71091e123874488cf1eec12384668c3311ac30c425f848e097a37cc3fb0df118ce40586328893202c224463787f60f2c31b8b688897202c225471390161c4a20ec3fb083922861fd839688570f2c1fd842a813b0fec04e42d187f6202c1e582d08d730fec1e586b88c5f0fec1e5862e889f0f2c40583fb089d10861e583fb1016108461646b187960fec358489d87960fec31b8b628beb0fec1e585f4888f0fec1e5844688770fec1e5843a819f0fec1e580ce8c530fec1e58629167d1c2e005870a88830fec40583cb08811bce23586f287cb11ac1f246f788d61bda31fc46b0c7d18d623586348e931eec3a447478f761d1a234c24708d114461238c8b0a2122563dd8cb687ef1eec65c439b8986131416141d987ee0e6c16781d908060d6a449c4c3098a0f22094c1290d39223e09581b69113192c58e8b26910320b441988ec8bdb17c42f682c890ff23542ed80c2817702f447f80ba90ef233c04d80dc90e705ec496818290df30442f58c1290db236c01987788923124446a486b8442089c15c48698932156a433ca770a3229d2432c8d1086e184c2bf486387960fec57385f490871e943c0470188d6335c421874f0dee18d4266c4f90dea143442f400b87f61c044318ae510c213340054863883a002a430c18f15a11eee65882f919650fee54c8a9b0f760fec46a47bb82322342235c7bb11a50f2e43083cb088a11aa430c8d111b611ac02183ca848f091c46d485f9a8a109a266c3970139126e266849b08fd0e961d2839d1045217644e87d110e1083653b80ed14e9077e10681df0585216e16185590aa612da2e7c5cf11ad00c6018869090b3238444f850e90af23740fc848f0ae114b64ae852c90ab151c4ad877690930e741bf477791aa17643bb454791aa17642a385c08ff7199c3fd423f8bf208fc2d447a191aa184c3d0479d8f3a23720fec1fd03da139a423c5df07011fd624385f884e70fc41ef407d80fa1fd2108c67304e61a9410882c8908b335c3a787b9108713ec67248418c8e19d241fccd119c520f657c819715f517865a485e11695106e573864e870323542d3896b0b51033e1c080cf08350c3e187834690732fc4602458f95f2163c57d418f95f2063c57d483591a20b143ac803702dd20be1fc83f10a1d0d0e1a18939068d20ae46885450b1e1612414c4390899205658f8b268bc72d242f18b4a90270e94469422d846208b415c409580fe0252373c6e712e61ba2408c53f0585203e024817a901b333427d874b19aa33943dc47e38fc6237a405cbad03f22eba1a6c34f0699202635282110ce5201e5a485ed16951ffe2eb87fe8f0b235c2ec8784820f12442478698820329dc53a8101020e0b12402c39911d5200e16484831003196c3b147ff8bba23b23fbcc5d18e51fd603d869a8fe731cc64247f18596233a3f7c0530edd09ce46f865b0d4a09cc37647e38fc6120c34047e391be258c24c87988fbf) (q (ReplayFast.packedGroup 6 0x2d244088b4a83f707ec273421791aa184c3d082170591120621e85170901196632c884093a70c9c191849513a521a646f876b10d1281e2a485f8940b1cd449d4a03858e0adc1564a01891e030644680c093ff1e743c482aa93fb1e2427449fb893e11fa4ebc4bf098e275a4fcc79d0f120ab237dc64d0df527de31f84cc93eb24ec3a547c190220b123d9c7190f8100263d9800888431c54210490788ae241c16149f3860a0b224f8c81d0a15130634584c093df079427349ed8dd2256437649c7938e237a4f5c97f0b4127a637f82c8938f199c4e343e791c20f841f383dc8dfb176c2ec87ff0dfa0b224e3c8df0f5e271625088a712e91bd637a850c93730f841f188ea8f73271c1fd87b8879727144dc8b0f0795101e4e289c7080d217e4e3885e88d7271c2354701938e1c02431cb0f1372218a4c4c9c70f711d164e387448d972714365463793722c3c31b4733938a1cca28ac9c50a2910ae4dc842a8d7326e458786b88c5f26e4587862e889f271458789b91312113a358c9b90d6122764dc8b0f113917d64dc8b0f0be9111e4dc8446819f26e40674541961e1502314cb0f137218a2385cb0f0e15002e587800b16362cc2220c9c5161e26e44c4844089f3271c27c450d938e14324f3c9c5186127965878b1893c72c3c58b49e1938a30ca4efc07f03611086345842093bb07f437249db8f5e116c371496f818625ba130c1fd09060b2413086aa93b323841ee893107a9275e46782cb0551246611f848885670aac48c82b293ab07040d847b78bb21eda06cc07f01b12666089869c92df16a41ed84951331029e0f1896e806b00d405349d3823217e2421c67d055110863c484c710850b4658789c513720b4436589c9084113364e386f70999274641b8820939f204c1ce881e939b2c3c4dc86b10a8221842fa46bb8d7610b208ec08b0589044608e81110d39272e46d83930d09272648a8bfc938f34b430b8d2e938b237461388df0e3a30a24e1cb430c9520462ef81c511ad10de21b8810842b17e410a85a8824b044c092488991ae2cd45a0888890cf238443383d2937b00bc162488398de220a346c2bd13791a1e4798cd4828b1a1c34682c2828705140a144458d7a18ca021c445008623424e0cb4903862d2a49fc2b1127e0aba4dfc2cb01360ab24dec2cb01360ac2396c9b9119e298410684468ceb0b0c39686749377160c37348a9850e0aa221dc9b9087622a24dcca33014628d24cecb29167a26724dbc61b18112406639890090cf251c1ec443b8876033c4338a60936b051c0a48492804f009c01f824c8e1f0adc38749b391b2182c33f49b19822167460945f7983e17dc6088c130e122fc437f88f9135f10b45a98b6692db30443be8c12910724d4660466f8cde220a21fc113063d10b64c4842c879726241e54407931218ec5a1840716ae1c4c5b58731087e145430d8735181224ec60f874b186625b43a24633931218ca4d6c989087d1c464c487108f57262420342d193120b42210c9890841130626087aa935709c412549a983ae0e1c1bf496f8b5217e427381e504291c8646a848f12dd029e053804f0d21017e02f8061035d180e470887d0e32180a25cc8e10e4212e24d3c4bf0c1618124d2c7cb129520565ab864b0cd620524d1c7cb08a117b62f688d49343237c453849f12e9165e57c859715f5267e46f865b0ece149a403c80711a91c266088709182526765aa8b1d0d6d266e1968ccc8f8321e43e04999863e046608c88d4838f071c0db448b891623724cbc00505911d1e46f84830e8e12642594995810a0c9a245c48b0911264e0e685f88e9323743b3874891e304ac478499190262144265490980fe24224c7c5530a7126362b488d293170e8c265498996ea07345b9409d813a2b9c577497b99ba0d5466f452391aa21f424781190c1617e228ec51d0a460b224bcc4bf119d080610086a092ef234430488ac89af236c1c381f50491132e1f884d6890b132c26782c2831b06340c488ea88ff121423f45dd91da177444285a892eb237c339897f0d4d25c646a887d070125be46a887d0c262542010c021005e05ea2bcc5770af217e24b6cc4719ca25ae62e8cd518e6253c479496795a61acc4688b03160a063c572864e92cb1fe466649338d3e22ae15f88da910708fc164480b98de31c432b8c510da519a633488de8e93194c296474791be120c164865f0d491c3e15d88ea8e1b18841af431991060c6231dc70f0e1a2d245a58b41166a24cc599451191aa21ec10944678996133c1e443f7814617ea123c24707ed117e28883f6889314443a3442d885a112220ec41d160d027604e8b0887ef0fdc3a443fb87ee331a12fc25f18d6320a1e5c46710160f2c1fd863a8897112c405845f17f522562258bf68c37112c5fa425f84be2252234cc8708d1185e46f88ab07f2235a0e6c61711aa186c0e688cc8c2f234430b88d492c318242fd47a782ba1e9a0b1c1630fae160c0fc8674812b006404a4217842e23524aec7211181232638c88c886f719341bd460f8c16183a458c3f11161215642a88d4908b0e1c1ca85d28ebf1d7c46c4755890e1d523abc22b0ead17361f885cc86df058c1b74031809e00c23bec6ff0b3a1c2442242f385e61df2439c87311a50426064810906811de629f85388e3f1de446d42e98e3e0ba2359c6f90d65) (ReplayFast.packedGroup 6 0x33c1d5891503ba26740d781b7049a019c6278bf118ba3014639894f11e62884380404591a20b8446d83930a462fa45af8ad31142027458e8b2b15ce2bbc469818f145e222451b861b001618ec27c83a317fa30243928733166a2c9c59e839918f6235c4a183fd0266093c51984ed065629a4022432b94922d4c195843b049a24545f886b7180a11142c9447d91ae075423e45938d92279a291c3b70a460c7a195c399124e0b8446b83f107fa04cc3a783d7133612541f089b9063a073c08c8593036d011646782e111ae0fc44a183fd02660ed40cf819d121e274c4b781dd06520cac1a681c10d4206c415c807f008a13622c9c1c10b3d01162c980f3008a0a3406d464b891e182c4c186890a1b0304386424f91b60adc158810b049d122e0d4819b091511fe5af8be911b6236446f8657102633b456988a1013a002c468890711aa182c247849b0cd6298406786b311a624541d1818f17fa28bc2108b2d165231ec31d8b430c9613e451b861b18121c9458e86b50bee2d4c399824d17e2301423f8cbd05c20e4c27d89d312de15b44cd85d910de28ac51a873712761d2c335860b16be195c48785fb0b6e131459989450d6e346c22286f30d92110c365850c93c316c42d74907898627ea3a7c4fb197a28d43a7873713e91d3e27d8d1b0de6110c21386f50c6a339466a88f3129e31cc6278c5c84a30fec66a84fb19ca1d3c128478989261092388c4c5026e241a15fc789057d14ee3ea853a88971c4422547ab8f56112a389c7110e2513e63d58712888713e4221443989f210e2399c9e10e6528d64f08c4893cb2784623441d883a279204ec09d13c926b65b689ac93c72c144f1421784ca085a130c26111b9275e07d88d89297028c4eb47c5946a23620c4c18911b11e9e52688d88903120446646fb8e2e1bea391c1370f4d058e0af8162812b005c04a465385be05041c488488937299c46c42ef8e46126a092c2ef0249072e1fe81ca81331f144a5400d81320032103c669040d18ce01b80e70316012403643658ca618ca1b1c36306ca11da521c9db0ea9217646788af10ba23aa025c8cf01ce012a080ca7714ea290c080491d813624742074a798d921b2c62241ff83fe1a82539c477081529c637387bd00ae02e406b4a6f839a17ea536c08101ad29ae4f48035844e00d2060c0c111a9293e0ce819f10d5227609f813d05711a3644e863286d3086c15e868d128626fa01ac13f006903c61b48cdc81b3233c07880d894131a2c40f49f996be09324f4c28513d113de0d78067036d0afe15f84f713f127a6249893d024924064f484088a1b109c622850d18be2402355cb530d75191e527899c8813120c3b88409059118de32386aa885b18dc21648c5918a233247fc7a50f79197e3338a088a83150435a4653963a2272204c65f0ca610220b6c8d106060c240b5c16d11fe05aa1cbc39713c5259e4b389e294d317f44b485fa93cf30744f34a67897e188451a4a658b2217f2531c1dd0bf9295e23b8a5694bb1d640b5447f91aa182c247888d0bf2030c2a1847e94b723841e48a0a94b323cc4c44a57892202ea52ac2f905c2282a529c1190b81294617089b909b1293e5228b529453234c573818f05a124861e082c490bf1cd462e885e905313e4414427784ee09f416246778efa093a1c8ca7701ee29d2197ca7714ea28a4080432787ca186427c86770886143421342c1864e248419041cb87220f8c16081cb065d1c36305839b0bf503ee242870c81f329d407c80fa949b182c2074a478f0a0b222eec5dd11a929163358b349487001428e4a4196922d2c3e0c1c30f81049609e8124944f075406b494796922d2c47c81c50386194202ec05d0d311c0e4a788f30e0119064138a27130517fe3458982831318843204169831205a220bc057082d11fe23f8583130511fe261847f0b6617fa191cc110e06304a18ec323128e0c7251fcc1118261c244f44a2599aa11a4479491595a623444698ae7031e2892459c9e7122a22ca51ecc05145528ee51c809b123928e6051835e8207040c07f485f98e624ec4a788f310bd28de5b589ac946b182c2ff4a3391b600f45064a318b32209a517cb0313c5095e12b82489307208c4c1881e8937121c24d4a2d84522832515cc1b13cd28a6183851c84af095c3424a2784520e545064a2396a6288a512c64f0a81288e6028b67085a2fc21b4c36919bd2886660893518de316462187e993ce26c460d4745983e1cd44f0893b188e1d2c62e87448fcf150459445718fd21f9c2b84a1f8a821ada414c829143b186450dc6770a191af635e86330d9225b43654a1998b2285e60d89e718851d1647a8744942b001430a47cd91e6346c3e649059886330462c893890f321e4438424d96ce10b201dc8db007609bc12647cd99aa3394128c635099903ee07d88ea849f236c1288905049d0dae3a588f30f9a1d121b4c36906d60b12509c39d11a505a60e481689297154c4a54757809e02643ab485d83a6102a2a7c031092514ee29d854f0a7104960ce812488c31184229403390fa2172006c0330019222e30488d4910b222c44288ec8eab0b0c24ec49d0ea928463e8889b1181283e36486ca83bf15fc0ef85f8941b236c15e82488fdb194c3f648e791ce233a505c8e110fa142a504c58313b51e861ce88d28c4b235444686248a2f)))) (q (q (ReplayFast.packedGroup 6 0x192430488d48c93192454488ce955f131c3224aa783ba2a9a1fac3f511bd19264da8aaf0c922332558c0b315212abe4da894b0c89152e1bf854a8a9b31642a68634955b145439a4a8f857a124c42d4a6d857a26d442d4a1983b60d6a133c20304d2099a4e2c1410eb206124d4c09f055525a6243862492ab18242a4858492a712342d747c38c3a107a326c7c30c9923be415817a90eb271446f486591be229c434447991aa15142c2824107b510d62a289ca8847123c312440390ca0b0a058c22f016103de470887d130d036646780d901ed0ffe21a896908450fe630882ea828f04ac47740b1828e238446f871901620be450588d48163236c0fa81f7016223343088aad028e237c1fc80b1119a184454443f991c21c642cd88e10e3204ac1fc887d11a90fe628783f9152617ec46781d500aa0e7c05182cb14da102c45a89bd03090bae1cd85fa8327064c16240ef81de0ffa06ac1d508f102c60a388e111be1c64058889b03222352058c8db155a100c17588cf03aa015416588e7010202c41cf80d5135102c6058895288072a3446a43ff817e0d020c8c95511c1035609588cf03aa01541cf83ff0806026c16580db01aa2a3c07581911525217649a8a1918dd0fae20f868083230fac536885d03220612341c8750d052ab646a814711be216446b4aab94c6035a0a3c22f028d2a3e0fa88da93bf0b14236804d04cd051e1738405028d23ee26988fa889b0f6c2c287df0899051e46a8a8f13be0e7c46d893706fe26d40a349df8eee23320a3c39f11b624dc1bf81f511aa051c30489df1512233a41fcccd09f620fa547c8d50c120e7c46d8937151e0dfc46689b5129617ea3aac4710ea92a460a48a90955301d4044817e954f04b40bc4aa58c1217f2551c8d703aa2a5a550c41b153f21845174a9d8c3a17f254dc12111dd277e15e89de8c9308bc3244a9992ae1e02082c10500d92a5e46b83f1025606ba447c8d707e2223a54ac6090bf529ce5938903920609321c5c38d0715106e359841b13c50e0e310838281ab233c53980bf01aa099a484c8cf01ca2422549c12106a60d0a536c8cf0292051c15c867d14d9210e1658842935307d44d48a91828e0ae2175c05305d52a3e20282e7126e0dfc0a4814703ea027c2514a8d8c122a22545c71911bd151e58e8b270a8e23524c3c50f130e142a4adc8cf01ca256a544c5fb12d217f2543c2bd10d618aa3bbc60b098e17ea393c77711a917865fe87310e4e3044609870918121bfc30d85e113c32d4c4d649a5911a150c4f089a4950b04ec1624a8385f2207a24dc0cf0876298424d8a4a8d43186c350446188c2105a540c099058503de07b82c494ff12fc3d34a7d807a0af434b47738ee6235a53dc8cd14961cb2533c09912ae260a528cc1f0e650dce62c83729327111433588d49173235435c866b088905be0b788b9132529360e48696948b0af41594a2587361e9a485c24d08872c9c48544278886109a4c4cd1b114a26224b9c68112e6156a4b1c96311a9288624a887d13b1284e3ab84a281f303e453b4a018d762914216453789a214da4fdcc6f08d1216e04d885a93eb225460449e7833e01e24b1c48f0c1608fa1d4c9630751277e33e885a88ff284c23f49cb8f6e0f6a3bbc48f0c1617e22a3c6b50c8d02d62a38777039a124405a464d8c9a22fa2d7c7b70b5d11361208482887310e422649b3917217e23ddc8d90c161eea1b9cc7318de253c1b9499d921609324cdca770a3a29d24c6c97310d1252624684990975229619b833307a50f564a483d490ef23543058a0090231dbc25146fb8f921bea0a6c14d0a411d3e07685908d97033c32746c98cd213d2350cc090c97307c4f24641989e1b4a2fbc49307850c9e6618cd119ce18d41f28439064e11322a7c09b0a9e0aaa2cfc03d057a1a6223fc8d108fe236c01e881313060e4c5164593919e14743db8459084515366378a2519c914f63e5853d0a9a14e2291ca2b13ce1c2436488f908891406234845e88ff2364466881311aa123c30589830d1226cc060839a86e724d43dc404586e60112194ccc319a2339c31a83e50886109c193ca1b0c3213ec67142e598be31ca13ecce3064d095e19489d28267235c01a82b9021b067c23e40c99022277c46b40b7914a0b92022c8d511a2236c02288cd007a236440988df057a095c05b88d111b2011446688d511b60af41fe803d0266032402288cd11a2236c01e881313060e4c51640c985c20e4c4e58a33025e0a6408688cd057a00f404d80bd09221a5c0e485910726299428089d303ba21dc1a6806304fa0bf205bc8cf093a1ebc19582e10726272c2b68a33145a0a8c05b88cd11b60e4c51982a3007a0b842b682bd139618845348a65138e073401f806b05fa136416283af019102de46b83f114d207342c8806b016e00fc17e82c50f7a0326064898c8657260c320868f0b31095e46d82bd007a0e4c12b410d81ca00fc08680e914a1093e3b586a8808b236402288d50c16028c2fd4067892a14b2022c8d911be108463d8be916be2b4c450809d0016234423f88d5163a2cac31d84f9091e182c46b83f1166a236c32b881319da192c65e82e1072615b44698ae7124e0e8c0c7812515de2ff45178889164e28dc59e861b18121c942fb87330a46346c0228a4f10d630e44f28737127611f44678a5f097e) (q (ReplayFast.packedGroup 6 0x2bf65af8a368a8f151c5af824c95ef188c3ff46798d2e195433c4af5919e0d5c06f4af388362fc24fec9fd1199135e46d82bd09ad2bc63d286610ce52bb65a08b5685f71874302421d85f608724f9c59713e5046e08d818295d70bbc04c8956951b04640b348a3809a062c0c245f78bee234a376c1e90dd9213e46981270bef0e8c0bc43a78bee23821adc3a706b5189e1ca8ac1049116262a485888013228c313884f0011285654688e084e3160c13848f990a22822424c9c102011e864e0865111f11aee2c78a15032510b61c3884883ff0e1c3d0837e83e707cc0ff441b90c62c7435b843b0836151c46a86bb085a145c47c8005032525464a888d488bb235c095845c92d31a541ba435d91aa18244b4435991be313c32b8c5918e631bc4a7893504a3117c128435786ae0d641ae88ae95d309ec46d487383aa04ac4394aaf955e23622b0c56111b1052e0bd814b02f1163646681cd0c12163434c412382460d1a572cc050a4728ac2918c1295c72c7446a8b3d0d6a2cd424dc49b122926f628b89bc932b33543a6899495c3233c3d7838295bf236430585fa95bb185c44d886695b70b841a6832495b3070c1ed49bd8cd623e446b800313820b124a4c7b7090625241644089811226f23b1c4990ed61d8a56bc8d90c422a92445c8d911162a22032c06500e206c24f9c58f13e6064a43ac2ad017221d256ac8510b06209233cc06b0cf21c7a1b1c363115d110e46a8b1d08852b3e16186610ce92a363e38a8c8cb7237c32d897492e725cc46f42eb85d6236255bc8d510fa123c2d44a8f91be120c32d871515692a3643d82189517213442987fe94fb1de429f85bb07b500c611a803093330b74242405983160124073803700b201b20ebc2b903ae2662512c8db071a00f432a40d994ee036453a490d87e20b8448644338866284622b83749397009c10e88d0931b2b2c437494d80ca06d2138c7d110a2207a09ac8db0dc61bbc1ba82710269148e51585230dfe3042320c64118e124be0ee835e8df7237c24c876b113e1c644c6894c87b31a2437d43d591c20f541ec48798e321f1c43c45cb825a04ac2e5455d8c161572443c163063d05ae4688117030e05aa20ec141109106a60d581a9041a266c4674415883a2be404e88a115a62b444978afa8827236c021841280832334020841490ab18841af4629910e235228cc21b151d036628c80d8816b215405a442d8bea10b2028c051119d17d62fa8628930317d455b447988f223421fcc3f911b1247651288d88fdf272c46a47118146247232fc1530e2115f63d2857c826f04dc32f47779516233a300ca8d11b1174653e88cc87070e0c467438b8eee236210ec21d0715167e2cf88cc891706ac245450b8e322842094c2f7033a04a210cc8e10c02260428541ef843207ba1d4c8d70752174206bc1dd01ad0ffe1ff88ce846308c43f74a8995122362483c71b120d127638d849c959b005400881929597006c00b8192952b23643058a8894b30b842e64847892221f44234987807a059a49fccbd14b101ee46680e500f602ea0b3c16711a124a654a88d88f2f2a5446c45d9930e23822c9ca9511b10146165805086930d24494834480e70b9c3cb406f80de018c0d8406980e601a40d8457d81721ebc2be893e826b010c125410385fa274a07fc5d90b2503f607f810301fa0bf2046c135011a03fa0acc8cf0596015445a415782b2055c34c465f90a2197a53fca7f11b12b2646c860b15112b1e4288913141126164c28822954f2a9c495c92b02f52b1646f88a7093225d2561c0a3098e0ac2560c83711a200f446d45098a1203b428944f189e2237a288c8d50a9218242884abf90a216aa0f7c20503dd2af6101898a92d325a446a4abb892a21ec4ec4ab9809206121fac38f0816237c04180b9113e1cac339420187ea227c1e940b181620b120f8c1f10401136616281f709b12ade314824c956b237c3d2852695370b1417e8a9a954323941c74a8b83aa2422463c8c7119906ee09581d5037529b602b86e28ea321ec3a88870873f0e7c4704985930a2082513c6f911a62b9c5778aa0902b2c9c4448b431029281e46a8613140d28063d2868b0cce1b8a323c1cd0bf50aa605182a880a3233c15c867d00a222d20b8caf9032605c445a462988761be45778a2f165218a432388d482d305a4468499599ca133631a84cc8303234c0c0833f0eb1221e3178a00907b2cd43464787919e0204513416b82d62342282c8cf14c20834358419395f22bec469883d0325035e041850501ad01d604580750361166e470872b0b35074e46782fd069a01240e980f308150946666825089b71e1c4434027845e009a1cfc3f109b5009e1cf88e111aa009c17c8a0b0e32237a013c39f11c223540138a8b01ed009e46a8609004e17ea058c2fd04060d22013c8d50c1202c40518995119a12fc24788cf00aa0b2c46d838714c62aac013806505fa18944e949958146235405888db070e13cc1348a8d119e0e7c46a860905962654531819108ee185c5494995873e2a2c47046498f3a0aca1cfc649073e233430884c70bf5152e4ca831e873f0b9c1cf8405156a152c467840514da236a55ac37f070e236a559c5450b5d152e32484d105ce0e7c20288d50052152a324c2e7073e1014324837f070e236a531c8cf00aa298c2054649880a) (ReplayFast.packedGroup 6 0xa4441d84190f5a1e8c46989550c5218742ee4419826e199c42882290832234a594c8d50c5216dc1c04b19844a21ac42882db0452156440f4a718a7e0f6a057c0af11bd1ba64f686e900ae1e1c46940af872600f415e80af0d0a2ca443582270926237410d8851149e088404f807d045229c4333839313da1674140811705fa0c72538ca710532235428583f110cd29c61c988cf10b60204538859d022e0bf418e4a71919e214453881d511a508de3d28210815f2ca465e8be910d6089c24988dd043608945278221013e0b6c67681f7046e304459587d10ab22cbc14c82a516be31ec46f8c3917fa2c64398851500fa195c09b88cf00f2020458e8a61164a027446a88cf1a36064c4698ae701be2bbc05780e7145e292c5208815164e141451b8541136e26bc3258bf10e6e301449d8a2b1886317c639894f11e61c04660893518de313c62c4b2f8fa20be41d34b2b84522caa596c7a50832234a595c851103d2ca6112885104521efc40f447988f2084c3f6c2c90ee21fb2591c0390e3d281e5178861019d275650f88610d6d093e46f8497049d1a8e46e888d0d45255646b876d15451bf637e87fe8b1706742c545ef873618442f7493792aa2342382ca8f11111bf638286fc83a3235c0e889d4864b2354247888d140d0c86192893706412c5e59e89e0920708a42ca868b056501865f488db0c9627944378c05159627045f887e712050176030805c819f033c4f18ae70d95239e59286f914c229fc525470b8e16239a585c863151e18ec4448b308297052c469442b964a10aa4f2cc2113c928d66108a348e6730843994895983e28d2392c8950e492bc644a8c0a8c37186c3924acf8c36302a4d6cb55135909365aa824c882b10545954aa5882a2cb2005c4150015027604e8b2a951f02745964863813a002a35ac8630d691ade43186b68d67218c594443b88761aca37cc43b0df1033e06786b28e5f1cbc470412391ae01d4091442d85be10b2314caa511b105160a28ace8beb17d431448c391862362211c42311a922fe3e988be901b086c40644d78466135a394c72915e129ce53988ce8f8b1f1446c487390e6234a2c6c60b0b1927be0d68a8e8cbf04e432f46af827a1aba25dc9ef11b1126624c84ba826f04e409b464d8e2e1932513c1a11615273647089e90e5d1eae4e68a4b0876289c4e68a4b08761be404e8b2d16be2c5c3d58a37163a2052491cb5f08761be404e8a27162e1eac51b8923164527364e684bf14c2033c37c809d16be289c58b8b2d165e1eaa509c225080a284a597c915146d2736305867e91871314461417d8eb205f2491cae711a6233c530820d1399126e2338922812b2b9c20a8397162e2d7c3d58a37165e126c591406980d20252473c63b11cd2cc651b87aa91cf239c3d54b2f965a222258fc4c90fae23a258ccb1f163112f634784bc964b033c37c4b23965a2ca44e14b218f8e114225ec45b09792c665af8b1909f11076178841c963f2b9c20a4acd91ae2ccc3358aec8f43145c56685970f412c6e0fb84f29633002c31d8b1d16552c5e0058b2d0c752c564678a61041a10aa166c2ad059a237a589c8d914ff188453f4b1190a2156440f4b0f8436236a2d0c1f90b412c3638c88de82130b74093813d05ee160c584818081df04240778684954f07345444aa1952a2352357c1270d5d231e04d80a3118d20f6317883c927f2ff460288b28fe732f439b893b0fe624fa27ec4fd11bd27be30485fa8833233c0ea84189327233c165880a917f1a2445f499183c627ba4c5c8d303ba04b4553422d824a08b2108c6ed04210d6e46f88dd0a162352169c40b01722a820edc1db05a60d6a0a5c119131e14e446b812d03aa052a41ec9931079151646a88d10c1215141ed82410b0d202e46780550f0d1946311841e8c2b247c1c886510c29075e36e880a8287050c0eb49878092146a495c679022e059a2b9c1cd023215cc4c3481d903a12e2472c99111a5065e4698197101d1ff646983a302561ff40ea80551255203e46981d5101d14d646f87170a692126222868d100e2122320cc3b0dba190217dc60705f51bb637686e2897712342ed876b0975028646b8621014122ce4598a2a90b7009401f80da86bb0d742cc480d857a216a3fec8d300aa0e8c45d469b91ba1c644064205840a262a2d1c7bf0b450c563fe8314814b0294472869a9423089446d437f844a10141bf443188622842492c8d9098e24924c3c98711a114a653b8a75123e14a44b64b0b835a17b2584c813073a260a0c8c8e10e3206421dfc8d1106e0efa583c92b02f127f60fb82c4932b23cc4ca458b91ae0fc42c549bf857a086c4df417382e62b9c4fe4b058f8e174a4fecaf91601259e46d803d071a0af4112865491cf205451b4317919a131c4fe431186220c5c50647c3810613d220cc8cf14e629b4473420f841e1062397c76d07850ea646b83a90c461f0a33ac7ff15ee02da1a4c6650ce9080e101835106911c96392872f1392302248acb1d1029151e5828a61019e259c48a8546960b2c14525843b12ce24542a34b0591aa23643058a888c9f10ec32745f7825617da581c3fd080223aa3c4c0350f1129ce02a82cb11cd1f1626387c49177234c09588ba8e8b186c3988c090a2a1d124fccb35163a2d7c539444393f21db42214b0195de28ba57fc2bd1351))) (q (ReplayFast.packedGroup 6 0x1fc54d4af391b608942164a8d89060a5435248bf8e2e22fa356c7e70d592976530850714bd28f61ec875494471e442ee4a0190a210141b7870d0fa61a2440f49ed919e0bf407a81d28d3b0b8c15c8429022a1a724f2c87d091e224c39985b50701278e09583a30949276e5fe8a3c93670aa42fd4033961a00ca209c1bf082526c63f989a795e203823d8cb1d0f62253208dc1870235265659a8b3d11ae27844d687a1130f2c7450f494d849a1e844d746258c16123c31245e983ce17a44684917909a20c4411427b97d2236c53088cf15a2234451585231822304c29486b904f61bfc4f9491397d2236c53080cf119e03843258bf10a521acc4ce4911892a254247bc7e90b5d23d642889109197236c1c98655049207d415c811314b91ba63a5864b0dd1104e0f18412916f1b54350cc1317fa1a82209c46108250cf65378166842b079410a433986720cf425247a7919e035c3d3484786b6346a41ac22910a2207a402c93d14411fa6311861d1109106e53080cf163a2c9c59e88d5119e106c3558391128d1f0e53088cf17d2236c32580e10a522bca3a7c9130bf51d0e467807f01ca0e3a20cc8d50bbe0f6a1b6c8d5111a030c1c084190b4d005600a8013119e11dc04d8986805f0be41b683950ba5008e011802f01b50b4635b844517d2236c507898d05a117be09c81530bdd1cce58688708a03237c627865718b231cc6378500884701dc211470391961f0a374cc5d11ea1332356cb3d049911a662e873718e624ec4a7899484a331d4637825f08d2094234bccbd03ae1b7449a8c7519821c0a331c6630dd91a365af88d311a2063c1cb87e715c6093206ac0d511ad19c64288a0080e301c44a646458c9626745f88ace8c83263c16141c791ae0fa40e341638cc2058a288c64f143e11145fe8a0f0a520b42211c35315b2152419043278d96182427d8ccd17fa2c741268a1f17e230142918c4318b231bc49a83fb19aa339419386350de20f9436984391436186441f8cc1197a108c28888cd149628fc106868d141d003e007876d021d08de46f8237020a0842315c4450f420d92115cbf30c7905261158149085908de11b88de83af075c32042678746015416582668b7f0894522443b96be28da1c6c38d06fd0b6e4d888da84ff2944025873284ef12fc32288d284d30af459140e18c962794025c9c9180900ae46782cb0095007e015801f02f5025e467808100aa11dc04b80e082ef236c1348b1a82eb204c46981d502560124252415d82ba057c1fc417382d22c9a0b7c583103d05a621d89e315ce193a082c0b90c56250c1564079949e21ac11384930442027c05788d9011a234c20083fd053201e446a81050c1229a2082c229149e086c112886b044e124c110809f00fa02bc46c808d11a610041fe8299054a31ec03c816f11be23543d582db19da2ff415e81690b7e245c398810501fa16445344105922e2c7456988a1013a23441c9803d05f22d7c1f88bfd0ad21734334881302e605dc4ed89ed102a2c9c1e48be904fe28dc5718c391a3626dc0ba85150c96041405589c104ed16fe0b48b1d15a6228404e816f05f202bc1f888d302561e7c1148a4f0436089443582270926088404f807d11b2023420083fd05322d7c1528c7b00f2237c46a87ab05b633b45fe84ed0b7e0ff420082bd01fa164453445bf8b9a204c0b98815164e2fa451b8ae30c3626dc4d788d1072600f417c8bfd0ad219a461c89db0a2a0f245f48d1b07ae2fc44dc8c05039227940b380ab022e1fa213bca23145505a64688393007a05bc17c80af07e2234c095879f11be08a4527821b10d6089c2498221013e023420083fd053201e416d81690b7e23441c988d302d621ac5278221013e089c249807d04ee23441c988d302d600f4527886b044e124c110809f00fa02bc046840107fa0a6403c82bd02ea2a9c41a45bf869a26e42b485cd073e19a440989db079105d60fb8684820b1d6408282c482df2364112808d05c202bc4698229149e21ac11384930442027c20083fd053201e446a82bd103e204c2e680fd0b2229a2055cc3911ba310c62f874306b101e646a88cf0f0e01e404088dd01be2bd417080ab09222a8c1f881bb0b9a0e640bb8175115e04c41cf88f7108e05ba2d5c56b09b1129658388d2849b2c7412688d489332354338874f093109364d7824d0cd62cd450f42af87422012138c8b7136505be468839302dd02361f88a4f044e124c43388d504e2234401e886b149e08841138493094a235446c827111a2088404f886b149e2a9c04681dd0c42234c54b8a9500b6167a046c8d311aa09c446888d9154e089c4d388dd10fa2c344358221013e167c02d8491007a0af434b80af149e124c112822915121ab41af82af08ce207c2e9887110260e542b985a70b7e2a5c17081cb011a1732252c8cf00f2020446e849110fa234c46a88d107e206ec4aa85df0b52169c1c98419839a2a32138c8d9044e124c52782e104e6235424a860904e21292148c05b152d09c646a88d90c1221ac527822709260774138849100b60e042db8a9711a509c64f38a89119d02be46c886b044e237410d8225149e088415e80af11a22c641488b19044a21ac16d813904e2089c2498a4f05320fc4433429191be2144114809f0926199c09b86e9119e01e404088d50922182459682af0b56) (q (ReplayFast.packedGroup 6 0x195c0698ced11b6313c4688ad10d96085461c8b5f146e186c28a8317050e123c305887d0776057446183c90b4a211408c853f02c60c7a18bcd1b070108565738a5d15a21b2c46888d700162c945778a07154a18ec5f487050e262cd446f842118f6195c0698ced189e2c745938b3d132a186c18b860b091e235c1f382431442237c06988db0bf61c644a884210146130c1cd8893084a160c33088710bce207c05c891710820a5427886c704290c5e68d8b5f1872253428a831684af1754049825687031fcc58e8b27167a25341becbf1134d038659a88d717d226dc03080e10b1e09345f8416382c60baa18bcbf113610c4e467848f0c16086c406894b062e05e632484e880870c4c31088cf0086236c02b8035085e0df41428493127a044c0ee84290d5e05e41dc832d06410df617088df085e0c4c2858ae714ba2c945778a07154a182c24780430842188446788db006a12a45668b330cae034c6768c4f00ae346c573800b154a18ec5f4871318f619ac46d8cbd03ba0ce41be85d517fa2c745938b3d0bc227844db841714a230e439a864b12763174639894f11e611ac660893518de31646218a2b180a2fc422189890702219a217cae7001629745928aef140e2a9431d8be90c16237c24780430626108431088cf11b600d42548acd0e262ccc63d865701a633b462781dd00ae156c2498c39109e1abc2a2842e8ab72b9c0058a5d164a2bbc5038aa50c762fa430588df091e010c18984210c42233c46d803509522b343898b3318f6195c0698ced189e0df42718d1b187210ba2a2c3d11a35138e46f860b11921f643eb82ea895316dc4f483e785c228842d443138086077402b88d711b6182c290831313d200d454488ce8627062c46b812b07e20b8446d8393091e07743058a210bf216a408c83c10eb21f040d8807f1542233a021c2e1008505be428816e8087237c21083e7050a0a0c1438ae7001629745928aef140e2a9431d8be90c162344021861d0c460c4c5668713120e188456886cb091e034c6768c4f00ae12a443e894507a20b6434e44a988c6119432b8bfd16be0de2232c8df119e241c428866706de229c2c18917130a207c41d87d3083e0e6c46385270ab602e43d3446391be1b5437086db0dbe245c41185271076107a217cbfd0cd62c745938b3d13c217844db85150fe6192c20bcc1118260c8c38486ff0e0e1fa433743e795ce002c52e8b2515de281c552863b17d2182c46880430c3a188c1898acd0e262b4436580d3064d0e0619d817886fb1884467821b085e07bc421437997d2346c63d8c3906f10c9e46f84210c42233c483848f11b6182c1be88df10fa1c644a2889f08ae231c21280b9064d0df630588db0c42233c46f842106fa241c311861d0cae123c6768c4f07ce199c1b78583122e261441d88c7084a23f42ee80b9158a0e021f3c60b11b61884467837d18f62fa461c8d1b17fa2d7c1bc43818b721ef21bec21b059626ca1bcca370c3626dc28a87f301c2192c5f88c111826267457486ff13e61f9a193c7e3133e2aca189c8d1091e237c0ee80570b86171415d828712e61da43b287db0332120c4158520857716dc510838084ef0954572858f143d085620f8791042a0c4a12acbe911b630145728a2b131a287a021c8d100861582107c45b0ea9074604684a2808730e4468838b18f62b9c0058a5d164a2bbc5038aa50c762fa43828713166a235c56886cb11be195c0698ced11b6313c0ee860b00ae028c25f84c509862d7c51b861b0a2a010c63d8cbd189e237c32b8ae7001629745928aef140e2a9431d87050e262d7c51b861b0a2a1cd449d84bf119e130c0518b3511ae2b4436588d1091e182c02b81a103ca079c0f187090b2e161c3f3853f167a0e6c2c1824d0cc22fc44d38c5d18e6253c47981d112f61d34107821b137e0afc273420f997a2b443658b35164a2bbc50387e7167a09343828a3717e2269c62e8c73129e23cc0058aa50c761c4c30d85150e6a24ec4688bfd180a28ac6218c5918de24d4660846b1a36211c1934043882e118c23284a90c62083c143825504521b34367858305ba14fc2498691008615fc2c38817048a12dc275823d1519095626184c5162212fc4678ad119da2fa457388bb0bee204c5fe881f136e224c68d87f300c21f0c13b8544841f130c05188d711a2123c46d860b084a288405c820f12a2160a107c4bf119e130c26288d711be22ec409838112a2258c40f820f073611c4241825484ef138c524425584aa1aa20e8c0b905961bb440988ba81a71014069419983ce078c2c040d391b6297402b8af3028224b41be8379155e09dc01488d116be230c63d88cf014626d42df82b3084a280c46e8a490f3a0aec05c82cf0c4a237c46e8657091e252c5fe8c390986233c4688c4f15ce32f4069894503322144333836f1282229c56284710b06198c45f86a50f321cec4b141999a362fa40058b2515de281c552863b09f22b4436588cf11a2333427d83e7160e2ccc5668a370c3626dc28a89130e6a317449d8c730e96253c4798cd519ca27dc41f8cc1126a31bc62c8c4304f630145f8899d0fce066435940d391ba123c261860b11ae2884069885112a20e6c23885830cc62462069c8d709961734439812b07e2034c1a68381032a2bd40e8419995f22bec0cc80f8960f16dc510838095eb) (ReplayFast.packedGroup 6 0x229c31088cf00ae17ec2628559103e1b3c2c183350662249c4ba814b012102ae25288df120e199c42888a70bf613142ac881f0d121b3c320897505c2046419680918b660c8424a85a8805b237c01688dd07b2010e43b870c805b2b9c52e801d01a6236c62788df03ba015c01680d314ba2b9c5928aef140e182c0cc88dd0086021c04887d510690246247801d11ae049446d839311be199c06981dd0c16015c043856107ee29a43ea88f5096e233c2e986cf025a262c01a857b02aa02443ce828d057a139c20580d704a614cc2588975052a1f6a048c8cf1286235c46d8ac3058e092c124812f03ea0ae43b680d501020fa41c7816108dd010e52e8ae7164a2bbc50380d3071631ec65e8c4f11be237432b800b154a18ec5f487050e262d7c51b861b1872145439a893b0a16346c4288ced15a61b2c3468bf1134e3174639894f11e61c04660893518de31646218043098a130c2ac881f0d821b540c140438c1617ea016c02d11ae04ac252812507260b843058a891286233c46e8133091e095a016c2e111ae0fc4095879f00162c945778a07154a18ec5f487050e26236c0ee860b11a22b4436583f707fa100453485fb16be233c51b861b062e00b411482990442089c527840b0f0e0ae40d989ed01220d1c40983a5103e0e5444983d711ba12544dc848f0b52045407a81c3124100b659287050c160c4c5af8a370bf631ec27d8ccd197a33b45f488dd0cae30e428a873512761d2c01688931a361334021835a805b13ec666860b11ae0fc4170831318f632f432b873512761d2c61c848f164a1c145af8a3714d210041fe83f702562cd46768be911b621142e98831107600b43ce828d056e0af40e98a4913a60d0c011869b17fa2cf468d816301c202ac58e8326805b236c4228c390cae123c30582e106262d7c63d84fb197a2cd40b88bfd005a07e40fb81930fce2cf40708c5d18e6253c4798cd519ca133468d887d0e3223042968295083e090c55b435b99ca2fc466a89a712350c9e5f88214805b00b40814317919e235c03f8065071d0c4e26385fa8307304c4ed416181222c0a0aac16102aa060a0ccc8df197a2b9c0058aa50c762fa452e8b250e0a1c4c6768c4f0c16234456886cb033221443a78a08833331ec1ad8b5f010e346c51b853f11ea14ec30d85e90d821b542af8c1317fa26dc5288735127630e43258c5d18e6253c4798701198224d46378c59188628ac602804317e105c64a1856114d21fc4561401d91be182c00e817111ba123c1ec89a5073617ea0bcca4502f105c60ee88df01a6007446b819900ae0c4c09584a51026278c5fe88dd07b2195c2478c39031e2b9c0058a5d164a2bbc5038aa50c762fa4382871302e231ec6768c4f0c16260c3608c130e62145439a831711ba22343e38b210e3221c42e9847f052a20b441981f90d46107c12180c2862f346c18b89a307f10c5e56986cb0fce09dc4db864b18ba0d646218a2b180a1a345f8431391ba034c00e87bf111a123c30585d30fd617e20ccc8d10332130c49442bb82c61acc59e4277966a2cf44c389ac84cb0fb41678a188333234441b854908a2268c3e4840282e3131c30585fa803b007446e4163935e1e8412640a7892a04641904043966a1ec446b401d97d22b9c0058a5d164a2bbc5038aa50c76010c0538b5f09f2182c46f848f003a108409f84a9159a28dc30d88db0c4204f424984e31a362ccc0c7866b18f6195c65e80d319da313c58e8417164e26745f88af104fe1cd449d80d918ba31cc4a788f308d6330449a8c6f18b2058c62788df0cae108463d80d319da2fa4573800b14ba2c945778a07154a18ec02180a716be13e4305848f003a04fc2548acd146e186c2718b1d164e26745f88af104fe346c20b80d90fe60dbc043416395a6104c3658313143e2ff42228ae514f1036661c864a814f0b845738a5d15a21b2c468801d0c42237c311861d0842034c6768be900162c945778a07154a18ec305805702e20a1c61c8b5f09f203642328d1b11a231ec46f865717d2313c0538acd146e186c28a83790fe62ff44e4864b0db61b7c567852717e213840b1417195ce297456886cb11a2007424780d317d2002c5928aef140e2a9431d82bb159a1c4c19341638fce267206cc90711862512053c8d1091e237c2e185c512e61da43b287db03321974241401d85c20072011c7e70d761aca00ec60b003a2a24467401d91ae237c02188db03ba015c0b1850b003a04fc4f483390baa1cba00ec8df02c6142c28384210086195c0698ced189e29740ee805711a22b4400e828318722d7c011401d91a2237c0b1850b11ae1084021848f11b6182c51080a7003a088439740878bf60fe426187d302dd008e63d8cbd15ce002c5928aef140e2a9431d8be90e0a1c4c51b861b0a2a1cd449d86cb1a362cd446b88db02562c745938b3d129a2fc44d38c5d18e6253c479846b198224d46378c59188608545fe89c9137e086c16583a304ce28ac524817b0c7a021c0ce867d02e2008c50f8264810f235c09583f1166a223c27b8087032603641b242659482111210acbe904ed029e4a88a4505661e742f78471042e0994053416391ae010c24788db03ba182c02b812b02c60e4c09e813f094a04cc4f4825682c72b9c0058a5d164a2bbc5038aa50c762fa43828713166a235c46f842118f6))))) (q (q (q (ReplayFast.packedGroup 6 0x236c0be88cf05d2074c00288d7024a0af4057854e800b05f446d88cd119e237c0e9866710a21efc17488dd07b202644538315000a07940f38457000e11c4161849f134225cc3d186cf0f5a1da41dd4005919a236c46e817d119e0ba40e98851062a026415e88df0a1600d401e83d905de001446f866713421b3c4c140058586160c2d181d511be199c44680570256129419988a5079e0e9c432847f027a07e405a800485df233446d87ab02fa233c1b48bfd11ba074c3df885106e21cc4174831519da026433588df0a162d7c0c7865714961be458a8a61140e2a3c627820d18f62fa45998acd05de10ec2c189b715ce168c5288ad30e6a260435c88b917e22b9450780d9188a31742808c73129e0cd21ddc88110490dc646f88a70cce304460986c5158a24043b885510ff50cd65698d1b1496283c6228c5918de24d41fd846b198630e458e83ca862b026c509811305e50bbe46f88a70cce1c6c24f89a110ca02a4362840883a7233446d88cf05d2074c1bf88d703aa04ac1988035130627a448142e991a218242a488370fbe0fa20e9c8df11ba044446d817d06fe33b446688cf16be063c68d866b14961be458a8a61140e2a3c1b48bfd041a23743d58be90806270c51b861b136e0bbc60982e903a62b9c35841d3919a237c32b8c4f06d22ff463d8b33133a2fc413f8c050e6a03645158c5d03a60d62174c8cf006a233415e82e907020a143ad41d3988a074c50742ef8d821b1c4c142e9806a27a41e142d9909620b418a41e388aa0bbc575864d11bd05f61dd84590776079c0f1817d05b223420bec8cd066a0eec46e82e9119e110c46b81d503d2236c02b868b11be23fc04d83711396202c484828f02f90ba646683bb066a237421783bb066a237404c845705d20b0c47d88de885f233c46b81d503d2115c34582e911ea0b0c46f840d085e23fa221c09908ae0ba416188fb11bd10be0418a728853237c47d885114cd0cd61dd81e703c610bc19a88db06fe10a219ac8d7119e2a8c03f812b03aa0cc41f88057066910be16c88d088530eec0f381e5000e237446f88fb0827237c38a84570d1616642ff85d30f261b5c429883307db107c55a43bb87760fb420988da8777234430488ad077613442c9441390a20dfc2ff43ed87da233c02b841311ae2a8c0ea83f1025601fc19883358d1617fc58483348827236c1bf83ed119e233415e803d11ba223446f87150bfe1b5c55a80b50905100e3f38ae70d610fb61f688de85df0bbc54043f98dc217fa1f6c8dd093a134402b868b08b60d6c2cc85430a722c244c5835e87d30eec2bf43e780fa1d6216cc83705b10dde525864f119a287c42443718eae08720bec14106ee0dc4512817c877706fc2308040830b260c1ce814103090e363b08331103d0e0617a82f706450dfe1ce82f10675001e303861d0bae001a0f0c1e10c090b66304858882231f1c4644005850e233404d82d908ae124c24182c902221a8c0028a5686f32d7c222435b87b2083a19dc14107190cde17089b506590cd64e282f1067d0cc602b881309490cb61ce838706fd0c8e04689a8862f238444d86028627150412640e380fe038a15bc8d7114e1e1214cc5cf148d0a5601a8226851b2cd435642778d6621843f3410f8226043a129c8db043609bc1344249846227a211dcb250e0a06640c788d115a21acc4ca422d8e0a2c2c51b8744844f04943c382b88433007448741d3930e11120ccc7e704ed01ce117840500e5060e59e816282e32c242524161919e026c3a1415591ae090c3e085f282970cec19b84a4825f241441f40d5932608b2069c0a30bf5007646f860b003a238446e887d0432224c2fd402d844a20d2011ca930161007646f802d003a2374305848f07b22694386401d91be00b400e802311ba241c32b848f18720e2c63d818f09f632f46668be915ce002c52e8b2515de281c552863b16be13e431088cf01a633b4627860b0bf613144a28d1b022a28dc30d85150e6a24ec3a584cd19ca3354479894f18e631740b080d317d200b400e802318722d7c52e8ae7164a2bbc5038aa511ba237c483860b0bf613144a28115146e313c32b838b18f632f466684fb1a3633b4005863b09f2186c28a873512761d2c2668ce519aa23cc4a78c7318ba052c097882307ee123c311862111b6245c2bb857b107605545fe89b70c96304460983230e1203520b0cad30d961f9c0b08bfd136e105c325416197d2236c33687fd0c89055646788df00ae1b6c36f821b05960da406b8a63057e25d427388970a6102ae0ad814f0a41008e00e84fb197a33345f48ae7001629745928aef140e2a9431d8b5f09f200b4311861d0c42034c67688db189e237c30588d115a21584461892507ee130c63d88dd1872123c32b89e51a36045451b861b0a2a1cd449d874b099a339466a88f3129e31cc62e812f0296207c41189171076107c0aa8a5d15ce2c945778a07154a045451b812f0296207c36588cf03ba19b41b4815908c6192c524823b159e008c055415597fa26dc3258c1118260c8c38486c50d861bfc3f48527047616ba0a5c6c1116d04be36386e10d41045658e881481ab1bfc47b40ab97e22674048c5b707b5007601680d310a2007404c89830d121c3200ec01d005a280446880d311b60774305805711ba123c05588db11a2237c483866710a2) (q (ReplayFast.packedGroup 6 0x1ff446743ad90fa258a1c6c32308350de63ef847882db32f4389861b136e1454502816c86ef2784335899482db32f416d80f10dd1050e16f88d1028204ac3b6827302860f9c0b6400b801618ec58e841486e7282c58f84ba86e3233c1068a610a0a27521b6c6210eb909e613c83ac84ef2b9c4c041838df22bbc00686b104ee060a1b5c52906c90d6e2f182c28013163c2cb8008866b253c62188f30667316444187008653111c4ea404b912a012c51a41538272054c4eb432394ee14bc53a411b827a046a137c26f0c650c5630485fa861f18241b7808680371c94050851508d10046008801b148226ba0c5cae717fa0ddc507801b17fa283c0c58013137906f60de89b8860307240b34221907626120d6c22105d9068630481a1035a10d2100c72504020282177c1d512f21572176c03d072607d450642e986020c3a16cc62716090a1624885a8847b224c11e40fb8fb21f5c07d423d8fb20f242c185e2847313ec65e8ced0e4a028428a885e843f2fcc60288b2843b30e432542018a2a1fca0f2c607153902be09280ae83c71bc419441d391a2233446d82bd007a01e449541a99696289c5a4401b8036006416d419b8336068451f4013835606b451f40118022004c16d4187800a285446f40a98a1e0b7c30b833e81432fa41be4033800a285446f400d953e05a2004c9970325001e15b80d701510016002800711162342003c2e9000b237401988db119a001c0028009033a067c10f82310926237c498850b11b60e4c3c78a328013236c4668033001a001c46e88d700120af410d88d70c42028401e81e311be08e2006c8d70066001c46688cf06d20034406828511ba0874214403391b623740028033000e23340c3819d00ae079404f81a9015e237c3d988cd007a0bb418889d8830f236c0038005006606744668057015e1dbc3b68187007a135a0c3c8510bfd00ce46e88db11ae001c4e388cd11ae0af401e87ab040231ec00380331a3622343358bfd031e292c37c88cf162a026c5178b5f11be313c58e80b503a6195c24c8b27030e28fc4ce84450e6227d45f9893f14a2036439a8c5d18e6253c22f8c4f18f62ff41bf8ced17d2283c6228c5918de24d41fd846b19861bc461c86d28403001c46d885106fe17fa0e9ca8f122a2bf2003c00711b904064e0880702021ac2003c8db000a237c100835b0f96074c0ce8007119a015c52781a915fe293c1bf88cd057a174c46681f50c4d080600281d3000e233402b88cf0136236c0f2c19d149e20420e9c8db11be235c0038c7b031e292c3d5837f0402116422d895906b61274250859915ce2d7c62786f915de28bc46b866b151e245457e854319da044468d8b330cae2c740e98ad30a8e193c3928a1f088a2fcc578827f0e6a079461c81e68403001c1bf8ced119a0af401e87ab11be235c0888d1b0cd6195c4468c7b031e292c37c88cf14c22c5404d80b506d2281c6278b1d09322ff45af8a8f122a2c9c51f873115fa26744fa8a510e6a061c2228bf3127e036462e8c73129e117c3dc893518de316461c8c4283cf313c4d38c4318ba14041b941e5916618f45f441a9850a124c435876e83172b9c52588cd0c9e28a450f891f03521af20c3cb1d119a2ccc5258a1f15ce14120c2ca4b119a28ac2918c111826287c57486ff065e1ac2046c94f1a360daa003c8dd11b60014466800711ae02341bf81850f960d6c46f41858d161344095838c811b235c09588cf03aa0cc40ce819f00ae1a2c46b88cf03aa04ac0c28187031600d40b0849300f204cc3ad81f10589003609f800c800f233415e800708b2188446f89ef06b614f451d820114c9001e1bf808d03ca079c00388df11f6104a0dfc60d1066136a046c8cd119e00f444682bd013602d446f89ef09320b22002c8dd111a001404687bf037e23443048549106e1f7c4ac88df06b6199c29d84830fda125c35486a70e3a2b72004c8df114e128431080990012236c10d803d057a02843b985d7047207a40f3845505b21d54332853510ea107c306871084730adc46d8409072626aa0dfc08d000a233446d88dd00ae06fc46b823911be0d6c16e80af0ede124c1f8886684732374046850b11bd06fe0468005138e2372046c00511ba023446886090a9220dc45687df0b0a06fc02084530a3e08e446f849d06b6166425b823d0aa908e64ac88d10c1222b40df8549106e1f7c46f849d06b612842cc81d2840314744a441d38c120ccc3f7417d857a124c191408d91b605f41bf800511ba233402b845b12b2023446b812b11be12741ad859905ba01e4408876f01461e341d388791132174c51c875f071a224444085030d9a1d94277408d94961be446688db11ba05f400281d314be2b9c5778a07151e256422d845906fe33b401e818f18f61eac5f480570cd6188446f8657093a0d6c25081110b320b7429e8d1b189e080410d8bfd163a2c9c11c808d0d961ac4569899b0c120cca046c08d102a1cc42a08b3313c20bba100c8110ede1e3424983d304020c52199ca7d0cb508e6437801704710c561f9865b0f6d0bbe10d8bfd136e2c745288a1f0e6a1aac5f88c051456225462e8c73129e117c3dc893518de31646228379141d08e6608896d047212342ed836c83a7141c27f88df06b60b74177809b057a1e240e9840e85df2344304840e83a703342c84005919a) (ReplayFast.packedGroup 6 0xac40668aa70ba1031602088df000a285407680ca8187031c46d40b391b6001446e88df142a0104056812b119e026c05980dd0d1e04a456982bd01fe250c345822905620b1c6278c7b1496248c5af86f9031e2c545178a8f111228dc5fe81d5163a2fa430d89b7166a0834530865719da2b9c2828371051a2fc413f8ae50e6a012c62e83ef188a0d6468d83cd1546034406284a50ba2164405d83990392124458181c7018504a61ae845081bb237c0028a15008202b405988cf01fe00c6200894307fa0fc4095809b03aa0af401e80b5006a017c3ad8b090062132c2e68181054a0d5c44e85d101260372018c03500be1d6c15e81d5013604ac1f88b091306129419f818102ea0b1409e812300f200c207fc0ad11be28541f8812b119e026c0ea82bd008200f405980b501da237c0028a150082032c46740ed857a075404d88dd11be22340208a1504521a2c2a782ad05ba04f4094858b018a160c08c85910fe9032e01a805f0eb60af40ea809b02560fc45848983094a0cfc0c08175058a04f409180790926034415a40b580de1e5403440b3919e010401e82bd14961be40c78b15145e2a3c04d820d11be00144918a6116be2ff446e8657111a33b408884031a36270c58e8499016a28dc51f873117d226dc52880cb0d1631ec627873501da2fc46028a2b0096317405940cb97d201040c780ad119e237c00288dd163a292c37c8b15145e0834530840316be2b9c282831317e22a3c4e18a3717fa26dc01e888d057a02d404d8499147e3014515804b1872310c62f865712461cc4528873703aa04ac4c183310222346c67680cb18f602ca076c6f9162a28bc467820d14c2100c5af831315ce141206ec1511465032e1ec8715037e23ec2ff81e510a6213409c8599083e0b0c2a185390b92171c4b940ad91b6237446f800507b2235c056849d018e188451c82bd00822a9c01e81070ba21ebc250888d0196083c2a187cb0a72169c2dd865b01fd032e1ec849d0f5e1284310888d0a12037426784850a4a16642a180c10ba6169c306882d0ce9031e3108a3900822a9c2e882bd11be1ebc2508a15018e03b406580cd032e250c0c4815313ae0ac42cc85430a7208a40968170832f00cc28984d1090a0b743c440ad91b62ccc46b866b14961be4020818f162a28bc5478aed15ce14143f3840f0f56237c0028b5f133a1c945fe89f517d22fc413f803d057a233c04d820d14c223740888d1b0cae22346768b1d093202d41b88255147e11140258a0f0e6e311462f819718f602b4569844104a230e4227419791be235c0888d1b19da0d6209cc84d10a623ec38a87a5037e223409c84d512d22a6417d8a6f0f06129c20f84111516225c18c85a70fba1f942e941879a3630e428a88d716be292c37c818f15de28bc5478889146e297c59a8c7b189e1cd458e8a4b0df22bbc5178bfd164e2cf40808bf1180a06140f34101935e0404126417d85ea0bdc0be417f8a2a1cda0aac2f50409043e46f809b01461c44570860b030d037646784a107fd02b630485fb11c61dfc269859913a1010600288d10c12268c22887c90bf620dc2a487e103bd001646f8005080a2852018c0d10561003e1188244800b236c14f88d10c12001454488ce800b237c50a82e7000a194c0204005808205fc01881d50136237c117800f000a043c3a984930102279c25780b90f5e15f405680dc801f003c0bf414393d2050a007c39d07e204ac3c582350466055424982e9001d05561ce8a5907e20c2c1ef41058f4a0412020c041142a237a020c04111a220dc46e85490c1222343df83788083236c19b817f05e20e7446888db0c1204ac1f8833f0b9a1d5c15e88df0afa16fc0cb85fd02aa1054020429f91be0dfc50a40598282075402c417f91be05fc2028a1482ff237c46b88dd035605fc1bf88da82ff237c46b88dd035605fc14f41ab91c2227c0c8417f82fe0dfc46d417f91a21524304839d0136237444688d711be236c15e8225106e1f7c0d5817f11ae18242a489ef0fdd05fe2df810514261c744da8127133e0b24415817e853f233c46b862111a218242fe42918c1217ea0d5c1ab12a5001610c8004836f233c3d48331070613dc08e81b6821b22e410f405f91ae04ac086405391ae0fc44f18053048a017c02e82910d3109163ad8205057109065fe8be905a2236a111c5b30b6a19ca109c7df0f4a1c541ed844d0fde16cc2da8800832f0fc409588d10a9218241ce88bd15520b1403f8197033e0674111842c832f06ec551841911b905562e285c305e20e74265866912ea2372059c8dd1872310c1ac404191a2182401484c709a613542a488df016621ec39585fd0ea222642e08837048615fc3ef84eb00820e1431640b391a20e7417883f102560cfc26585490c12104c41b876d126e15fc3ef85fd0166065c02082451576114c10985c10aae158c1208155053e13aa20ac8d109a218242fd4413825612b423e8ab0821f067408742d18a22163c1684383919e13441c1440f91ae2ccc3358b16881300740f043f389861c8a084c8d7033a13dc08443ef95ce28a41b28b49169606a450785f1147d0fa602689e303ba0d7a1f3cbfd14c2233c51585230a5218ba1e9cbfd14c2233c6028ae5145614a435b43cf999a13ec65e8d1b1872313c00d43cb8dce1bac33488e483b710041f781da8777))) (q (ReplayFast.packedGroup 6 0x19ac599820d14c2195c63d8005197a2c740d089d50d562fc413f8c050e6a24ec61c80a118ba31cc4a788f3016a33b43808cc1126a31bc62c80b3188502d615e8369013608942df871d046d02ce5af852281272fa446788db06d22ff45308ad1019e083452586b311a22ccc46e809316be26745738bf1180a09ec666800509f632f463d88db0f562fa45308b25019e2a3c56688cf041a1acc207861b06d22ff44db8b5f133a2fc413f88df0cae012c39b893b0e96235c573840519da19ac5998b1d0482311462f8c73129e23cc66a8ce50c6a0f942138a1b0c3220fc660893518de313c62c4093800a233c46d808519da313c27d8ccd17d20da45fe8a61164a2b440678a8f159a083452586b3081e26dc3d5861b16662cf453d88d111ae19ac46f88dd0cae31ec65e8b1d0342024c4ea86fb0d5628fc5f88a5101b2301439a8c5d145624ec639874b129e23cc66a8ce50c6a0f9421c8a1b0c3220fc660893518de316461c8c42815b253c62188f318b233546378ce5126a18d466083e5107e20a2049cd1b000a2fa45fe89b70f56186c46b866b1666237c32b8c7b163a06844ea86ab17e209fc60287f3146a2d7c12a4089813600d40e84085866e16fa038ca61164a033c54788cf041a292c35989c3146e29ec04d8c7b1a36009461c8b1d066e1ad4676894d0401010e02187e680470e8c0114053943e010e57386ca800f235c45380068083236c09282ed0571001646e88df07b2010c002402f885628ba010c60915110016029822911be2854020802f00d6001401080530d1e214446f8a15005e1efc22888dd00e2127451e8a3105ba2a9c1ca81d280e3237401088db0082233c01a802f11be142c3df803d00a608a450a8a6b108a0bb41888a2d0eda0bfc1cf406b91b60494176809e80a700140108851130500be01088df11ae026446e802f093a160c46b88df0042188404c864d090a0d7a017c8dd0042235c04c88df142a233c04d8033000a00bc010403f91f6255a019c2290cce16542c18105134100be42889828043237401088df07b2010a012c2bd07020aac52783c28043236c01080250082001446f8a15007a086c1dd8033005e1ff426883e9046205543b6812b07e20af41d1835f03ba278c01f88df142a0104010803d004a0eec019802f09a20d7c31081dd11ba127409582bd12ae0b745538052807f260c01f82f9157a06dc2e6403f8746260c41083950caa092c0db825b068100ce46f8041142a0554092809e806301c43ca80bb00c606d2017c8df0082008415e803d0436009450a802f12860ac41d1803104b21c7a018c2e1099500be46f8a1500820af412487b4804b237c46b802f004a1ea4018809b054e00cc1c1403191ae00bc020802509a20db431088df094200843d480050ba20fe4284402591ae28ec46f8005142a00944a1802104360af415888d7005e237424e81530b32010401e85d304ba0e5412540258042237c46e88d700660444012402f800a237446f88d7004228544678369037e1c542ff81e50db2214c42683ec804b237c46e8a15008208c41ec8025137e233c10d82bd008208c446f8a150c42043c16689990945009646b815502fa2732010c8db11ba02cc46f8005093a010401e802112fa1a3c2c18a310656268c1ca8aa70636059a010c7ab11be001450a88dd015a02cc24e8be900822d7c52586f9031e2b9c5778a2f151e02d44448a370c362ff44db8983057a2cd40188a5f02560fc432b8b1d164e2cf40808bf1180a09fc0c2804b0e6e030c01080a3054e1e34151835f18f623940ee8109013e00bc06240218186237446f800501662c2450a80ad008200f415e812b07e22234010803f16420f1c5828aa70b9a0cfc1ca85d1020e01ac0b38089010a09c4162813d004900fe58e8c7b11be001446e86570f5602b40598be900822d7c52586f9031e2b9c5778a2f151e02d44448a370c362ff44db803114be2cd45938b3d02022fc413f8c05030a012c39b80c4805f024c16c4025807e01e41254021800a237446f80b3130621344298b09142a02b4020803d057a02d4018812b07e21c540df82a509a20d7c0ee861f094a107c01083c5005e2a5c077824b010600940db86c90681008646e8005037e237c0598983109a214c50a8041015a13441af861f083e04ac0ee8715161200f415e80b507e2239419f866909ea020c0d881230bf61e5416280210b21031668d8be9166a063c6768c4f18ba0d64622888b15a6062a061c8df142a237405680b3093a010405a812b07e2030c051835f03ba042404f807905d9030e00288dd11be02cc4c1884d10a62c2450a80ad008200f415e812b07e222340618b210f8e1c643998891160a2a9c5448395020e01ac30380ef0eb209c409f813d03a2129c29b40c38066237c46e86570f56001450a80ad016612745f4804116be292c37c818f15ce2bbc5178a8f016a222451b861b0062260c584803d057a04ac1f88ced030e13441af81dd021201e417084d111be1c543d7812b07e20f2c061813f018a0604037858c818b13442fd40c391ca19a41d3876d0c8e024c035824f0ced02d646f800507b2127444681531476275c55385990a8614e42e985bd1582236c15e81070b4d00c646d88dd11be00141ec8a15008202b4059849d0186075404d812b07e20af401e80b5018a250c01882290d16) (q (ReplayFast.packedGroup 6 0x233c46d80850c12237446f8ab70e42014a049cd1b16be0042038c2c70092036a008ca3709f633345fe8cbd045a0044100405390fa1c64247890f0976224c0ae82430b06139440f85e70bca1a7c429841e8087298456880cf163a2c9c5928a8f102a004c1f8800505c204ac27d8ccd11a2182446781d511b60da45fe87ab17d2083446f88dd0cae31ec65e8a4b14f61ad41bb861b136e010c2028ced16be058c5f8827f00a6004c467820d163a298456880cf164e292c35a88d114f6010c5af8163080a2c94547881506ee001427d8ccd0f56237463d8cbd11be18a40f285c30c4616dc2e28c390c120f6c29f8ced0cae313c00d8d1b0e3225c44b984870ed21d9439c85830fb61a0c48b88ec80a72cd419483d3189e012c39a8c5d127631cc3a5894f11e6335467284cd0c6a346c1f283b7079a109c44784f71436108c16d8619107e330449a8c6f18b231145078ae70c55010e5f488cf11b60da44688a61164a2b440678a8f163a20545938a7b041a292c35a83770f56186c009800509f6333446f88dd0cae31ec65e8085189e33b461c85150e6a24ec3a5804311b61eac5f488d114c22c9456880cf151e2c7440a8b2714f6233c1068a4b0d6a0ddc002801311be237432b81a116be014a021cb5f166a23445308b2515a2033c5478815164e0ddc27d8ccd17fa2fa446d8cbd02c603845f88c5d07a6010a029c4fb199a32f463d88cf189e186c61c85150e6a24ec3a5808519da2b4453d88d106d22ff403881630df62fc40508a3f180a3174515804398e602b2009c8dd11be02d42858d1b11ae229c46d88cf01262d7c0c7866b16660da45fe87ab17d22984592865718f6001465e8b1d013a2b3451b861b136e031c2028ced0186182c24780c515a60e5c0218053133a11145f8821f04fe012c39b893b1872310c62f8697141e066c00984170531030e0028cbd18f6236c3d58be9119e2d7c5308b25163a02745668a370c360da45fe89b714962c545038b27133a2fc413f88df11ba195c05a80c300961cdc49d80c7080a33b42858d1b1872310c62f8c73129e23cc3808cc1126a31bc6278c58818f001465e8c7b119e236c62788df11ba195c3d58be901262d7c5308b25163a02745668a370c360da405a80c71872145439a893b091e182c2858d1b11ae2ff4170837f19da033400282e1016a086446b88dd11be241c46788db06d2199c42880930726026c1b780330dc602e43c484250d5e0ee421f81f9117e032a066c397019a267458e8b26819b2fc40508c0518ba31cc4a788f30e02330449a8c6f18b2310c5158417056e029a065c39b06b5031e46788db189e2fa41b48bfd01262d7c5308b25013a2b3451b89b70f56186c46e88df016a142c68d865718f6001465e8a4b162a281c593899d17e209fc39a893b0186012c62e8c73129e23cc61c8c4318b231bc49a8cc108d60dfc67640c394c22c9458a8a07164e26745f88c051666148c5738370816b235c46e88df016a182c46d809306fe33b40028b5f0f562984592865718f62c7404e8acd146e2b9c5778a07164e26741e788c90fb21f5c17540b597d2233c46d836917fa024c5af8a61164a292c58a8a07151e2b3451b89b70f56186c1bf8ced000a13ec66688d70cd62ccc10688df11ba195c63d8cbd163a2c9c4ce8bf104fe30e40618c39119e236c1b48bfd17d2024c5af8a61164a2c545038b1d164e26745f88c050f562a3c5668a370c3626dc13f837f19da001427d8ccd11ae2ccc15e809b041a237c46e865718f632f457386b1042a012c39b893b0e960f3c621887d18be1264639894f11e6335462780b481870284569873707a624ec621874b18be31cc4a788f319aa339431a83e5084e286c30c883f198224d451481d6816b2c745af866b11be195c0d08a3f15ce28ac1b88c43088a31645078c6f0da624d40f1409391ae234404980c3018a2fa446788db06d22ff45308b2515a2033c5478acd163a2c9c20789b70f56186c46b88dd11a2068446f80c301360dbc01988a70cce214404980b31a36195c63d8005197a086405a8c390dc6313c676851501721cd4212893b0e3a21a451f864b18ba31cc4a788f30e02330449a8c6f18b2310c5158c0517e22d7c4ce40c5880a0c3a061c00509f60b8466688dd119e236c1b488d711a2024c0598d1b091e29845928ad1019e2a3c566860916662ff43d58be911be195c63d8cbd163a0684593840f0c3626dc0538a51018a10146768b5f15ce26743658bf104aa012c39b893b0e96030c26640c597d2233c46d836917fa29845928ad1019e2a3c5668b1d164e103c4db87ab0c36001446e88d711a21824049848f05c206840538a510166346c46f865718f602146278ced043a1fca061cce5189e25aa053c19b002621bc3f7866f06a6029a059c8df120e18244648945047a00740f0409394c22c9456880cf151e2b3446888d70cd62ccc46788db06d22ff43d58be9041a237c46e865718f6001465e8a4b0d66103c30d89b70126142c68d80b3080a2d7c4ce8ae717e209fc602827b00961cdc49d80c3163a0902061cced11be195c63d8005197a311462f8c73129e23cc62783328167024c46788d114c22c9456880cf151e2b341068a4b0d66103c5998b3d14f6233c46d8c4f11be235c46e809b06d20dbc019850b1a36229c333885117d22ff44db87ab0c36) (ReplayFast.packedGroup 6 0x3a407582ae8037234400d804d004e2372026c01b0022003c46e8047873a0b7c46886090256233c0ea809b11c2237c0c8871910fa282c30b85ad13e2190c0548819028e19a41a9847700660bf400180150092020c06d80b909de23bc241403392b61d0c05c8a6c8063238446f87190061006e5308b2500262b44067870511a22cd4467820d0022003c4708d19000a237c5af84bb146e2c2c46e8c390e32282c449801b0cae31ec62782388063237c0c88a550c2e008a00dca6115a2033c4688a4b14f60aea009c00f11be216446e401191be003c46b885911b9003e019800f0026004446d88d1015e0e4c035812515922a9c0e940118042004a007c03302560b841f8879f002600441a18155157a0d3c00d88d1039604941248231001e027c3b6807d00461d6402680370062100407e806d04ea073c4f140318eda234409283f105c212ac1818309154e059200dc60100250046008801b0042004a00dc8d10066236c092807900d5004646d80330062234409280110802250c1fe801b02560fc417082bd007a0e4c03c82b114660bb438f86550266042c16a82d70416081c2b4830d06020d32018c0210025004600888da804b23441f882e1028e194c11a823306a2050a008c01b189e00cc09583f111be237432b8c7b000a0af43d58c3917d200944688ad3024a0dfc01e839311422c745af808900f207446768a5f0556204432a813f019e011c0b58011058a346c1e884f705de00c2008c09d166a22245938b3d0021009630080128037237c46e8013004a020400288e715ae0e5c547811510c618ec5af8a370896346c2028ced189e13ec666865718f632f461c85470035009646d866b11be004c3d78bfd189e001427d82e1199a00cc46e865718f632f415e87ab18722fa4029818f024a00f41c9837f16be29fc4738081011201e46768a4b10c6346c0128a5f0caa2c7438e809d133e0cbc2158a2f102a2c9c51b8407040226bc35a8ad30c120684038405397d200140198c3911be004c5fe8c4f09f60b8466688dd0cae31ec65e88d115a218240298d1b004a2c740d0833719da01c4450809d10c619ac5af8a7f080e292c0b9403391ae004c01989c711b900ce01988da810303ec4644033800a021458e8ad3189e02041bf8ced0f5613ec66688d711be2374009849d0cae31ec65e8153128a346c61c8032810b004c56b88d68103004c4688ad711ad00ce450809d159a00cc46b40538c12126c464403396be29fc51b8a4b003605a4485401391ba001446f88cf0136236c15e801303aa00cc092803d072600d4535808900f219542008041056204140cf808100fa0b1c00a82c5023e045c0298667010a237c45389750b8618a42fe890f039a074a042c1b9035e022c1d783bd0641014e08f82e107e206ec2b5879f0379010e46780e700920b4a019c8db0f562fa45308b2515a2033c5478b1d102a014c5af8a370c36101467688dd11be010c2858d1b119e0da433388d10c12004c0ea82bd0136195c63d8005197a0b841f8812b010a0b84467836917fa298459280cf151e2c7440a8b5f146e26dc3d5861b080a33b4593850b1a36182404d820d0cae31ec65e81a10c5203141b78091149629ec0198ae70d6a058c55f8bf10ade30e413f8c05134e2bec39b83e7107a24ec6218c5f0d2e01c45074085989e30e428a87351276024c525848f062a130c2628559106a21140b781050a7e1de44a883db0ff212544ba8083002a06c42b381c509b101c6053848d147d014e467801311b60da4021885111ba237c28588d10c12026c17083f1010a009402980710432021c141871d02560fc41708667119e075446d82bd01360ee4527876d020a013c43686e502c21df42ce876b084602b2043c4730c12123c4a8808680e3298456880cf163a014c00988db11ba237c021850b119e001461c808519da313c68d836911a21eac5f4820d0cae31ec65e8a4b14f608ec30d85150e6a24ec5af8070815b12cc04181b08127298459280cf151e205451b872d00e329840678b27166a2cf45fe8be911b632f4070816318ba2fc463983d30669014e46f88dd0026236c021850b119e026c012871d000a30e40428ced07e20b846278a6115a2033c58e8b27164a2a3c40a8d1b06d2199c42888d10c122ff43d582bd17d2083432b8c7b197a19ac0d088a706de219451f80330e62088410882370a2a1eb43d18a4f0e6a11cc49d8b5f146e26dc3258c5d18e6253c4798701198224d46378c59188628ac6028bf1135e1ad4525848f0432241c2d486fd1375010e00983f105c204ac3cf84fb199a2984592886315a2033c547863b11a2182446788db06d21eac5f488df11ba195c58e8815164e010c049840507fa10046768b5f00a6250c24783f105c2182446f862901662ca42e185c50122125429f83d70e1a06740cf8661150e25d2029cb35167a313c61c80711a362adc390805280e328dc5fe88cf013631ec0028cbd003626bc2b289c10a2e13b4457807102d9024e0218a6115a2033c58e8b27164a2a3c40a8013000a234446788db06d21eac5f488df11ba195c63d8085189e33b461c8093000a233c46d8c39010a33b462788dd0086123c5308ad1019e2c7459384fb05c233345928a8f11a218241b48bfd17d2218c46f865718f632f433581a10166029c68d8b5f080d024e59a8b3d0126)))) (q (q (ReplayFast.packedGroup 6 0x237c46e800d0842292c35b86ab0e4a1c5404d803f14aa13ec666818f19da195c65e82bd009a012401784951872126428a80a112da1cdc5f48bf1180a2d7c51584451886283c17286dd089227ec3a5868719ca18d41f28427143a022c41f404d94c22c9400d8ad3019e2a3c5668005163a2c9c2078b33167a235c33588cf041a237c46e800d0842292c35b86ab17fa27d43d5872511f613ec666803f19da195c65e8be917e2301413f804d16be0f4c61c8a3518861cdc17284490e9602144a280a7084e024431a8ce50d0e27ec6278c5881572d7c291408b99822b9c22780cc810b1354497404d800a06b415e88cf006a072c00688df11ba1c5404d8421007a295404580e7005e0f840268085000a072c00688df11ba1c5404d842114aa00bc1f080aa8117102c1c780bb0536016c44e808a8157001417e82bd007a0e4c46e84a502420b1408681cd0b2219ec05588ae821b00f41c982fd058a0f040fb89d30922041c0ab814c8157063413c401b91b60034304801b007e237446f871514aa042c06988cf0746015400282cb015500be1c985aa803700fc467802f024a04ac06e802f0036236a06ec8db035a04ca017c005007e1eac5f4800d119e182446b88dd11be23ec2fd84d5128a2984592818f041a1084525802f151e2b345998bfd09f633346768657197a2d7c2018a37133a2b9c62780d1136e2fc4282827f0e6a2c740368c3904aa028406e410b83ba17f2055c393119e1294055840b02420f0423a40e18d2a1a4c47d8940807f234400688df01da1e9446e88df11a2042c070803f001a1c5446781d514e6020c259840d04a62c3c4c2839502ee0b14183810d0905037662187f718b2112406e410d91f22b1c2198558807f235c468800d0216237c46e836f007e261441882210c12034c46780e100aa0b2c5558083021a1dec2fd410d86de229c38a84b50d0223a43ba82fb0ca1042e070800d11be237438a8a550216243455e82c50057233c04d802a8217234446780e105960034345891711be1e9430488d701a60e8c46e871514aa233c02a8a631556039c041802305fa185c33986810cd21b643b28345104604b42e5883b15ee0ea2070c00d01c2234456384ba821318242fd41018e2a07942fe86230b8617141f540ff95a22d7c07e8ae7021903866278c390202236c3d588d115a2237c46e800d084229ec5308b25019e2a3c467820d1496003c4e1801b132a034428a86570e6a2cd459e80050f4a1a2c38a8a55020a0af45f483f1025613ec666809b17fa18246768cbd16be058c0708bf10fee11243a5810910fa03fc4ae89cf0b5a173419f866906a60bf423b801500721c0c08580bc821313ec0538b1d084e0854084410b892208fa084c0911886153200dc00d11be1e9434588dd0e2a295408282bd119e026c00d8495093201b400982c88037237400688df11f60fc4002871514aa182408484d5128a0f5c0d380150bfa0bf400d85b70642257c52941098c1217ea082c3f100060bf42e68569102619a4376410191ba003446f88d711f6040426a8945187229845928ad1019e2a3c467820d0842292c00789c30166103c22580d10a2a001427d8ccd17fa33b432b8cbd189e1cd4057ca61164a2b440678a8f1386103c5f489b716662d7c4ce891315ce2fc43fb8c05089209ec057410191a218242fd40dd8e9627ec3e640af8e96310c0538c59084e27ec06e40a98892310c3a58c59015e27ec05440ff91c612ec26983c881fb2d7c13b40ef90c22c02061c091087102d605a8c591276030c077401b8c12170c2db85c5003618e429f88e881f7033c430802e81df1d2c4a787cc81db1dfc3cb408d8e6a1fdc49d808c81d7031c3e640dd8f9e024206cc4fb018d031666080c481a32fa430d40a98d0e109c672863501510336637825e81970fec3a640c791e61d32062c8f319ad030e62f8c74816b31743a040b390c618ea057cd190de502a668c86f4814f346c37940939a361bda048cd1b0de9022e46588d0811317640544033921200ca043c3490585008601088d8810b1004132408184d2236a03ec21b04cd01c626285e280db068446a406b8bde2332029c00f0d69006e39488de802706944f740118d1e197a007c1690d65003646f800f11c2003428588dc801b004400983a3001a003c47088df0c02234446e81910e32282c52a85ad08ce1d8413189e28027003c47088dd11be1c642648a0b002600143d58a4b0df2004400688dd001e238446f87190992282c52a81910c2e1f5c02981ab0cae346463d8b5f0c020e5c5698a8f11122b9c3278a37003630e4627823880a7237c24e8583103623c43348a4280371804346400d801e238446f800d0a162372006c011119e075404d812b0036003401589930eee0e8c539823105fa0b8c1a3820303462a12006c01b119e004400788e111be014c00a863302ea020c03588dd0e321324006860b07e6296c20489ba801b233c008801b00a6237461c8a4b00b22d7c006406b8502236a029c0110256233c0ea809b001e238446f805305be0e7446e81910e3221f430b85ad015227c4321866900662a6a029c00f11c2237c46e87191416132400988dd149630e45af800c8027182c3eb82ea801b1eac5308b2500262c540068705146e003c46f86570036063c68c8c7b000a014c1468c4f0471014e5738504809b) (q (ReplayFast.packedGroup 6 0x5041c4816b058a259a012c02b119e026c34581d50cce214401987a50e2a009c47f86ed11b60e1c3ab8225057a00942ce808113fa13ca015c8d100e623fc3388057006d00960ea8307023e08dc3818617035e06c403a876d00ee07d418e4021801e237c006859b000e00844688389080a10745084021801e237c46b88a7000e003446e8715004e038447f86710f4a07a40368746801f003c46888cf000e008402c812b03aa0e7446e800d11be1c5452a809b00561014012402b91c212e440e819110fa20bc2d6881b01122a6c33480328043237400688df11ae216400788d1000e0e7438a8a550676236a007c60911ba003446f8715119e001c00783890042001c00688dd073a237c38a8a5510b20cec46d402191ae17ec47184d314b60494202805f0ea61072007c8cf001a237c00388dd004e1c5404d8421073a2954007801b11ae011c09583f10b9a006419f88db06a611dc02f8007080a235c1f8812b0c122374006832d0eae0cdc15e8a91100a0004474853f12a20f6c24880bd00720bf43e080688037236c46e800d11be23ec003871514aa009c42c801909aa251420287a50c120cb419b82bd0bfa00ac30b803111f6216430486170766008426a868b0f4a1c544748661044601b41ed82110232206c00d403187aa125401088e9000219845488223050a0292015c7a50e2a267c47d84d5128a1a2c04d860907ba1254036802109320b2447486610a4e088c37685a910361cf40a240298c4602da010c53f0c12084c1ed88190b621de200dc37b02890066014832d11b5001e46e800d11be001c38a84c10042006409588dd001a237c38a8a55000e236c00d81ad007a0e4c15e84d10ec22a9c0b38113022e027c33c81d30b3e0a94150886b10b2288402d805d105e06ba010c021000d006e468800d000e13444b04019801a001c268885511ad005e39a87f7002b24ec4a78012800f001c467801501ca003404d81590596077406f87c500c6003c46880bb057a236a007c6090215001e00788cf001a237c46e87150136108400a80e5000e01fc0ea851b01be013c14d8297053a0a3c03d80bb14aa04ac51088b100de21640204007801e233c006868b11be237438a87a501360054072801711ae0064338866710a223d447f88a700ae1bb4169800711b6077415b85ea8033001400788dd11be235c42c81cb119e003438a809b084200540728a5511b606b415e83930ba200d403d80bb03920ae40318113024e1abc06f82c7059e2b6c4dc83b30f3d004e65e8ccd09f603aa007c00d11a2003c5638108801f003446888dd001e237c38a837311c1003e46e800d11be1c5452a88d10d16245c30488cf0f4a026c00a80e5060a003c03f81d502560fc428d8057009e0f2c00c88d10c121e94009806d059207b410485811076040200cc955036200042fd81c514e223a2007c8dd000a003446f8a61164a233c1068421149603ec5478ad1001e270c0598bfd002a32f4207844b01a22fa44db88cf11ae2fa44688019002627cc62788fb166613ec666820d0842292c5308ad1001e2ff4676865701fa03fc5f8804b04fe1cdc61c88d711a2195c4718945015d005600688df11ba1c5400a885901ee235c00d802b0061006e46e88df002a003438a88cf097223843eb84c911d21e94345809b0f0222ac00d80e70c1e19fa00dc00d11ba237c00a84b911c21f5c38a84c911d2236c00d803d10b2298459288cf041a108452580fb0e0a1eac34587a50f0222ac5f4809b17fa001417c81910c2e03dc46b812b09f6333459a8ced0cae32f417e83470ad2204c3348b1d0dda2c9c4a38c39167a278462780d10a2a1cd4022800d11ba12e447087d711be1c5426488e910fa29bc01f83a4808b2b4c35b86ab17e2028460287f7015602a201fc1070af1006e46e800d11be1c5400a84b911c21f5c26488e90522234200ac01b11be003446e803f002a0114467809b01aa264c1188040808b233c38a86710d16015c04d88ff006f236c01e83930cce1e9409288cf00f200d453581ad057a089c3b6824b053a1df456e88088037233c01f80150036003446d8253072600f410d8177058a045c01b877f01da0cf201bc03f002a233c00d88db000a094c1c9821b02ee0b1415e803d049609b41358a0d03f2235c0228117119e0b2c118809b03960154205811b01d214642008363137200dc190404591ba003446f88fb010a1564043898f104215cc085403790a22a0a00dc8df11ae229c00688dd0e2a19c43d2868b0cce214447a805711fe1d8c37688db0efa001e46f800d11ba236c01e83930e2a235c45387a50cce1d8c04d82bd0e3e1a1414d81f9000e22fc40188e901ae0d7a00ac03f119e003446f88dd0e2a295402681d502560fc400a83a302aa243455e80b1012e22744514015800a003446f804d11ba1c5452a868b119e026c210812b007e049400d80dd07e204ac3cf88cf008a00dc31980e7002a216c0d38297053a0b1c167828f04e629344dc404583961e9408283f102561e7c46781d50e2a0bf42e6856910260e8433485270dc6120c02b8307058a02fc160804507c222bc06d838f07ea0a5c0d383c2809b236c002803f11ba003446f871514aa233c026826f004600bc1d783b1101901365fe8a61164a006c56980cf151e2b340028b1d164e103c3d58b33167a235c33588cf041a) (ReplayFast.packedGroup 6 0x1be458e809d0042205400088d50cd62c9c468818f15a6193c2a089e10082112c12687250a2a2334305806711b60dfc6768c7b11ba123c66689630b52177c09d8615107a2fcc4d38c4f0119004646e890711aa182c24780c100ba0f64446887f0e920e6c2c180630585003e0f581fa801b237c46e800111b2002646688d5113e21f4586848f0c16258c48388c10b52251444980110c0a120c2d989728003000446c40038a5611ea000c8df11aa233446e802300ce234c02f88d70012067446d88cd003e2374210886b18f6292437c8b1d013a2d7c247860b166a30e4170800d001e00042028943076a33b40188ad102d222245858b2715fa2cf4068851515ce193c0b180a10029000603388d7003e234c004805f033a236c46688dd084221ac170800d001e13ec65e8c7b14921be458e809d16be195c59a8c39199a313c0008ad102d222245858b2715fa2cf406885150006288419b8ced011a02844fc89c117d200f2001cc3911ae019c0048b5f14921be446e88d3033a0004568816916162c7404e888915fa034428a8b35164e2cf446d8c4f09f6017c4358c7b119a123c30581d50256195c1f88ccd0b522544064804500ce0b841f888dd11b623340a3833705fa0acc00188ab004a085a022cced011a02840b18ae70c9d00c617088d703aa04ac1f88133072607d412b896f13a60c7c06482fd029e056c55c402580d611c2000c06705c2017c46d886b119a123c30588d7025604cc535800114420acc4a885f911560e6c2ba88c4801f233446e8421091e182c1e6871910fa0f4448783ad0e42057415989b3003a160c45580b9091609841e5400d80ce0b84469805f11ae00240ce88db119a2374435848f0c16075409583f111a204cc535839303ea07c412b896f13a6032417e8759101d002646688dd091e182c004888d001e233403388d707e2234c0ea888f11ba2a5c04183f3001204ac27b848f0c16017c46d837f006a1d6c06085830019003e46885490b4900364c18b0902ea0032004c8cd11ba108463d88d711a607540338a970106313c447848f0c1604ac32b83f1166a30e452486f9197a0b843cf804915ce008401880450092019c17088cd11ba123c30588db0e3221f42d281190a7e00241db870d0fae198442288868013233446e88d711a607540338a9701060fcc024860b10fa123c2d2853f0b06034c5738cbd0842017c004806711b623341bf86af14d615d42bb882110d6224c0bc400995a22fa44698a490df20084018800b0e26193c03388d703aa223c466860b11ba21f424785a502321c6409583f105c21e7c27d8c7b152e020c62784f7003e2ff432b8c39199a236c55b81c30be2070416d8009033226dc068864b14a21fdc4a7800f00b22fc46028a2b188631640128ced029208940ec82f30956280c4dc404587ae2c7424a813107c62c9c4a88b3d008a10042028b5f01f233b451b8b0b01a2145439a893b0026253c3fb80a1030626bc5308b4b097a11c40074045966a234c52486f915ce008446b8b1d164e2cf403382e10062002c27d8c7b189e237432b8c39199a236c1e1833714d633b4568864f132a112c0688515011a02845af8162801f1ebc022800f0bd9012603382e1119a237446b88d302560fc40ea84f7091e182c02f88db11a200d43578a6b07260ae443581f503e215b4162804904ae1292011c48f0c160f64286401597fa2cd461c88dd002a2c74032401f919a019c46b83f111b6086c16588d3074604ac0ea815500aa076c02888d502f60b843cf801f0b9a06741a7838b0cfa0ab401181950e1d014603988d111a6235c1d1806703b605540ea805f0596233430883fd05c2173400f819d11160fdc0288074803f019c1d188d705c217341a7812b07e21e7c48681d500aa05ec0ed88db043606cc27b845d011e11b400f870f0e3d01d64f68a6280e71ff446b406f91ba2544238893280cf019c46a406994ee247c1c884dd0205019e47088cd11b2182c46f88dd0e32282c44985fa80cb2fa41938c42804704ac02a802300ca038a017c91f005d018e21882c880531eb401440539596014a02ec88d12c5014e30a805280b72b2c2c7861480b3298459a8a490c9e2c7450f88d7119a0e342fa404f91ba107c0274057989e0232027c8850d3d00be1c8802e809b0b0c2c18658809720ec2e9404781720b2c1084045919a12fc3088480808718442fd403f99ba337c1b080f106ce03cc01f4041813a02ca01fc0f511d500f65fe8a37136e028432589af035221ba01cc1f900cd00de10f8c4280672ff410f8a2b0a5220f2018caa5111100ae0908353069500963438ce50c6a1cdc49c893b1982032c668827c802b13ec65e8ccd016a314432b873705ca0052010c0ef02d1006e6768634803318fc04980c2801f237c3b384fc801b04ac1f885cd067e0472003cbe9064d001646e88df000a127400687a909a2001c38a8019001a001c00284d1001d006625c81ab05f2235c07b819111b6185c1c38225057a23c4334868b14b6206c22d8134801f0b9c00c4005800e008446f88dd001e0014006859b119e026c0ea87150d16199c4288033004a233c04d800d0d1600840ea800f11be199c4288033000e237438a88a7008600ac00788df119e026c006868b0042075433388510066166c00388dd0e2a009c47f867100ae00dc00d402b91a2))) (q (ReplayFast.packedGroup 6 0x5c000853b05ba235c46f8b5f1152313c46981d50f1205644688ad117d22b9c00a801f91a22374247888d004a25dc0f5848880332b7c46640178002236400b87d302be05ba00bc70d1199005646f88dd0cae30e452486f9002e13e400a8705146e186c5568c7b197a24ec32788db0cda2cd446b80010a1600cc00c807d0325006e46e87670c6d005e58e804080172364466860b1512233a003cb3511be236400088dd0a16195c61c8b5f18f623343058a490df22ff4428803911a62b9c00a800b0e0a28dc003801f098a04dc3478be914c20eac4c1801d197a01c44688ad3031e193c14680a1107205fc00d893b05ca253c00b8939189e316200fcb5f14921be457380150e0a28dc469803900022ff446f88d911ba142c32b8c3918f6233401184710a7600bc25f8a61008632f45f489b7003e01140108043197a30e446f88dd0cae2b9c5af803911a62364466802f0002008c285871d08e214ec46d801f091e182c16e891100610086568864f0066008200fc8cd097e298463d88d115a6063c627801e8087236446f88dd004611c443b88cc805f2b7c466402396be292437c8ae7002a1c1451b803911a600045fe88df11b223742858657187231ec4668043097e130c5308559004632f402388dd0086008c65e88d90002233426185590092313c46c800110a2209c47a853b16be292437c8ae7002a1c1451b8bfd17d226dc4698039031e233425f8a610016001c46b81d5166a237c46e850b0cae30e463d860b155a24ec00f8ad30aee1de409680450fee253c00b893918b200bc241804d11ae000446d8c1310de1afc56c83f10159013650b883903060e444a389f88093236400088cd098615640b7404791a22b440b7864f17d214ec01980a1004320e4627800b14921be400a8705146e001c0bf893b11b6007c3fb8acb129e21bc010402f966a235c52488cd03360c8c017404594921be400a8705146e2cd446b88db0142192c2948182803f002c52486f9002a1c1451b8007155a24ec5fe8be9136e2cd446b864f051a018441c801e80472364466802311bd010e46c88cd0c1617ea00fc01b003d00f64c889dc8073233456488ce806f026432682c280672cd446b8a49002a2334146805b030500be50b81831071009e42880268037236c524801b06d6285a001c0031199009e05c80471342160a00cca490c9e31ec466837d0fee253c00c893918b2285c115836507220c8c4a38445163a287a001c43d132207f400140258a920efa010c85d002d007e3fb8c59129e24e400bc0c501b2003400b842680372ff401b4019997a031406c800d0872005e04884fb0025000646a8001119e2a5446640158df20084469401399ca006a006cced014d00262ac804c800f112c068400191a6019c46688dd000200341928cbd11aa184c0038a490df22c7404e866b091e30e446f8c4f0cae101456b8ced11b22d7c492804314c200240368c7b15ce008440a8b270e1628dc0098a490df202745738021102a28dc3858b2711ba195c03382e11872236c4668393031e005c3588a77064600bc03484df0029005e65e8541135e1c940508515002d004e568864f00721c9428a87351276004c4a787f70141005624184950b41004646a848f0f36288a006cb1d14922b4c0b48b270df2027440a8067000e000446a866b1872237446688df189e195c2028ced11b22d7c04a8009084228dc5718c7b135e028439287f70a2a253c39a845f0046004a003c8df001a292437c8b1d013a233446e88d5000230e40338ccd0cae234c5738021102a2c9c00882870e2a31ec00a8325197a13ec17088d916be2c4c3858a3714c2009424a8a211666267462787250a2a1cd449d874b000e019c46688dd064a0b8457388db1492007c01786b0800f2b443278be906fa1fdc046894f19da1a1c0138ce517fa0064003812e804b236438d871711aa184c247872712a210dc23885830736247400e8374802b2374008871518f6019c58e88d314921be45738021164e027440a8657001a010400088d50cd630e466688db11a22b4c0c7837f0c9e150467689e108962d7c4d780a10e4a145400a888d197a13ec02b401591aa23340008b1314c22374008871711b2182c5af871515ce234c32b800d091e0054060839b0bf5004646e88cd0022108446c4011919a23740008011064a13ec65e8b1d11a6292437c8ae700422c9c04e88150cae003446a866b1872333446d8c7b004a2b4432788d916be2c4c036870b146e29845f4861b0a2a00e41be8bf10e6e24ec3a5803d19da009c5fe8c05189e1fdc4a7868719ca006441f8cc1127231646218a2b131a00ca01ecccd09f632f463d8c4f011900e652488cd135e014c189402580ce233446e800100220c941708ae70cae003446a88db14920e4c46c8b5f162601b4530801f0d620c8c30a802f090600e42b6401f94921be458e809d11a62b9c0108815146e1c2c03388db06fe33b40c78c7b119a237419284fb197a2c9c61c8ccd0a82093439285150142313c0464011919a2374008842111b1004652486f9163a02744698ae700422054020800111aa19ac59388d1031e2b4c327854113c2112c46e8657001a30e40338ccd11b6233463d837f19da23645af8b13049a29843928515002232f427d82e1002a1254017883d17e6269c627808c802b13ec65e8c391492) (q (ReplayFast.packedGroup 5 0x8944ff800f05661314305848f11be288410b897f00dd004e46e88df0006000420288e111360642008c00305ce002c46d800d044a0aa44da81fe801f233400688cf097e2362006c8d9119a182c2fd400b8f762332004c8d90006002420288db11a6237417389ca8013238400088df0a162372003c8e111be00043e883168007235446c8003119a131c30585fa8007237c000800311c2142c46e400391b2233400184c50c1617ea001c8db0012233446f800111ba236400389070016156400a88d106de11c44a0866501462c4c46782cb04360afc247801b00020dbc46c88df119a237448388a7091e182c014804b00da21a416482611322003c21e8003002e11ea004c8df0002233446c88dd000e241c00588d1128219941b784710ab2229c247860b10a200a42c18009117e012c2f2886900da084400687a30e7e1ffc2d4400d800221441648261132226ea005c8cd11b20054051800b000e2c4c46782cb11a60154305810b116a015416588db0436000417083a300fa0ce40a5802b13bd002e46c88df000e00a4000866710a2236c46988cd1626233c01a801511ba241c2ac848f0c16002c45587910f36003430e801d002200b44138ac30172004c372400d919a236430585fc8017000442888d911be001c00688db0726233446e89070ab2229c247860b103e160c2a9898f05c21fec08c83550642274c24a800a802f21442c185e5009e0a2c14486ee8023000442888cd11b20074311861d11be241c305849305ba2b544dd82930021005646688d90c1617ea009c2930bb9003646688dd120e000404c8583006d002e0fc89eb10ad001e00388d711be236400088dd0a16195c61c8b5f18f623343058a490df2002c16580170faa006425f80a314c200544a1840107fa17f40ee88d300aa298c0ac80d7189e00fc00f897f00422344568877902d22fa457387051616193c51b80330c360df455687f7129e091c006887711b9003665e80c7001a109c04880130d0e199c47a86d112ca1a9a00fc0150802002c1fe88d90032028c00388cd0c1612fc00b82cb18f62d7c46d821b0bfa07744698a6302b200fc02a8c4f01ae237415f8a61000214ec3ea88df0a16195c61c8a490df2007c46b899300aa250c46c88cd0596237446d821b057e123c3058001072600d44288295127a209c0f981f50ae200ec162896f07e2047c0e1854b076a06ca00fc8d115a2007c3bc816917d232f457387051616193c51b80330c360df455687f71276253c063800d084e024400986870cce23d436889650ce5008602a82cb11b607bc14a4015919a001c00582cb11ba236c10d88d90032028c15f84bf14c2) (ReplayFast.packedGroup 2 0x11aa234c000800511b1000646e800711b2234c46f80010012199c466860b0006004c17888db06fe234442888dd091e004405c800d0146089419b89ff007a1314261800f0016235c453894106de01b438b802680172334009800d0146237400188db0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800000090000004440000000000000000a0085000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800000090000004440000000000000000a0085000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800000090000004440000000000000000a0085000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 84, 86, 91, 101, 103, 170, 174, 178, 204, 207, 235, 250] 0x4000800000090000004440000000000000000a0085000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
