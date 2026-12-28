import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xbe57523a)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x1821041f821) (leaf 0x11762726c)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xecdd2254)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1546a1540)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x124898)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12fe584ae)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1015fb260)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x10117b) (leaf 0x2b3)) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x121812)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x124e42274)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf6de625a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1706d95b0)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xdfdb836e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13f6774ec)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10c611420)) (leaf 0x1be3446788f)) (.fork (leaf 0x15226444885) (leaf 0x11a884))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 4 1 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 36 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 23 2 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(bitC h 60 0 0 (by decide)),(start h 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 20 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 26 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xc4581300)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xce12423807) (leaf 0x11e635270)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xf1ddc3b6)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1e21c437869) (leaf 0x1626bd296)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xdb5af35c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x134e624c2)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1328b4)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1c2364688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xd259d338)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe218428811) (leaf 0x12a64d498)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xfbdf025c)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x1548f8)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xe5dc4386)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x14585a)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13583a)) (leaf 0x1ae35469853)) (.fork (leaf 0x15a2744888d) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 5 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 18 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 12 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 9 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 34 7 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 15 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x11e88c)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x11ae2e26e)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xefdd8256)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x15b6af55c)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xd95ab248)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x13e8cc)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x104e02262)) (leaf 0x1b2324638c5)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x19a31446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x122814)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x128649276)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xf8dea3d2)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x105177) (leaf 0x152874)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe25bd24e)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x145683286)) (leaf 0x2023c476871))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10e615428)) (leaf 0x1c2344668c9)) (.fork (leaf 0x15623c4688b) (leaf 0xb6d662ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 18 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 24 2 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 14 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 42 5 (by decide))⟩,(up h 120 [118, 128, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x120810)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12163b272)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1696cb29a)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xdd5b3364)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1408d0)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10a60d264)) (leaf 0x1da3346588d)) (.fork (leaf 0x3105209411822042804) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xd4da2246)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12d653278)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfddf425e)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1887092ac)) (leaf 0x16a2cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xe95cb252)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x15069928c)) (leaf 0x2023fc7d8ef))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x114621440)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1a625c4a893) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 52 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 10 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 35 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 22 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [25, 26, 89, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc057923a)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x13783e)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xee5d5254)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1576a754c)) (leaf 0x2023fc708c1)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd85a9248)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x130e5a4b2)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1035ff260)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x10a17b) (leaf 0x2bb)) (leaf 0x1d638c35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0xcdd94242)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x126645274)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xf7de83ce)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x173ee05be)) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe0dba372)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x14267d284)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x10d613424)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1922a448889) (leaf 0xb4d622c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 4 5 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 36 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 41 6 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 26 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xc6d8630a)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11fe38270)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xf3de0258)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x165ec4298)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xdc5b1360)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13766727e)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x10960b264)) (leaf 0x1b632c4584b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x2023fc708df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x123896)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12c651278)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xfcdf225c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1558fa)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe7dc8250)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x14d69328a)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11361f43c)) (leaf 0x1ae34c49853)) (.fork (leaf 0x13a2344280d) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 6 4 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 19 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 35 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 28 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xc357f2fc)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1388c0)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xf0dda3b2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x15eeb6294)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x12581a)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x133e604be)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x106605262)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1e23a4588a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xd159b244)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x12964b276)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xfadee25c)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x10c177) (leaf 0x153876)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xe45c124e)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xd219431825) (leaf 0x1448d8)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x110619268)) (leaf 0x1e2384688c9)) (.fork (leaf 0x13a23445885) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 5 4 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 18 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 9 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 14 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xca58d240)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12363f272)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xf5de4258)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x14f86e)) (leaf 0x1201c02803)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xdedb624c)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13be70280)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x133836)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x14e25c47887) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xd5da4246)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13d84a)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xffdf825e)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x18c7112ae)) (leaf 0xf21a42c849)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xeb5cf252)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x15369f28e)) (leaf 0x1fe3dc5f87f))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x115623444)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1a626c4b893) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 13 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 39 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 46 5 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xbf57723a)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11862926c)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xed5d3254)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x156ea6290)) (leaf 0x2023fc788e1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd7da8248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1306594b0)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1025fd260)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x10317b) (leaf 0x2b7)) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xccd92242)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba1342280d) (leaf 0x125643274)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xf75e73cc)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1736df2a0)) (leaf 0x5a09406805)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xe05b9370)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x1428d4)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x10ce12422)) (leaf 0x1be33c6388f)) (.fork (leaf 0x1922a444885) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 36 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 8 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xc5d84306)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x11f637270)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12c828)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x14c8e8)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xdbdb035e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13f8ce)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x108e0a264)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x2023c4708d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xd2d9e33a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x104151) (leaf 0x13c8c8)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xfc5f125c)) (leaf 0x20230458841)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x181efc2a8)) (leaf 0x16e25c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe6dc6250)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x14c69128a)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x112e1e26a)) (leaf 0x1aa34c49853)) (.fork (leaf 0x15a27446885) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 6 2 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 25 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 9 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 21 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 44 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 28 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xc257d23c)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x11be3026e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xf05d93b0)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x14a8e4)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xd9dac248)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf216424819) (leaf 0x13365f4bc)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x105603404)) (leaf 0x1d2364648c5)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xd0599244)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xe21842884f) (leaf 0x128e4a276)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x12e8ac)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x108177) (leaf 0x17a6ed2a4)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0xe35bf24e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x146685286)) (leaf 0x1e234458871))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10f617268)) (leaf 0x1e2384688cd)) (.fork (leaf 0x13623c45883) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 5 2 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 18 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 24 3 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 9 2 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(inc h 14 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 42 7 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 27 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0xc958b240)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12263d272)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf55e3258)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x16c6d129c)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x12689c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13ae6e280)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x10ae0e264)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x12e23c44887) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xd55a3246)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12de54278)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xfedf625e)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x15787e)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xea5cd252)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14785e)) (leaf 0x2023fc5f87f))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x114e22442)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1a625449883) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 7 2 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 53 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 39 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xc157b2f4)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x119e2c26e)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12b826)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x157ea854e)) (leaf 0x4004047f0fc1f03c060080)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xd8daa248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13165b4b4)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x131832)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x2bf)) (leaf 0x19231444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xced96242)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13b846)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xf85e93d0)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x176ee62a2)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12789e)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x143856)) (leaf 0x2023c4768e9))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x10de14426)) (leaf 0x1c2344678c9)) (.fork (leaf 0x15226444809) (leaf 0xb5d642c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 4 7 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 30 2 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 47 7 (by decide))⟩,(low h 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 36 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(start h 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xc7d8830e)) (leaf 0x1ae2644b887)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x139842)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xf45e1258)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x14d8ea)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdcdb2362)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13866927e)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x109e0c264)) (leaf 0x1a23346588d)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xd45a1246)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12ce52278)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x12f82e)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1857032aa)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1298a2)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1468dc)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x113e2043e)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 6 6 (by decide))⟩,(up h 75 [76, 67, 107] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 10 3 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 35 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xc3d802fe)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x102145) (leaf 0x11de34270)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xf15db3b4)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14b8e6)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xdadae24a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1346614c0)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x107607262)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1fe3ec5f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xd1d9c336)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xe218428849) (leaf 0x129e4c276)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x17def42a6)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xe55c3250)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x14968b288)) (leaf 0x1111f5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11161b268)) (leaf 0x1c234464851)) (.fork (leaf 0x19a2744688b) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 5 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 18 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 12 2 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 37 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 24 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 15 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 43 6 (by decide))⟩,(bitC h 57 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xcb58f240)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xa213425845) (leaf 0x13a8c4)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x16fed829e)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xdf5b724c)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13e6754e8)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x10be10266)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x15222443885) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd65a5246)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12f65727a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x130830)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x158880)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x12a8a4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x153ea053e)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x11662526c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a626c49883) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 7 6 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 13 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 40 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 26 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 10 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 46 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 29 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xbed7623a)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x18210418821) (leaf 0x117e2826c)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xecdd23a2)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x148860)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd75a7248)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x13065927a)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x101dfc260)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x102a03) (leaf 0x2b5)) (leaf 0x1fe37c3f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x121892)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x124e42482)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf75e725a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1508f0)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe05b924c)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x10aa13) (leaf 0x142854)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10ce12266)) (leaf 0x19e32c6388f)) (.fork (leaf 0x19226444885) (leaf 0xb3d60234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 4 2 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 17 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 11 2 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(start h 2 (by decide))⟩,(cycle h [47, 63, 111, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 33 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xc4d82302)) (leaf 0x13225c49887)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11ee36270)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xf25dd3b8)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x14c868)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xdbdb024a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13f84e)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x108609264)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1c2374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0xd2d9e244)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x13c848)) (leaf 0x2023846e8d1))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xfbdf03de)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1816fb2a8)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe65c5250)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1458da)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1358ba)) (leaf 0x1b635469853)) (.fork (leaf 0x19a2744888d) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 75 [76, 73, 67] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 18 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 25 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 9 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 21 5 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 15 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xc1d7c23c)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x11b62f26e)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xf05d9256)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x14a864)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xd95ab354)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x13365f27c)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x105603262)) (leaf 0x1d2344648c5)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1d232454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x122894)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xe214427849) (leaf 0x128649490)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xf95eb3d4)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1528f4)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe2dbe24e)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x145e84286)) (leaf 0x2023c468871))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x134838)) (leaf 0x1e2344668c9)) (.fork (leaf 0x19623c4688b) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 5 1 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 11 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 34 3 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 42 6 (by decide))⟩,(up h 120 [128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x120890)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x121e3c272)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xf4de23c2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x14e86c)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x12681c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13a66d280)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xd4da2342)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xba15429845) (leaf 0x12d6534a4)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfe5f525e)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x188f0a2ac)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xe9dcc252)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x150e9a28c)) (leaf 0x2023fc7d87f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x114e2226a)) (leaf 0x1b235469895)) (.fork (leaf 0x1a626c4a893) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 10 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 35 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 45 7 (by decide))⟩,(up h 127 [128, 125, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc0d7a2f2)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1378be)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xeedd63aa)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x157ea8290)) (leaf 0x2023c4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd85a9350)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x103e00260)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x2bd)) (leaf 0xf21d434865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xce595242)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x126e46274)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf85e925a)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x151872)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x12781e)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x142e7e284)) (leaf 0x1e23bc74871))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x10de14266)) (leaf 0x1c2344678cd)) (.fork (leaf 0x1922a44c889) (leaf 0xb55632c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 4 6 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 11 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(start h 6 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 41 7 (by decide))⟩,(up h 120 [119, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xc758730c)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11fe3846e)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xf3de03be)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x14d86a)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xdcdb224a)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x137e6827e)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x10960b414)) (leaf 0x1a2334658c5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x2023fc788ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xd3da0246)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12c6514a0)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xfcdf23e2)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x184f022aa)) (leaf 0x620b414825)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x129822)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14685c)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x113e2026a)) (leaf 0x1b634c49853)) (.fork (leaf 0x19a2b446885) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 6 5 (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 31 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 19 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 10 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 35 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xc3d8023c)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x11d633270)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xf15db256)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x10716f) (leaf 0x14b866)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12589a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13466127c)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x106e06262)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x17e2ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xd1d9c244)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12964b494)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xfadee3da)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1538f6)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1288a0)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x148e8a288)) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x110e1a268)) (leaf 0x1c234464891)) (.fork (leaf 0x15a2744688b) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 5 5 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 31 2 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 18 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 24 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 34 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 43 5 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xcad8e240)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x13a844)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xf5de43c6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14f8ee)) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xdedb636a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13be704de)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1338b6)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x18e25c47887) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd5da4346)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13d8ca)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1005f925e)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x18c711620)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x12a824)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x153ea028e)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x13683c)) (leaf 0x1ea35469895)) (.fork (leaf 0x1a62cc4b893) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 7 5 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 19 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 13 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 22 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xbfd7823a)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x118e2a26c)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xeddd4254)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1576a7290)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd7da834e)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x130e5a27a)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x102dfe260)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x104a07) (leaf 0x2b9)) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0xcd593242)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf7de825a)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x173ee02a0)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xe0dba24c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x141e7c284)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x10d613266)) (leaf 0x1de37c6788f)) (.fork (leaf 0x15222442809) (leaf 0xb45612c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 4 4 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 11 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 41 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0xc6585308)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x109147) (leaf 0x11f63746c)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xf35df258)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1656c3298)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xdc5b124a)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x136e6627e)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x108e0a412)) (leaf 0x1d63346584b)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1c237c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x123816)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12be50278)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xfc5f13e0)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x15587a)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe75c7250)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x14ce9228a)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11361f26a)) (leaf 0x1b635c69853)) (.fork (leaf 0x19a27446885) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(prev h 6 3 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 31 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 19 2 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 12 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 38 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 25 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 35 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 21 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc2d7e23c)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xca13422805) (leaf 0x11c63126e)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xf0dda256)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x15e6b5294)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xd9dac356)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x133e6027c)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x105e04262)) (leaf 0x1b232462889)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1622b4548a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xd0d9a244)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x128e4a492)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xfa5ed25c)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x10a177) (leaf 0x17aeee2a4)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0xe3dc024e)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xd219431845) (leaf 0x144858)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10fe18268)) (leaf 0x1c234466851)) (.fork (leaf 0x15626c4788b) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 11 7 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 34 4 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 21 2 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(inc h 14 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xc9d8c240)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x122e3e272)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf55e33c4)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x16ced229c)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xde5b524c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13b66f280)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x14e23c44887) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xd55a3344)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12de544a6)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xff5f725e)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1578fe)) (leaf 0xe21a428849)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xeadce252)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x1478de)) (leaf 0x1fe3ec7b87f))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x11562326a)) (leaf 0x1ba35469895)) (.fork (leaf 0x1a62cc4a893) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 7 3 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 19 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 53 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 13 2 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 39 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 10 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 35 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x11e80c)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x11a62d26e)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12b8a6)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x15aeae55a)) (leaf 0x112201)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xd8daa352)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13e84c)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1318b2)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x63e)) (leaf 0x13a25446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xcf597242)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13b8c6)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xf8dea25a)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1776e72a2)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe1dbc24e)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1438d6)) (leaf 0x1e23b474871))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10e615266)) (leaf 0x1e2384688cf)) (.fork (leaf 0x1922a444809) (leaf 0xb65652c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 48 6 (by decide))⟩,(bitC h 63 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 11 5 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(finish h)⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 14 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xc8589310)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x120e3a272)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xf45e13c0)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x168eca29a)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdd5b324a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x140850)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x109e0c416)) (leaf 0x19a32c6288d)) (.fork (leaf 0x14621441803) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd45a1340)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12ce524a2)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12f8ae)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1568fc)) (leaf 0x15a2ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xe8dca252)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14fe9828c)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x11462126a)) (leaf 0x1b2354698c5)) (.fork (leaf 0x12223c46889) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(prev h 6 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 32 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 19 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 52 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 10 3 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 35 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 16 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 45 5 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xc458123c)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11de34466)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xf1ddc256)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x161ebc296)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdb5af24a)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x134e6227c)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x132834)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x1a2334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd259d244)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x129e4c496)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xfb5ef3dc)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x17e6f52a6)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xe5dc4250)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x149e8c288)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x111e1c268)) (leaf 0x1e238468851)) (.fork (leaf 0x13a24446885) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 5 6 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 31 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 18 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 37 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 9 6 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 34 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 43 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xcbd90240)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xba1342580d) (leaf 0x124641274)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x12d8aa)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1706d929e)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xdfdb824c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13ee764ea)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10c611266)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1922a444887) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xd65a5348)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12fe5827a)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1308b0)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x18ff182b0)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xec5d1254)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1546a128e)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x116e2626c)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 7 7 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 33 2 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 40 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 17 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 46 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21ea67dcd0d19f6216267fccfb19fe2172686c85110a6342e04487130836023c3884d0990ee22344478c1b10e133ee67d8b9f109133ee67d8ccb107133ee67b8cfb105133de6838cf7102d341e40788111a03018438983e900ba1c42682ccf91a0a23e267cc8eb19aa23b2682cd0511b623a2682cccd1a0a2362666c8cb199a2332682cd0519fe340c46388c9116622d467c885b10f62e6c4558cfd91321d9c44d4b9b9736224267cc8b5116621443b088529a0733fc681886099ff33fc5cf884a99ff33fc665883a99ff33ec67f882a9a0b33dc6824cfb99ee33ec40c4cf799ee33244024cf799ee331c67987ef0fe21f9c3f487d90f8a1efc3a187c09a0b341467d8cff1a062e7c66588b117362244457889b11322064415883b1096218443d885b10ba21444298849107220a440b880f1022036c22c87129737340c67b8cc919f633fc6658b9f18362e6c67a885f0fde21e44028893103221d4415885b1076212a681cd03173e2132681cd03199620f2681ccff1a0620b267fccfb19fe207267dccfb1992201a67dccf719f61fd267bccc719ee1f6a663c7d3198e1f5267accf5110134166828b9f1996340c67f8cc919f6225444b8881183621e45cd885f109a20f4416881d100e1fcc67ac7e70e9e1fa25cdc88110a21d7c4294c1b9102219c3b188689a0b341467f8d03173e332c6648cf710fa21fc43388691836201c40e882d107a213442f886110a2212c41d882b103220145cd87db0fde02b43f34b9b8fa62e6c3ea4c1b99f633dc3f987f50fd21f6c60d87d49a0b34145cf8ccb1a0633fc6648cfb19ee33cc431886510a2213441e882d1036207440788070fe61fd43f387dd002e1efc3e24cff999233fc4044cc98ffa33243ff4d05973e34144274b9f9082334c4214d059996341441f4ccb9062332c4194d059a0634144174d039a0633fc40f8821101e20243fe8b9f0ffd34166828d03104534166828cf5101934166828cf90ff534166828cfd0fc934166828d010fa134165c68b8b0f79340e67a8cff101533d667c8cf50ff133e667e8cf90fc533f66808cfd0f9d34065c58b890f7533fe67a8cfb0fed33d667c8cf50fc133e667e8cf90f9933f65c48b870f7133ee67a8cf70fbd33d667c8cf50f9533e65c38b850f6d33de67a8cf30f9133d65c28b830f6933ce5c18b810f6533be6778b4e99e32d34677c7231695338e6718a3899db338c51b4ceb99c628d2674cce31465339e6718a3099cb28bc671c71b1459338600487890015337e00487870015337600487850015336e0028781000d3366002877f000d335e002877d000d335600487690015334e002875d000d334600087590005333e00087570005333600087550005332e00087530005332600087510005331e000874b00053316392871d0e6d330e391871b0e69330638e87250e6532fe38d87230e6132f6354800a99771a9c0054cb98d4a002a65bc6a3001532d6350800a99671a7c0054cb18d3a002a657c68f001532b6346800a99571a240054ca98d0e002a653c68500153296341800a99471a040054ca18cfe002a64fc00b0cfa002264ec00b0cf6002264dc00b0cf2002264cc00b0cee002264bc00b0cea002264ac637000d324e31a8006992318cc0034c8f8c62001a646c62f000d322e3168006991318ac0034c878c52001a642c627000d320e30880069903183c0034c7f8c1a001a63ec60b000d31ee304800698f3181c0034c778c0a001a63ac603000d31ce300800698e317fc0034c6f8bf6001a636c5f9000d31ae2fb800698d317d40034c678be6001a632c5f1000d318e2f7800698c317b40034c5f800e17ac0024c5d800e17a40024c5b800e179c0024c59800e17940024c57800e178c0024c55800e17840024c538b8e000a628c5c50005313e2e18002989b17040014c4b89c6000a624c4e10005311e23a800a988b11cc0054c4388e2000a620c46f000530fe2368002987b10040034c3b87fe001a61cc3fd000d30de1fd8006986b0fe40034c3387ee001a618c3f5000d30be1f98006985b0fc40034c2b87de000a614c3d70005309e1ea8002984b0f4c0014c2387a2000a610c3bb0005307e1dc8002983b0edc0014c1b876a000a60cc3090011305e1838008982b0c140044c1386060022608c3010011303e1738008981b0b940044c0b85c60022604c2e10011301e16f8008980b0b740044c0385b20022600c2d700112ffe16a800897fb0024169800a97f70024168800a97f30024167800a97ef0024166800a97eb0024165800a97e70a8c0024bf1854200125f7c29f00092fb614e800497d70a6c0024be9850200125f3c27f00092f9613e800497c709ec0024be184f200125efc27500092f76139800497b709c40024bd984de00125ebc00504da001a5eac00504d6001a5e9c00504d2001a5e8c00504ce001a5e7c24f00012f361268000979705f40004bc982f600025e3c10d00112f160858008978704240044bc1820e00225dfc10500112ef60818008977704040044bb981fe00225dbc0f100012ed60778000976701d40024bb180e600125d7c07100092eb60378004975701b40024ba980d600125d3c06900092e960338000974701940004ba180c600025cfc04d00012e760258000973700b40004b99805600025cbc02900012e560138000972700940004b918046) (ReplayFast.packedGroup 6 0x1d6c7584edd868a0d9276dc18d033e148276cc715031a06aa76bc1f30a921c62645c721190a322c2de4ed58a9e1c5a769c05f01c53b4604d807b01893b3e2c185891cd53b3630b861f19813b2e0688df7197d3b263358c710ccd3b1e09e813f0e593b160ea87189d87103428285189d5b3ab437187169d831c5c0cf81be9d7f0a4c3934d239a461c5275ecbc102b634a438c4ebb8296330a75cc46b0e253ade39380a5013632fc19a828f06cd3ad6680805900b638cc3904eb380f63ac60468cbe9d5f3abc1be872a9d5f1bb439483790e313ab61a687269d5703ac3894ea98e2e3a94283819f0e313a9e05f873f01853a960de87169d4715342a387170e32067c0de4ea186ce1e2c1b24e9f8d363a761b287269d3713ec28081d50e3137066e087289a2304746884e9985720abc15a86670baa1c8274bc129025a1c441e084b49d2b0abc1c64e9386721c9a748cd0f065a39e43658db89d1f047402c8e3c9d1b083c1234e8b8e5607ac1a28d809d1318643098cc09d0f1c4c233878f08c93a1607187129d07021c03c8cbe9d031c5c27d85570a6539fe114871e9cfb1c4c233879508d539ee0f1820c9cf31adc35a8cc49cef199c33486410c9e330273ac3370672145a739c1bb0e2d39c636086c5198939be39482a706ee37e2736c7190e2611242328c230a7539ae21f84490e5d39a60f1820a9ccf1c4c7018cc1088a119a6d5c4911b5539961ed83e10e5d398e3948337072139862ec85dd064d397e3338e5d8f5219ba72dcd0b0116148272cc729066e0e4a72bc18b09d6081272ac71107ce15b41d84e538e520dbc1c94e5183c60822727c257064d392608d8e489c9b060c1934e4b83e2078c70284fb0e31392608e81210e22391e20b85169c8b381c1964e438b9619343374dad8e2e36b42994e0f8e520a9c7074e41882e120c2904e3f8e520db471b4e3d830605ba71dc1b90e2d38e624a84e5097538d638887471c6938de1ca87289c6b00743884e338e26190c2304e299c522b42713ce27163d38c67148ad29c5f38a456a4e2d9c4e2c82715c7130c7a113c2324e29959a33645674e279636337c58e4e258e2e07ac0dc4e238e520ddc1c84e219c06330427f85209b9b131c6e64e1f83d61c5c0f581e303e21c6427d85309c3b1c5c2a284fb089e380c63b8c750a6137866f08ae49c3737845734e199bc22ba270bcaf505762bda70acb39062a2cea709c1a50e293846389846108ca31bc6178cc09c1f0db41c74e0d8e26380c660844508c5382e0c1820a9c13337416d4e07861e0c2c6614e058a7e1c62701c40b083a3302700c1c10e2d37fe3238729056e1c826feccd7066a09da6fdc715066e06926ecc72b074637641878cc29bf30e3c3944df788a2034c38c4df5871a1ca26f9c36f071d37c622a8457198137be38f822d0eee08ba6f6c22d0e3d37ae1468287197d37a61458285197d379e1c887289bcb12740a387169bc7058c0b84de195c2336c5714d85899a36126efc1eb0419377607e82049bb730640ba4dd9874630441d34dd7831a06b26eac711011604a400c4dd38ca633026e8c63f0c8a33026e7c7010e5537362608cc49b9713ec38c81e31a55372627d851e9b8f342c209841101c6371602c87109b8713ec28f4dc1866a0e326dcccdd0d5e36e26dfc72b0dfa32343814dbd9816330a6ddc03b078e1c426dcc57b0d1536de60a832c9b6b31f4616cc2d198136ce63e8cc09b6319246604daf998213fc21285309b5b35fc6d5c49b198936a621985309b4f077438b4da5831203f41024da38c9218f43364da185720ad43338d9f8ba21c826cec2f905f6366e1e584b49b330adc1c64d97855e0ab438983ed0e413656246847b1989364e14982990cd13646098816e9b1f0dc4376872a9b1b05d46c5c15b02c6330a6c4cd0b010a146a6c3c3a90e553616267815f198a337c6614d8383521c526c0c3a70e5535fe38b849109fa14ca6bec7150906104c28b4d7b96fe2e3a5cdcb9b155935e65cd8aaa9aef2e6c5544d7597362a9a667cccf12f535ce66789789ae3333c4bb4d6f999e25d26b6cccf12e535ae66789709a0b34144854cf999f223da6b4ccf911e9359e67c88f29acb33e44784d6399f223ba666cccd11ad358666688d49abf33344694d5d999a23426adcccd119d340e68188c49ab3340c4614cff99fe22a26abccff114d33ee67d88729aab33ec4384d0d9a1a215a6a9cd0d10a92e7e5cf88469aa32e7c4224ccb999620da6a7cccb106933de67b88269a0f341c40a4d4d9a0e204a664ccc91005352e6648800998f331c3ec4d49998e1f5a679ccf30f8d351e67987c49a8b2e043d84d438e4a1b6a6a0c72306fd34fe391834e9a7b1c6c1124d3b8e36086a635cc6b0c76330269cc6670cd231ac3d38cc09a6f1c4400c8739003534d61c787289a670f041e68d3180421c42697c4fb1a5234b61a287169a571c641b7815b0346075a694c4fb0a0e06fc38b4d2785ee3482692c7151a4711f428b4d2184ba060c1934d1f8e2a07ac0f187170e3213ec28e4d1d83ba06fa68dc71d0e221c8410c857e9a33124c2508cc49a2f1c7c2ea85df0e42345610782289a27046c688c18102dd343e186831119852e6e5518cd11549333e4b68ccf12dd340e67f88ad1a062e6a684c0a701521c5c65f843519ae330267fccfb19fe3422681ccff1a06)) (q (ReplayFast.packedGroup 6 0x3e7e1e58f9e9d873b0c38a4e959d2a1ca274bc11b1d2d391e72387149d473b5c7514e419c821c526e1cdc30e29345e2ec8d16a1170d8c3934ea19d421c9a71ace351a6142266698076a10f076438c508583a61c62841c3a30e5542062a18718a0ff14ec38c507d8a7a1c6283dc22b0e3d41e61b18726a0ef1bf439550758df61caa839c4670e2541c600d8710a0df14bc38b506d8a821c62835c51b0e2941a62968716a0cf14d438b50658a661c5a831c51f0e29418628e8714a0bf118c3894d3f9f5e34fa668ccd10b9141762dd8720a0b7336c31c50598b6a1c8282bccd508ed415666984029a13027468450538b3e1c7a828c3a50e55413e0e88718a09b0eac395504b8b721c82824c5bd0e41411e2d2871ea08b33743455043834e1c52820c3690e4d40fe1c98728a07b1194389503b88c21c4a81cc4690e2540de1d98710a06b039c38950338a321c52818c5170e2940be0748712a05b0924390502b99ae09da814c0e50e25409e00c8710a04b168c38f50238b3a1c7a810c5a10e3d407e2cd871e9b0b05a46c2501d830605ba80dc1930a121c5a622c719188a311c2a05019825205ba80bc17302de058c0ad90159806330a809c2ad072d404612c8326a01f16cc3904d8f807202f2757ceaf1b1e1c62806c7271cea3e72805c6970d263312804cdbb078a3b4438850078136029465f500599ae17f2801c71f052a345612b80391a29400635c86bb0e5d3ffe39383451f453d766d584ba9f5f3ebc7ae4ffd8e2a10446924ffb898e1ab426f4ff989f63aa2663ccc70fd93db67b689809fef3db44c14ff59eda26127f9c9d313ad3fc64e989d89fdf274c4ea4fed93f627fa7f5c9fb14013fa64fd89fc9ed73dac5074fe79ed628427f2cf6b14193da67b48ac69ecf3d9c5774f659eca2c5a7b1cf63164d3d867b08b2e9e633cc45aa4f3f9e7e2d727afcf5f16d53f8e7b689869fc33db44c44fdf93a6276a7eec9d313b93f6e4e989de9fb327ec5014fd793f628127eac9fb140d3f4e7b58a129fa33dac50a4fcf9ed22b227e6cf6915953f2e7b38af09f933d9c5794fc79eca2c627e2cf6316513f0e7b08b309f833db44c54fbf9ed6285a7decf5f16d933e667c89089f773cc45ab4fb99e7e2d7a682cd0512453ede26584c319893ed638a8f990a2e107c6604fb3822204946614fb197d22f840614faf868e1c9a7d6c05f02dd3eae3118f1d1f393ea66858417017a00dc3884fa7890611f438880591b213e96241871098e31cac6388c750e013e8e1b387269f43121c2418dc51c793e7e1e283cf0e22020c05e4f9d86c61c9a7cdc4f509693e6638a851f1866145a7bbc7151a16103c7bb81a49f2f340402f84609f2b024465f4d1d9a3a1c5a7c9c66b1f2311842328c8f1c053e3e0ee820a976f03cc0618bb704193e3638a85211c8211f46c887109f1713f428d4f898e560dbc38c4f8787361cac7b88f169f0b30cc7024f83986a30dc7024f8181ee021405e4f7f9bf62ef46c14f7d89f61482756c39b0e563ab47b8870099e701f46794f7b888a113c6604db9891236e27bcc5550e2d3dce0ca8f729eef04a43884f7589f213d41054f73822a3bca7b8c1ed0abe1c5a7b7c72705fe0d8a6acc48108fa384a681c231046a1cb26a3c71100321cec00f4cf3822a066c0d64d078bae17547264cc9819e32fa666cdab0a6533d667a88889a0b341467cccf9199a236c4734cf599ea306c6aa888a99eb33d466387ed1992341c67b8ccb173e343460d886c998f331c6798d450f5e1eb46a387bf0e7a1f02666cccd1a06355c44d88991ab222cc3b388b49edb25f40c2897e9ed73dac38c8a0b03ca28227b5cf6b0e56282c2ad8a089ed7282c0f88a089ed32b0c66b8ac49ecf1ca47b3871315d60ae45764f6795da37fc5754f659626337458a4f63964a3c745914f61965633845964f5f9ebe1c643948b691b1e2d9a7afcb691d5e2d9a798cf310e513cfe5ac8b5b1e7e3d76756872a9e7f3cfc3934f5b9c0e361a7acc05f02e53d5e749838c9eab0f1424184b49ea728ec2b78a3c9ea32934527858f0b0a1cba7a7c09f01421cb27a6c47d09693d2e23e8d9c9e9314c438b4f47878a1c427a2c32302e53cce38c85451e653d0e66d8cc09e8314040cf87169e7f2d641a38b5a9e7b045c0978e069e77148438a4f3996ee2de279bc34506d13cd627d87169e6713ec7024e498236392438a4f3196a23a4c5a94ee589f63b92797c1d70e312ec65d88cbe9e5b04e409a872c9e5708843964f29827605146614f27830605d2792cc1f0e5d3c8e1958c05064d3c86486849d121d3c7e24c872e9def3bdc0ba4f1d85f61c9a78dc7210b6e1e7c2da4f1987621c4278bc72b1d5a3c4278accc91a0d3c4e393829306cd3c46381872a9e1f0f041d84f0d947615f451e4f059e0a3c0a785c729055e0e3a784c425085e3302783c18702e53c1639087910b793c0e2db87209dab1bfc3954ed79dae3b52780c729054a0e3277fc32b064e30446028cc29dfb1c2c77dc5d90ccd3be639082490e8e092a77bc74502e53bd62a3854d0e32063438b4ef383561c52723c4831c8d3bc602c811702dd3bbe75880a5017d3bb62e68eeb8caa19aa774c71500fa360a6cec2f71b3a1c7a773c0c9019a32fa772c7170a8a14ca771c71903a62ec40eb4ee1828204dc6614edf871e1ca2758cea7017a) (q (ReplayFast.packedGroup 6 0x19b43d186689d1b3a343904db3986a36ca874cdab096d439e5e18dbca183340486050e58e3e0f0c2b6901ea1c7063c77950e185d20bc466150df86923a7286ec6ab1989434657a90d115ed436e59d8e711671435e680805f00b2435a86cccc50a06130483650d79e3215b439050d18cbe434286acb3b0d7a2ce2869c2171c11321e38c8eaf1f12321a868c65d1981433e608832ca19b1c646c2906ca197108c66050c794be296c84c90c6a193361464350c794e229b45438a831fc23f0455b8ab52136354c5838ff69f1315142a68f88a18b055c66150c386d60dd439585470e31430626e816e990f13ec8364c619782330c1758c0b0659412e807904b18c2321c66050bf86de1cac73c8f10a17b01fc04a8cbea1770d2c7d150b98cd231ec69c50b7852e1c9a67bce611f77097c38f4cf587c61cba798ca6715013f0e5338a7c9fdf29045284ce59482295a718ce3119c93f967f28ce49fe326947f84f679ece3fba7e5c9a51fdd3d8e7b189929edb3db44c94f619ec2250a70cc92912853f4e49489489a9f24044894d63920224626adcd5b1ac53dae7b58d4f1fa638c67188e191ecf3d9c7e58f639ec63f167e28f619ec235966b28fc29f273b247c94d659aca3cc467a8fba998f331c67b509f998e427a67dccc719f5428666390a09ed7331c7b54d4f998e353a7e9ccc71fa538c66638e309c33331c70c4f67998e3d9a7e5ccc71f953d8e6638f629f8b331c7e24f61998e3d827e1ccc71f8535966638d649e63331c7984fbb998e3eea78accc71e293cfe6638f3e99eb331c67a50a3998e428a6aaccc71aa942d63638580a1671b9436e50b183f60d62857c2c3044d42b616180d6a1570c7402450a9863a0c6a853c35306a142961c3838499ff0e0c1c04cfb99f633fa850ccfb1145428e67d90a29aab3554850509f9aaa427a78acf15113d3cfe79f889e99ef33dc44f50a39e2a2292850cf3f1149427e67b88a499eb33dc67a4fbd9f7a2dca677cb4119dd427659f8cee9ad72d046b54b9f967e35aa7e3cfc7166d3fde7fb8b369f9b3f345cf509b9f9a2bfa7facff515fd2e6e5468b9a9fc72a347f1509995163f8a6a2ca6114e93f565308a7699c7338c5254fe79fce292a7edcfdb1fa938be7178fd49fa33f6c7e84d4b9c5e3f426a6c99d136935764ce89b6999f254c6674fc992a63f22682cd051275358668289389aaf355c6b04cff99fe357278acf15110933de67b88849e7f33dc79f4ccb96ea2de26a4c7bf1a9135463e08d489f731efc7dc4d0d8f823ee27b2cf6516693f3e7e78d0c973f3f3c5804d539f9e2bea7b4cf6915f134367b48afc99ef33dc4364cfb99ee33ea78accf71e293ef65b28fbc9ebf2d8c7af4cef969233ba6b5cb4719dd33c65a28cf09f8f2c347e34ff796163f1a7e6cabb1f993fd655c8fcc97372a845cd4fe3953e2e6a6bcca9d1af13f8654d8d789aef2a646bb4fc1952e35da6baca951ae93fa65498d749ed73dac5294d4f9a9e290a7b5cd4f147d338e5158ce29fcf28a46714ced944e33b2673ca2519d933ae5118cea99d328846744fd39fa6339a672ca1d19cd353e6a78ce49fa7353c50f4fd593f23f527e8c9f71fa93f5e4fa8fd69f7f27cc7eb4fd993e23f62714c9ef1fb13fae4f68fea9fdb27ac7f54e319c623fb27f2c9e71fd9353e6a78fe49c63353c4f44fdb93a23f6a717c9cf1fb53f764e68fdc9bc3272c7ee4fdf93923f7a70dc9c71fbd3fc64e28ff09fe7270c7f84e199c323fca7f7c9bf1fe5353e6a78fee9c3327046a7cd4f13453d9e4d38d4f9a9e26427e5cd4f1329333e4b48cce9f9325ac6674d7392ce35ca713c9651ae535c64b18d709c5b25846b84d6f92be35ba6b6c95d1add3d8e7b18d6c9edb25646b64d4f9a9e3db27b1c95b1a9f353c4a04fc5928a353e6a789269ec324ac6a7cd4f12213f0e48a8d4f9a9e23fa6b2cd4f120535a64728d689acf238c6b34f319e6235926b1c8df1ac9353e6a78d629e63353c4704d61918235826aec8bf1ac1357e45e8d5e9f773eec6ae4d5b917235726a7cd4f1ab53eee45d8d4f9a9e227267acd4f114133ee67d8cf49aab355467a4d4f9a9e220a79fc8871a9f353c4354f159a9e21ba663ccc71e2935ee5be8d7a9a931eb46a44fb98f5e3522677ccef1f7133c66788f3e99df33bc7dd4cf199e23cc27e3cfc71f853d967b28f609f8f3f1c7e24f659eca3d8a7e3cfc71c593d967b28e269f8f2c447e34f65961e3d927e6cfcd1f913f3e7e78fca9ed33da47b34fcd9f9a38627e7cfcf1c353da67b48de09f9b3f3456f4fcf9f9e2b727b4cf6915b53f367e68e2e9f9f3f3c7184f699ed238a27e6cac11f993f3e55f8fce9ed32af47b44ce5943633927eacfd51f7d3f5e7eb8fd09fb33f647e94feb9fd63f9a7f6cfed1ed53f967f289e51fd13fbe4de8fee999f333c7e04d739ae63f826b8cd711fc535be6b78ff49adb35b47fb4f6d9eda255c6b54d6391ba358a6adc8b71ab533de67b8d0c9a9f353c6a94cf799ee2e7a6a7cd4f1aa133de67b8cca9a9f353c4128d4d0fd6352a6a4cd491a8a1f0a84bc6230e3d42561478717200e0a2465f819106be3a92849c3cb079e342c05e50919d261ca2847cb7b16fa35ea7c9cf930e25388671087149cef368c73b4da1855e3682804c3cb201142361c687289f4311f47d04f7788223dda7d4c4111f51) (ReplayFast.packedGroup 6 0x1c8478e82f305da0e6c8f986b10d5e1cac3648e791d2e33546ed8cc29b433eb4394872719620cdc6fa91e91f0e36848f75169822a458e7919173065532c639483371d293ece195877706593e1e67b8326a3d31894310907923df0bdc38f4c3da0fa30ec8364c39987230f470250e58e3e174487251438e5630dc8a14fad8e523eb4393833723de1ca439383371f5a08347b891e9010a0be4196904118120e843958df5207e0ad47578c111f0e1c847d98cb10d8a1acc70981ad038e43627d6c20d1ee21ca48f480851f5a456408d87210e2205d48b186af0e4e45a419b8dfb1cb21c7c0d68df51d5e376c0e5856d0ee22f1415482b320da461438c8d851c1234ec10e8cff1a820e6c82051638e5247a408d816f00aa05d47d6820d010a1c9c8b4833705f21c7c0d68327065a36dc0e285dd179e0cdc72c8df51d2a3abc1ce82a904c63504852d0a504c9356638c8dcd20d93eb608d8faca3d30814042872723d213ac39483371ab247be35891ee9ab335643948727041a3dc481f8df51d5e0ad415482b30e421acc35691631e3a0cb47ce9041073a0a548f9872b0e3e39c48bc84911b4e31128b1c4bb096a36ac6dd91630e2d47a63938205010a1ca419b91590e2245ac8f484f51f4e12d48b6c69922da468a8f9ceaf1f0d3e9e8848fa71c2547a63948727041a021419b8e591d2a37d475782a9056647a47ce8fa305ee3ec4756839b0e3e32fc39591f319a6192474451f3866e199c2ee8da10ba239841cb872105e23bfc08a8faca3e3442470951ef9bea0ad43904f7183e23dc28f6c3c5203d47ae108871ea3d30a5414c91e79b421c7a8f2c25322493b4e15a8ed299ef33dc33351e3852a3dba8f0cc7b1c3d461617a9184a3bf058c0b951dd89fe40ca8edcf2b231547660ad811502ed475e33587a10cd945e68bc84baa3ab40ec617903ca3a71c4c1f28e872076323c89e51d1997e334c74451cf991e3a228e6cf2306560bc48b951cb8e260f9420b903aa39314e481951c78e2e15548e2c4fb1b59470e17690dea1c7045487151c185da0d0474e51bf84ae0c9a8dec2f71c9d46ce38983e7236546ee59d90ed167146e604c8cbea2f711f48bd51b79e3a3e728cfcb03233d46d655885dd155d46ce89e903aa0071c7c17b9002a1db43b468751b182c63cba8d7ca4f0eea29328d6ca3b043228f28d5c08b0252384a888cdbb078a444405e51a983ba08226fbd0a1113622642298df6a34f226c2288898a34b265c4d45157921e455c48651a39e3a3e726f1c1711bc6056c66151a185820afc65f51779c2641e48849176a33f452c863519d90ce029c434519b8ae6407a834c43120d137de440909f1bee219a8ccca7b0ef629e28cbc6590cd5453e8378c37229d36e634a8db8a32b36c43355193890612e2684c71100b605ba6fbc881213e428443488991bee34228c8c16100a205ca8c7c7150246384a8c6ca3b0aea28f28c5d07b0ee637b28c4cdb11d1219c28c3ca7b14f208ec119872ca30b0bbc66151838e2a046c7095169808645a286cd0d90e3146063488695198945fe4878d1912193b566d88ed4a2fb060c102517b9eba36ac8bcc793097945de78e84b4a2eb29545344d09886634227dccfb9075e3522602cc0522e730546615171897a12d434a8daaa2df12f43cc84b8a2db0a5438f516b878a36ec38f9169852a02f28b3c48508f23312892c04122494596680903aa2c7401c062516194f608e453c515fa00e030a8aeccdb197d456e433843310d138968038e24a2a7114c8a94bef975a2fbc65f51398e42174489c4ee983223ba28acc0592031455e68c8ce11d7545562458710a2a73b2c223915199b233028a7c4351981453602880570e59452e57a865b15ed452623f91111ab1451e0548cbea28b1c4c685808b20760f9438851439b62373a7b8cf710e553d0e21a8f43197d44ee252913aa28329ec11b8a78a27f15d480f513d88121064660509b94b629b45448fe1156e426c7fb8b071aa62ad47e08a83150a29ec53c8a69046e295465f8a4f044629326d9cc8f1b6544ee2518cc4a27315b480751379d0e40f43888d011a2144b607e912ca00340042ac8f109a07028404f8d03200d44d620b8710a2671c4c6608f7b08123ae2898cd0102dd44be0418fa5206144b60c18204a257030c3a680c4a2530f9c81c512788a6111c660512580661cb2891c7110072083c02d8dd4a2431c44389912107b20f7c39751218e221c4c2049039187240da61bd06f186e419288fc71308120f6481c511d8882112c397511b9476084451e5119927e059449e51178306082a88ac20f00b6409a889c71509fa11e4831511181161c42887cc8f19813c7e24a8f1e9d83125424c8e6a9a5334a476087189b8f371c2088712a21b133c2668cc4a217060c1065109890e04b438a510784b2096c73b50eb9b6243aa882c71307ca103c81d51039b6219b2841c72b03e2420a751cea91d4607c43954fb7927e3edc49e51018e3e095c73f4ba7974e2fa465f50ff85fa1c7a87ec7131ef639f285cc5d5217143ee20884131b8a1c4a87cc98d1e82263a87bc4210852330287acb3b1a1e2ce2879c90f02862432878c71902b606748434f2b843e3caa6d8c64f1b613aee6f28ebaa1df1cac661831921db335473850579812330a746c72100b63a32618cc6f198230c46199056a1d7)))) (q (q (ReplayFast.packedGroup 6 0x107438f8d270e2215e480286d91a39349e39086450e52107495487270e3e0a446939109025204bc08e8117201a0bb46618ce11d261c647be92a51e7639d438b86d70a0640fc6fa8fff198a0b1c1048fa30e561adc38291f29d27338478e83751dbe40fc1638e9306b60814802906b030a15dc7a08d1909754036884872925521074393871f05224032950c375207d4aa639092a90e4e4aac63286451cbe1cac0c1841d221239a4105871903d61c5c9508f7ca5571744955871ea55b315c62c8e892421437635790dca5570bdc68352a9a54a1c82953d2711dbd4a9620e8645221240c4094871107ce15e478c900507820f1c30e8f81252d4a8e2bc8f0ea543191462b8c5502521c4410280f7236546262e891889fdf29a45358fef14c94a7e5b78fbca53b3a9c15282ab200d4a6e1df84990971419638b854520c940868108c73203d47168e28716a5331c4420b83c51ca9419627d9064a36b296452a8a6d14d22a248da4dd38c96374a94bc41707ce40ea94ac11d0e213d4e8d68f530e4143f67bd90fd207a18fc70152938c86199a948c98d2036263a5f1c0bd17c60312616d065185a419a8aac7151a16020c8aa90309fdf298c8d78feea36b2a146bc928d2369414e829879f204546d692691b5156a496a7c2cc2f1f0933260658cc8a51f35e492d8ab5251b3f046bb919914fd4a2e3b784dea513311c662528799a632fa919c727246641e2641c727052641e2928d2510e4d2eb65d68cbea41348243934d1d8e4e0a5468e5065a0ca320c833528583020812941cc0f1816361a70bc7131d0a3aac1598ee69f9b36ec05f4be1a0f22f848205099a1322a1c7f08ab715063f0455a8fcd14fe3fa45598fcf1f8e2c1c5848b031c2e3da2940c89b1132469c7658718a4ff330c1748341208133c6678927d960a49ee7b28b3ca4f31c446a880131a1948e6433809d10d1359e6b392389c130bc419d8e08a4ef03dc81e52758e261c6422880d4a4e73a945e18e3aa4e32fb45f58e8aa4df402c62391789c13085c704526d80224222935c2f10676410289fd01f227e49a610c8710a4130bdc9045267927e132449e525b956e3f346a9925aa4c3498452752659cbe1caa931c4b70f2e12e2930c58d1499497e07b8faca2371c542458417206146b68d6911b0e2149760408cbea4b72c1c7fb513b921e44ec48652598c463a7287cc98d131e43e42838718a4af13f48314cfd831233f292ac2e924a70d24820525185f241e2927cb071ad62c147b2524d968638545cf524b949e162c5265249822e056c0bc50d780b21c4424190d6a48f0e6481f5245855a480a766c445089e3b32921cdab097148fe2a28547247d490668584111b0548fe3958fff0e2d48f638c923b8a8a151c6b4c717068a1caa667c2f1064d30d661a903a9ed7016c3884c35986a3ae28e6c16f02e62eec8e6516982e604ac8b4519f9ba240f26decbc11b7944ce7158713227a44cc320903a9bef00e477750a38e2a04a4851518da31a37da906d20d1666467a863cb33241a431a84dd20d1666426a7e7d20d1f9d482e905918d1ed53f168c6920b1f893596905918d1ac935866b08cce9f9335847e44cc7a31a331a84fd18d213d3c568c68f149e7f463479f4d55a31a35526b1d20b1ac533ee67d8d68a14346348504fcda41a3f327e3cb331f8d353e9058d4e9fef2ccc7fb4f6596663d927fad20d1fe9354e9068d529ed348347b44f61a31a482c7b04f67a41646347b34e31a31a482c7184f63a31a482c7b15239a416241291bd20b120d33e667c8920a147428c38a5235864a3642644cbc5198547c624191f0986b30d46448cc09c831c5427d8e40a39b47341935233852e425a918cd0b082e384a917c5671ee2442a82bcc1120ad347617b8f9c9a3336ac68c8d1c979336c466086eb1b9d36a66d48716a3db1c7c2b691ec973b05bc0ba8b9d17921cb2740cf711d02419c7028c831ef548b62089060a4571c4c7bd9072a4531744337522780b63442901d2030e51489626284bf0e5d44fe38f83c5227d36f660a8dbca447440c395522188fa364290fc4170906148a90ec6b32089486e38c907d0f3641fa90ccd0107da05ba87fc5d121fe341a90bc2130ade1c7a862c1592189485653d85a714f1484e087811f198548462b49004a41f1c54389872920c240c427d90c10e3240ec1b78dff1dbd3f0e8cc8fc29aaf062467ec2f9064d341615a8d9ea037066480d87189ac333e46b089251a0a24343b6890e99f7463467d88b5116633f46ab5199951e4664548520d95ae483438f90b715b1483656b862315b133e667c920b91f6442447e518d8fd2463438f83cf0fcd46363f480450fcd341648f8d049aaf42846ab511ba236463438f5209852a3a72903c28f067a3ffa902c7290572480e19b8df4a4030f1478c51ff8a8e159a7d6cfad0e520ae46fa83370e4d47f63bc90409bf706446fd51fb8e523abc15a8edea3f315c478c4fad83063eb28fbc7291d5e40fa8fac1190359468e51d8213147938260998e089827304c6614fa7852a41e267fc1c7072d34ee39482b51be937ee04d8ea4a3df15142b34ddb817a03145f18baf197d3d6e7ad872aa147024c7094d559aaa306c8514da1841e409a7d6cfad1b42376c3948727066e1ca474c8df49bb71c9c1068729066e37d481f86250c420ad483c8fa30e3e) (q (ReplayFast.packedGroup 6 0x38c27f3cf531fcd3d8e46d90f91ec53db687c8f6c9f933f2487c8d4c9abb43e47e48d5ca6a743e44cb53519ea629129a7d317156533e667c894e99f733ec48e534d99f225429a5d0f913314d2687c899aa68f3d4c52353459ea629229a1d31715694d0698b8ab6a67f33ec48d4e9ba1220cdc83150fba1f63a6c2088d0b0e520abc07c8e849d3743ec74d50858226049c6614ec5a1220cdc8d14e9b9a16104474d80f71d094cf60088d30a2eb492c8ba4e9b9d361c2c70551fda3fa3e8a74dce9b0e2e37fc2ea933d082a101c8ca872b0cd640a47648cc1191e382c394836f1e653a6e6ff85d5267a105420391951d361c2c7054e9b8e5637fc33386251ffe0e2c3944d43a122350a645c5d5191646528b9c61518d5322e635861521d54cf699e8dff1dbd4cf63949321267a1ca438585d508261c442088415080e342c3358ec90cce46548148dd31982188421b872b1b02414464787270e3e0d041a183451f5e1c5c7998c8b040645cc38880591d35322e2088d0b21f6385a814c66b1d92323466050c7a476362c38c4e9b991a323c38b8f331c2e3a6c71b90c720513a6e6468c8f0e2e3ccc66d871101b20ad41598e9b191632fc7a482130a8a3b148428bb31b1604bc83851738d6240fc77b8ef1066645ca99ec0f704114cee31086251ede1c7a99cd2ff1b854c2e5dd8bbd1e5d431e19a8ee6a32b1c148ca4f9580fa3e5292dd31714be296c5398a871fc22e6c92d90c7156a4b0c985533785f2062419653359be61ca2786cc0d231546b66df8cc0a46f219c3b28868a51f4c5c9474d618e16159a947ca85251d33366668716a5231e0c1d6518ba3161c7a7e4ccf91f924a4438c8d6124ce2552948ccf922323f2267cccfb19f2246c9488717246e43cc492529199f633e4790891aa1f343e494887149ea73d4c38f91ad1e1a1c827e4c94f1f914cce2b98f18a663188c7d1532f8c9e34e2996c16f02e62eec8b14cfb91b633ea8d1c71508fa370a8d2d3170e2a43e44cf89471ae226644d68e1b1c5233ac52390c7148a33a47f68e191fe635bc8d24f0d9e1a468c388532b8e2a13ec9165115a22a1c42969c05b25a548762b5921ca65349347de5327997232d4788532580b609648e652998e22120c94c53238e3213ec7bd8e04a64303e41578dc6a63f354400a8d0c9ea3492c7a885a919814c7657a8dd315ed490e8059242a63744644a351af94be29c45398a63235e2962989c4a7262549f66a98f69160e49f298cc5290a4a46ca825c56d209549a62ba92689d1b2ff45fb8ccb1f7a43d45cf531795623eec557531588fa0efc25a522f9f5e3a72922c0fd248a199489684eb245d491639492450e2a03f498a8721055a4af484893170bb2177c38f8e8d0e22120c72390310e26342c7695317a48a3eec0c18727239a017c02d87131c8e1c4298ad2ab0e4d4c4e293906aa6233eec67e5013a0261c82922c72725564914390530f89ea159a8b4cfbb030645a4969530d8bb21c7a970c71320764b8473e518f8e2a022c8c7530b94aa3f045378a82a6130dbc81f53079e3a41e2982c4f10acd2e9e05e8ba7017d433e8678edea6071c9c14a8bd2a6030d740da80c2a5ab1c4c32192d4a5ff0cdc39352fd86ee3b7a97dceaf06de381297cc63d1c054bde0088cc2a5eb0a9c76f52f38baa199a978c3751dbd4bbe0c18204a5db34041f68e3ca0cb1c4c83290fca5d71c648a9904ea5d30dac76f52e78e562ff4972c36b1eb54b8e65d9080a5c319147bd52df9a621d0483852dda52e1c4296dc567030a083296cc417006e1c42829d0530e3d484620a9210a5af0a2c81552d587da40ea7ddc5dd1f752f4e39382ff1d392f967038f5b17ca4142853d0a703ed33d61ee8cf497af2f5c5e98dbb17c54b4e0c1816ea48b491439451b38e56373c3d590749ceb39d43944dff9bfe46cc3895025a04a1e4c82352d1832a06b2967c0f704094b366fa92c59a024b12965c39906594b261cc872aa58f016c39052c59bfe038481d4d979b2e0abc81d52c394ca46bc5314e019dc23802960cd1d0e3d31b66368cc0a57b4af439452bf8e524af61568df4a5773dc410452b98e4e0a0c85d52b78afa1c4295ad1390e21497604b925ca56712d4958c18509ea0812957c3431f4534667d882891f4540b681687169bd302f4062809b1bd140b621a8f4897e32fc48164deba2a607748434bad831208125f1c0c517c62eb2768ced11bd53a4e01b8dbb096933be3898dff24553d967b28cee9ad73d946b54cf999f224da91bccf9126933ee67d92369d631934328872e9b37067c0c69032a3670ae43944f8180b6405a5e4cbc90e554ab67be8714a52f4a5c3895155810a4552935d26b0e4d4a8e15b8f56a45b48b438a511187964442871d0e30e29451604291449ee73dcc38a516b878245aa8e0d1c10e4d478e8f18726a2630f9489850c1a21243027dccfb90e214a96388840f25494aa639387210c8a315c62a910925521c54094871107ce44f42bc8f1925464ab41e3871f052a3e0462b8c55236540367a08f2ea55b315c62a871107ce44f49004d278e32078c1b78f2ea5471c441f392a2a54b0f0438883e71e314aa639092a918ca4a92954c7212552191420e87272212349c95686d9201a03f494c82931bba3e8c8db81851e0212d46cd83cf1d622fa4753500d8ed63772693c7210c8a) (ReplayFast.packedGroup 6 0x1ca419b8726a1cb1ab43598daaa6870e841965097a16e425a851c715010a428a8a3c375072d428e85187150e521c9c19b8df4a1471c9c38a8729066e428c388914723ce4d0c8f482b50e423c7417b90e4a3cf42dc3bc91e6a6870acc15487270e2a0cdc6c19343197e2ebc07b80c2a68703dc68c51478e521c5439383371bea1c9c38a8729066e451c83c90b71bfe425c72651478e2a02148a3818509ea03dc10251478e2a1ca439383371c264424851871120f2451c14a8f5f0e3d451e38a80850e2a1ca4393833723052ec67428eab05520acc5d84d199a321c9a91cc86710d248e48a34bf397e63b7a7f7cfbb04b2397a672cce51fdd4ca6994872aa137297c52d8a7314da2a2487a8fe317362e7c84d8cd321a12e6e87a8cc317362e7a6bac0f7041943a68c090e89f874d6c7e18d749ae71c7c7d791fca12f3eec1648666a16f42dc84b51a1a342334c6e9534f851e0cf47d14da19b421c427e3d0911e3a41027facff51f8d3fde7fa8ff69aeb35d49a74cf999f235ca9a6d34d1ae5389e67c8e26a6834d347134cfb99f624ca6b1ccfb12614cfe99f89309ab7356c6b14d799af24d026bbcd77268533b667693449ae735cc9a44e279c4e4d226b8cd71269538b6716934a9c631c4c664902e9d033a0438c4ed5822e3b5296dd2db041149f677d8f869e5f3cbc38c4be597ca1caa98bcf7d0e294cc68489330a5234a446c352118c3e484273ace750e294bc69788728a40f481c3934bd79f76098a8fed1fd0e4d2ea65d48bd6a60f42449835025a04a1c7a70ad09123ed3ba677487149eaf37fc7ab4fe1a12247da9a9c93f02d224f27f4c9a9125a3fa27dcc6150c363302619ca5f14e2296c5368a8918664d047dc51af94e246bc5324d6f9ade4d4a7e0ca831f824d0c5438fe1268238545a19316a51f442408d84b8984b4124612900e99e3436c6628cf1173d46667f0934099cf339c9a2535f94d24d7a5cdd16124b53cfe7dd8e7e98373bc470c4f159e2a306c79f4f679ece4d127f1cfe31736466454350d1a1a24a3a8add15b1982219c21a88689fd3251c6b6528d99ca3fbc5378a8514fe4a347f49343269e49f2865c42d21953d9e7df8ce6a6c74d8c7f64cf1a42a496a5e8cbd119e13ee692d8b9f16762e7c59c90db0d823ee48bf8f671c623fac674935114b633945368a6919154d9e38a812b26cb0cfc7094d4f98e233027afc699078a12d2797cd8b19860dec7974b97972e1cb2826cd5b209930ce7f08d7923322a0a91ac185025248d26d0c0391b4137ee6fd871699e30a248af4fcf8c2a440a847c6211df5359e3908a91230e496a6afcd5f1acd4936823878d20454c5e98b8a7f249a3fa47de934f211e3ce47e78b71229633c2617cc2f18664202678cf6919e23d7a9acd3591a9d4d8e7f989471ada26a2947d28f22eb45d46604f4390ce21a40548f42a2e74cbc39551b186ea46c2659cdb123ad412e390840d20953bd677a8f4120c54b9e144828f1dcd4cbe99786689e87219c434915b24723d0a936c1a124d92fde5fb92e6a0bb41748078cb3201535460d08ea498d731ac7f2504d9a9e31ae6358fcaa21f469c66350fb9f824d0a778cd5b1a9d43ae01e8d16a2a3115c8a88cc89da713ec7394dfd842a37f2806d00d0e314c8639493210e42342c20880f71da52f6e8208bdb1d393f667ec8ceaa04f085c8135321a6421c9a8ffc70923fd371e15e83aca64303dc990521da0164872990d3211b8d3d2e7dd8e5ea643060c07b932099172a1453f8fc11fd24d0c9a7924f9aa63da49275321840a4c8464584130e2210542038f4b255643ac3958ef121f53d2e9908dff0e52322c20a84071e9613ac1068f710ace1c243958ddf03c61c5c38c8ec523d2410488783a11f760ca2875c70921d54c8699087289de30bdc38f82f10e56482c7788edf207e381c6ff835b209a374c6a84d598dee3562875cdb121d645cc3354d518c4248a292bd3531ade446470c4d95998a365492b4d0d8e2234346a8800d001e1cb29b0cce514de3fbc9afca8926bd4c7e98f8710a6bf2e6c9474cf1960e33c29aec2f70e4d4d5666e8cc2a1f7016487d9354a6b73fa49a75329a6523ce29a3ce2919d733ac9a34d6d9ada4d4a8d2ce291fda33ac67493472349432638c854521914d666638d5aa6af3d6c1a08cc2a6ab3bc47224d4d99d24d42905cef71de230648704f4b89d63d2a84ccd8b02e546969a8925aa17331ec3374c6b9c323db2725ca7b24b54b7e96f8710a46b01640b750fb825e05ba76ac12f1e7a343c76a872a9917322c9908728a21f443c646866e9917322c87d87050e52104c3888059246a37fc07b8dc6a46b1cac0f5871703c61c6427d87270baa104c3888415080e443c646866f0c42189421b871f1c3e3ebc8fe8e9d1d8a48d474d4c8d83d61c5c6478c8ca21f330488786150cdd3a7e7d78e9ea21f07ac38b8cc11e124782645d0fb082a101c645910f0e5532366468e4aa21f078c38c81eb0e2e13ec0f885d5082a101c8878c6b0c2a10bc85c510f83d61c5c814866b1d92443c72550b9a1723d227a9cf5323493fbe7a98fee9acf236c6b35317a62e4262906d3172419426e98b909aa1f343e446d8f5324153f1646d8fc49acb236c6b24d5b91b6356a671cf5319c533967a98ce49feb4c5c7fa4f6191b63d827b3c8db21f23d9a718d0f911b6))) (q (ReplayFast.packedGroup 6 0x7d29efcdbb008d4eae6d193aaa3b702ec8ed5397810a4e5a725cc571c954f3e02c93ce9b2b365438a5043a0861c5261ccc59187145c66cc8728a1fb43f43894e179c2e1c4a8e9c66123a543a687491709c63342c7185351a7324d425d8cbb10e254d5e9ab872a9f173e2c38a4edd9dba1c9a9a2d3450e5144365dd910ca3df13ac8f74d899b12428a8a8c45522a12f4684891f697ab2f545e8523589d648d2974d2e90e5137266e48714a6134c243944fa19f42428a9eec727052a3e729edcf2119f53ea607e8fa8a7b33dc42a3820aa6ab05a49aa53d785263e7a9ead0a30e26463c8c187111a164efc81d50358906493a990c41126413b9e17682f31b154c869908712a7a34f4472f50bda5fe41aa70bce17012a42f477382a920694f4e0418d8ea7a3186c8ca501d825e4072810c6552041476e38f80fb0172476a927c3c122dd3fa66ad8fe918353bae2e78eeaa54b1c442bc92a4a387470c3934fc38e2212242bd92a49aef07ac1054f319e6235dc7e1924ea6ab057c9aa52e3a5c638129e7cd0100b6467c39052cda59a38f29e5c3c5203d491e95693cd882e1c5276bc4eb1dae159c39382f9279a410438587090e56491c99b4ed78e4e3b5c9e4872903124f349e5856325aa1c840c4871305f2366481d83e50e22400c919927ca79b42449cc8d22a7973b5c9c953c9831235d2700d0071c014f1e6478c951b9d4e7e9cf889a9f07159c9e291d70cce3e0c62185cd096a12ec60e8c4b1a761c4c732903aa78b37fc6fa53c3a7321c529e0c72925fe37d28e9c64f23a54efe68083e502dd4ef697f899ea777226c8938898a21f427c6af8917125a251c7e991191de2443c38c535f94ba2954538935ea1a32a24868502b842a023481553b994de29b49618a54a7374e6c39353b79bfe3b7a9dac7130c8617441f68f92a75f19049d753b38e2641cc32093a2a4a71bac70251858e4e46149298cc2a7631c4c32185d51cfa3b2433586491c054ebe30c8efaa74f4e9c3955055854e0e5a85dc727051242ea9cbc7131a16022c9cb4de79bfe3abc6f34deb9bd61c627c1cefb2622199a61cc71918723e0c82a53ab8cd2193c38c8e771c064eaa9d6c40b1f52107407e9194a0ab3dec82a5295a52a48629d5cc391f06111482a53a9806e04740aa4f3783d603f48854de99a1610446f453a78e2e4e9c79b529587ce4a529d3c2f90e4d4e961588cbe9c6f0db41538e36a7471c4c660863d24553cde79b8726a6b3406c77952618e3e298c93091b49edb42846af8d63129638b448b892d128e35b44d78e1b1fbe26e44d58f6d233a4d62725cc5f19264c747254c6b8e32278c88c8c6aa4f717549494f658252016c0b74d6b960a35ac7b28b4321aa49ea789c30b0659467e8cf8712a36346c438c4f01a7321ca481f8f012406320c78990e106d61c243954f13a7323c4c1558cf3197e0d0c384872aa33f3dec8cf53a1a4ba384a9cfd1531131304e6098ef8a73b1d246c1539b85f2320a821cf95197e066c8215399866e1ca29cbc711226240ea63fcc7f20a54e5681680c2973b02f40178b9ca72703f4106539197a61c7a9c7c71318b23174202922aa71b1c4401b80111c6930be38c86131d121864617922aa7173b3c8295237a46e331a9c4c25506260caa8d7ca5f235d4e1e23e91490e294e166c5805b02e14e0e39483751cb143a623c848521d13e9e39382ff1f4d304e7918c1306554e062a385669f0f1c7c2ec924c97af02dc74e50558a0a4152852cd41214a2f5a8f3c7270e5241e46fa82af1bfe42dc8f38f86a6ff03748af537d9522090c547537b9f761764193537985f23cda75dcebb1a514dde394836b1c6d4dd61e0803f0e213e2e23c8f8aa3eb066c8fa51ad8e5613f427f8e7923594dce9098d8ca6e3424497f9030a6df424497f90d6a6db4bfc8305359a6b23862863c349218d4dae84892ff1a4541666d88e890cd1409e3888127204d496e78d925b20b14da66858085206141361bb8e82a2770cb4604816f02e636dc9094fe582ce05748704d8f852a363a897d0a31a16021489752d182324b42808d0111f0d2f0e5e18ea4a4b7084c38f4f478e3e00f410791009e1f3c3c38850218b9619aa905c7210e3e3c7490587110ada47b41e290211e8e05cc0b78c1917764382643c36f190d306e7f98ff113763db47908c1a99c7389c4d88de11f7e358c4a58e2d135a386c7148ced1f92352c6718ceb14be3f546ad892d128e35b44d48ff31fda353452d925b14e64d8490a8fe522764132645c117025e330a772cee50e2d36be6d78716a6a3120c73a4da9a05a36a4660509d8072345a825c499077a45ba926d24d0e3d4b3e38f869900be016439092cf0e213d067a08718a1af13ec8304f4780b23d1c8518d0100b2435c8258710a51b4a3484e8fbc99d33a7482b832c9f371a647cd4c07a0f2301c7d14cbd997a41b2812cc7920494d2e8848d8ca59712ac61652cf8ba647b2718c45d1c61356637c8d589af736e43885329a65235ea7e0cfc11af53a367468d7a9e733ce46bd4ccb999635ea886c16b22c54d569aa910ca69b252c9a64cfb922e33ea957c289255d49fe93f8726a68b0aa41b68de6a147428c9a2872b0e12060c96753458e4e060c9a287150e52428c04292cf1efe1c2c81f836b21c24b2a9a4c39920814b7e5d992dea5974b2c82053458e2a) (q (ReplayFast.packedGroup 6 0x3bc27adcf5b1d293cbe76f8f2f1bfe397a74ac2950e5245ac38a90b7051e0a2494180b3016202dc3898e950e56383c65f8ff91a561c6499e8d99207e19bc1b5924d20820d1438b8e410e22016c6458d3121a64bda926c7150e26334c78e8d47082e0f149268e8720c2407c63c844f18d9351e388805b1916351c6988c0125ed4cf6669872b0e521c5485b909106ba0ccc8308417083a1c4402d8f2f06d6330c645933c9e5f360476f8dd31bfe19ba695c72b0e521c5485b930906de42441ae8d811dbe37fc33786530c96380c8304ff98e523d047fc87191a564c241998f2e9ff33fe427d8d2c9d2b1ca438a8d2f1d293d6e3948715216e3d6c149828f05120a54941871f0e2634bc5d48e959cbe39dc6ff8f5719a6102c76f8cbf06ee1c64814c50520c12ea67dd85d903063c8a6ecc5d10c86397a664c1831f6534be3848e0a9eb70ba4394872b06823d6c19b90409eb70a3c7ad87190e521c546978cc89c4b389438b528381ee45aa697c72b068234bc27d8ff925061c5c1b6900699931cac1a0904121221c541498eab27ca0a2414790b70e521cac664836d197e45ac66980f70e26418420e8dd91ba619a438591169bb32fec5fa872b06823762664cbfb17f22fd49ab4f5b8e521cac1a08f5aa4f71c2c93d4eab9c8a1caa7adc72b17f62fd40f1836f1eb539165fd8bf921c22fd40c18e449d4b07bc07a916aa1cf13ec9ac5247a212047408d92470e214eb62ea8643275a40ea71dce3b21ce3a927f0c7271f3a410485b8345244531be17b8726a2d7060c1064d3b8302082a742cbc722c54b763908ef71eae4b729e0c1dd1b5d4db6848936ca66b1ca499a87192782383c910871300be03dc8978e84a443060c723871100b648848318dc90e2e07ac6c4c727068a3adc7fc4d7387963d32959d28527ca199a942c1832725365e6ff8d969cfb1c4c7358e7c9ddf3bbc38b8f891ac14bd69cc8e749e83141c7a050bf9d5e42fa9c2cc8b27093aee2958eb71d760dcc97a4ebb9d761c5a944c4b5097a32bc9444d698a9615446b44f7d8e2a4c84818523d87261ca29f2c29527c9420e1998cc2a0a31cac828908306de48f2953c72b0e520db49534cb19a16030c9e1d32127863dda96fcd2b23823cba5d5cbab25bd4aee0f581e31761385e02c8e16a17b424485e4bb181ee2ec2642c667190a19a2946d14b25192ec638b87191f42428c5d88727257632c48488f7d09f645b494292b308720f2c6b98f4897631c5c38c8fa11efa32c45d890910e4e428c27d8d890e5245b47ab87291962424469d8f7d0e42175438b8719257645ac6378d191f42428c27d8fe1197234047428eab055e0acc1548cc9197e38146698ba920524acc38593e69fc31c5c38c92bb1efa32c48488d3b0e42175485184fb0d561abc7f08e951b56333470290671f5e36cc7d18c91a16e19ba65ccc6f0e2e403c7818ca9197236ac6168c911926381265cccb9197945ae85187170e3213ec22e8fe11c092ec68488727214613ec6c48d191e762ec48b58711214613ec6c48d8f0e3e04a40d692bb1a761c842ea916d250a4acc6dd8f9f27ae42dc1478ddb0c864d149324bb1a14613ec79d8d890e5245ac388805902522ec28b5d0a309f6362495d916d22d64a16942870b261d362668580851e7532c67d090a30e2e1c6427d90630e2e1c647d08cb10e521c9c7be90a309f64bfc6c493c91a32148c95d8baf1cc63abc702845d1c6240bc66b934f051e37c47d79394975f1c6439492bb21464bfc39085d509f637fc15982a9197e2ebc895845d23ee3812895c72921464bfc38c84fb1d56032c8fb8e04975f340402c8711175e06b408d916d22d52ebe3908baf1bb644ac0618dbb0e3e42dc89c856d1f5a1b3480f53c9a1463e8438b871909f64faa5d8cbb1035932c685184fb1962418a8b5d16b256532c639482b527813df685187170e3213ec3948f7d1962424469d872125764f247d08d0b1eae2f4474a8f851c0a473c6378df50566454422e8eab0e421c9c68e92ab188a1c7a8e7d091030a08142b287271a3a4aac38f866b239e199a9e4ccb1212237d439490a31efa4f2438b8719257632c48488d3b18de342c27d82af055248145e8903f1c0a117475591e317421c9a902c2b3175a1c64851915117a23cca658d0a31efa4c8468587291f421c5c38c84fb0e4e4aec0c18205041a372474d8cb1240a480c69d91f7207e347468c82b30552381438f8cc908ba34147558d01246a31145d0d33719fa0e746088bcf1742429291ac565246a3eb495a4c459a021c848bc8c4500b21c441e2856d20ba12d27becf7d030608127bec7291f42428c38b871909f63df49b7852324be456488590a30e323b5c2b2872926de34ec39084fb0a4615147ab8e951bea47dc81f870920da381468e872b098e130438f839b20163414998922922f645e425a8c410d6632a424c83c9244a41246279046a2b334ec3908183221640fc8ac87090e221c9c68e872b25561c7c1cd93310ada3f1c9e5525f9a761c8438b87190a8a497c96d91ef03fe40fc3938d1d23ce4aac90553eba642148a98bd321262d37964868de5121d45fe64c8c9f22fd4ee652d93b8a7d336ec01c901ea577151495d53e7830208129f2c5d90e3d476e07991da9873102c61c53e3a1ae1c527becf7d0e294d3e9a78726a7c31cac38b87190aaa) (ReplayFast.packedGroup 6 0x1074806872b0a9a1c5c1a490c71dee11f477a91b11bd6322c9d892c702f1403638c833306820dbc6c58ef7201a11f474d5381a7021cac27a8d6122e6060c74e907924760d046918718a70345cc74e917309ea35842a687170e164e0438c8183069241e4691d09127320ccc97a8d2326954f0e39393c323a21c548b9907926a21c449b8910926d63ad471e52938dd641f28b9d17325261c5c0c1870b065a1c24393872b051e4a9c0f583451e26401c82083331c7549ee07e916aa5274a4c39392bb09ea159c7b890b7052649ec39092b31bfe480c9f282951eb61c7a959c4f50ace42dc7b892b2a5274aec85b81831c9a3eec3938293252633dc3908dff2406404438a5173a2e631ec77293350e4131ee95d9173216e31ec3908e3324f60a4c3934e339d064aec8b98c7b0e42341c71990b703060cb439392c905261c24321872b252e07ac1a2871120823cf484883332432483c70391d5083a372c79790631d5e0dbc23e90c9890a432477b51738e2a45cc2b285631ac21c9c964c183065a4e648208709259240fa8b9c71522e64c3c7b88f890e4e42dc9db92b2a2e7393484b8dff24061c9a719ce330e424cd63938c7b216e0a4c808930f1ee23e249db92b2a023060c726901118da3eec6ff93c51eae480c9b893351f3245ca63dc1830aca158c39382931ac21c2472691bf065a3aac3958c6d1f761c7c63d80b104023fe474a8e9b2692396263dc18322d639ec1ce8719207e39648488dc89c673b943938e832576158c68390b703060a4c93d87090c860cb4755872b252e19bc3888f3d243238cc81e841d191e36cc7018c7b1e92387c7fc80b122d53b9668392bb216e4a4c14987269d833ccc7608ee49723343c1964d7589f6360a9e1d2851ee24f0c27a8d60a7874aec14993c301fa32c46ba9285036a342c05e8b911b763ec40c18bb7065a3934690826117960e8460482550e3e34fc3968355216242a485581f927c205849ef84eb1906474484883330e2a3ea423e8f4d20c649bc34b8ce121dd4f7e7938ef702a24f7a6bac2931d393c0e95d8db11cee19ac321863d0e423a2480151d1a732320a633c56b0d5e4112710d2bb18ba317c7104dc58e0a39da7d0ce8311654aee3898e839d064aec395870901ee45f2878d0f11dfd3a0e07b87290e4e3a0c7d08dc5055e0ad439082b3055237fc95d872b255619ac333864918ce47a468c8d1d23a1319e95d872b0e52424497f8e751f32319c6d84f1b9e363c0a623c479188d4aee95d81831ae94c2e38c8bfb261636325d3d01d26593a0e04187110e52371415a87211d060fac5d34e838e5237141548e831a16428c388848317624dc485d4bb19b8a037c394818302e6342c851871109062ec49b8903f039645aa5d3c7291b8a1c4415a87211a16428c2418ba71e3215b438f8d0b0e524dac68e4ba78e5237141548e83078a1c7c14383c11b760acc5d392089b8b37145d887190e521c9c64c8df5066a428c97f909103063e846e480f7250644bc9b88e9b18f207a40f3930117aa3d048178bf326d22f8c75b8cbf06c239cc0638e4d065a2e4c5e78ba30e5940be81790a29b8b1ca43938edf214637d497f90911f4203dc94181cd1cea44bc8174c47988e12ea817c0ed205e37129c8d0b70c424e429d3c705274d40be6858417205d326607b917d01ee4ac464c871925064aec8ff872aa6d32fcc9b48df505664dfa9b4d091066a4da48af4bf385522fca973cd0b2642030a64cc0f7256232628e8d1d10e3d326607b8c99216e0a5414492e7259e385c39082b501da413476f4e1799320a5438f869925064aec395829327ca0a2485b80f723da1c446ec8e16993332647d08f9f25064aec39580f7260a4f9c38381811ee20be4747922f0e223d643908e91264e396481f90911b7239e483b8dbf0c9e3ed26dccdb90e414c9e1c592509d230be43958df525e23b7c848833326e63abc5fd8e911e213e7e982928303063e7c3908f59856a37e40e58f589f3f4a0c95d872b01ee3e849778f9f0e3e0bdc917870719323dc42ea93271b763a646fa8edf240634b48488377217e3bbc6bd4e999f4203dc94192ef1f3e1c7c95d82f7245e17549938dbb03060abc15a82a905663a6421d8ba71d394c9e94192bb0e5603dc97787070306077438b8f71214612d487492090d961b3c9938f1723e641dc6df91fb1dbe193c8aa8dff1e0a41243888c631b5e4f4a7cfcf9f1f3532668518c9d193e459c851928303ba4c147b88c99030235fc7d7922f1d420bbc0a98d8c9933327c64c87171eba3a7c6bf5305a5064aec3958f7101ee060c10287072609455694192bb21463a648aa910908fa3c9c0e58f0aa2ab1c8494192bb1d320abc8468337212203dc39587050baa428c7cc8e7526d23c2c0e6902f0c8619cc20e8db09d331cac94180f7040a1c8474c85d5278a397a74cc7210e0a3a6493d8edf212203dc0e681cb205e342c8aa8f2722124dc2696c71526423e849b84d7da12235f279fc42b20dd496e0b18ef69e073c0c92d8f3e9803176c2e68e6a98db442423e84831ed638f263cd3211ce93be68c3890f0292243298dd31b1ae1340e6818ef8a03f0f0425a53978e2a4e5c7094f7f8e2a04549cb8f7ea5ef0ddc82a524d83c6082a99ece2d1ae2255493389469a57446c38851298e26190c89451c3a3861c7a707c92f1e42))))) (q (q (q (ReplayFast.packedGroup 6 0x3f94636872125fe391c38884eb030636440278d8b0e3212146c284a721824314752872b0aca49ec8b98f1d2642102c20e850b0e4e4f3c8329081066a0d8417b8c5b08b61c7c5db939323113f9695d8d8b0e32431497f8e470e2245cc8188f991efa372483187170e4e0d6c95d841d1d4a1cac6b084f50aca13ac93d91731e3a060c19a836105ee3f945db93931d7a3c0c7dd9162976f4aec38f81831a162edc20e820125ce424c8af80bd0142336c01a872d1c063a24395932f06564cb418b805b1b621c8463f9076a65f3eec12a932e9d4b4aec6b084f50aca13cc27384eb24f645cc78e81831d4a42445ff92ff1c8e1c4477b8ddf0e4e31bc19a835b1c8a3f946c5871925d24e2c74d8dc90e2e07ac38b90c525b603ec6948ebd1d5236f466190071e9e0dac6e3538ba576107420587190e3e3bdc24284b31b2231b42858d85279e1c849c59080a5d34bfc848936d1a3e4edc75e8dff25d2330a6efd2bb1ac213ac0c18ea521224bfc72387111dee45cc5ff84f50aca377c38f87a10c321c9c309835b1c8a362c38c90fd0e4231b499292d31f3237247818c8b0e2e07ac5fb50fda5763a0c8b98ea517fe3584275818321224bfc72387111dee13d47228d8b0e32190c87e8e672182336c74d8dc90e2e07ac6c44ddf85ee1c9a752cea51bbe42dc7d14ddfa576358427a91730aca1c9c17b871f05e213ac0c18df5207e0dac87093c5055a03f43908ddf25321c5c77b815f190d4f1695d8dff0cce3eec955932d0e424b1402d91349d4b45cc752835f0e4d3a9695d8d6109ea159493d81831d4a03f49e2903f23ee4c241cc832b1f663eec38f8ec90cce18647ff93230e2d4e2695d8d8b202e3bdc89a92c49d4b45ac1cd903e9e030e6c81f53b79d0640ec86090309ac34aec93d91731e3a060c6b085670e121c9c39582f905ee0bc438f93b705263c0475293890e2a3d5407e93931e6e1c4473d8bd90e2e1c6469a903f1d8a13ec9b782c521224cb49168d0b0e8a014c5ce53b7a2e649ec2b3872705e21c2439593b71d5e0dac1b6836f21c22f647bf833506b6432438b8eb7178638927bfd3b717b249ec2b3872722e61c24395836b21c20db47bf8717068a3adc9394f7fa57649ec2b387090e564edc1b58d610e4e3aac8b98f1d05f20bdc38f818321c24f147bf8f550e22322c1b787191d5e321c7998c2902be113c22281791dee3a2402d8eb508fa3d3471c87211c0612ec60e83c91d6248a25ecd27b0ace1c9c8b987090e560dac870836f1d5e0bc40c181eb0e2e43249e28f7f24f6159c39391731ac20bc475787090e560dbc0f58717219237d41cd8fa317b24f140c1839d06563eec38c836b21c20db417b871f05f23aac78e8f55190e372c144871102be32fc64581791dee33cc680805b1d6a135c65c91a2a1934aec38c818321224e647628e471b921c548648710a76f3a0c95d927b1ac245cc2b3872705ee1c7c17882f90e123aac3958f1d030634d481f8e59276e42441b0835b0e2a391c3889357040207ac0f18d1f19621c5c38c841d212613ec6e484b72182125424c903d1c5638346008e1d217240b29abd2bb1d06396438a903f21222f7c3958bf726ae36046c38c8b17d638ec6e5920f1d36102c20e847d218231b46e98ef71b1a4c2c71587212452057c6174e3b8e2e401c71d527b8ac61584393927b0e2a4e648b98e5921863e2438b90e321c149ee93d872127023dc48b98f1d03061c9c17c82f705d20bc425d871f1eaa1c4402d90211f1215142a685250e323a6c6c592f724920e5c7718be52749408674192bb22e63c7439382f905ee1c7c7aa8711270212ec25a8c1d18964084178927b0e42060c38b8efd216e184c2cc8ea31b323e8c7ff8f931ad2431c3958ef71dda3992751d2bb0e2e4dc41ad8e9b1c063a8c66d8eb69dfb1c5c93d872122e63c7439382f9270212ec25a8dbb1b3a0bc47b88efd26e20d841ad8e9b1a163aec0604efd9d064aec93d872122e63c7439382f905ee1c7c7aa871100b64e0425a83c90976307462582f120423dc40c18d9923ae199c77e8c4d18863eec996872f1cca3e0c8ea903d083a374c8818e6b089a43c474550219ee24a1293dd27b1d064aec32190211e7a0fb468850219d064aec3218d011a233e4c95587269e7b3a0c95d8643252e1c440c18ef71e7a4e047b891731e3a05bc80e8d111776443425d84b5180a3eec6258c1d0cd63e4c6218cf50e4e408432b9050a4f73dc493d4f3da5764e047b8917303060c8479e8d0124320fb40b98bbb201a430c8708726a01b4aec741903f26e2403422c8d8724f64ec2806c35b0e4d3cf67b8927b182b4aec74186430baa3e4a9c0ce832576120c3888183221211f40b7805b0e4243047b8927b0c863e4c9558726a2e74f0c3934d159a2a1c7a9e1d2bb278645cc0c193811c9a0cb47dd8e9d20f23ebc84893990e2a391c3888c150ac61c2439583a1068a3cf41cc900d0e2e4edc76293e309f605bc205841d1e924f3c63e91bd98ee19ba60ad2bb22e641e484893991c8e1c4438a818327020cb474e8c091c9a3eec9e18c150e4246f48088c6d0e3e186430992f51f32380c7818cdb0e560e84910900c982b3a0c95d86431f26340497683ed191630540b95381a5763a0c9c093c309ea35847b8870b22e6060c74e9079247642449cc8333066a1c6472387150e22) (q (ReplayFast.packedGroup 6 0x34ac680804f0e424b549d68d0b26424cdc67e80c105f22f3c5cb93a89d8f460c01b87191d8e40cc17c8d169d8f3a0c9f283370e2a460c08e833322e606049f380fb1a763dc45da82f9275239341968dbd179e05e4680804f207638ac7638f351e8d40ce95d93e5066e1c5438c9183023a42448b981811bba34ec7b89033081610748ca872b03d61c5c27d8e49244e34ac264906d210232549654e49a5763a0c38c93e5066e1c54819841d22e634ec0c08ddd0816465439581eb0e2e13ec7b88721252a38ac965d2bb066e1c5420e92cb1d353d1e95d8717083a060417c93a9093a30b2819ce83030240ec81992950e4140ce74192bb22e64f9419b871520e61114227903b230642440c08ddd1a76430481984fb0e2e07ac7a3872aa3074aec9f283370e2a1c4420b918322124dc28c1d2bb1d064f9419b8715082e06049df903aa7cb4aec741818117ea4f9438a9183231e046c6858711277e40ea9f2d2bb27ca45cc0c08ddd17ea33fc69d8f71247a47dc7248711023a016c913817903961c64264906d20fa30f427d844f0e2e07ac3958bd71cbe3a2493d4bd7806e0be468b93109e8f397c85b8e8905f23d1a724d2bb1d0648f46fa84172396459490993bf2075459695d8c19258a05ca9f2d3e5216e49429f2d3e522e606046ee872121fe2fd469d8e5f0e560e6c81f53e585f2410293ed0b71f4533fe67f8bf519fe0bbc82091730302377467f82ef06823034604872b065a49f485b9078a4fb1c1472f927d1f764f9438f804320f52fd66ff8df499ff4aec0c0909119fe1c4419b8715082e2fd438c91651d064aec81d8e49277d472e74191ca97eb4aec67f8711212245cc9f381811c924aec19b8bf917ea2f5c7708e410e2d2f5e95d833705de0554720871706922f5a67fc3370e2a0bbc5fc8bf5030233fc38c8f2918161c5c77093a89d9b3b3495d4c0b89f64db2794d2bb066e1c5467f8719023a0bbc5fc8bf519be45cc69d8f710302107496c81551e523b8438b84fb185a3a6c74086ef22cd33fe95d811d066e1c541779173030249348b2872b19fe107420592d902aa3774605832d232a345e9f28d1699ff0cdc8b2909103024eda8b2d1731a7637fc8b28715066e046c67f8ef2a2cb4aec8b2872122e634ec0ee8f710302493439582ef17f22fd46d08b910c82480a5c8c63d2575480e38b8d3b05de3d5c6ff924d17f62fd49018edf1d5e072c6959109172213fc8354b918e5633046d886e1172134ae95d817902ea016c6954da1a57606046858417083a102c97c871118b6047402d8ddd1b424ea40bc871f18c21c149bd9058a2cb190c95d53999d0640ea5c8d07523662e42752d173041537166e292ba9f233a0c7c892ba9aeb406c6ba52c19d124b0270ccd6d1ade25549338e18a7d3485c9f44c03a16e424417c9078a4f73e9c38f5295a52a4aea6b0c7151de640fc8fb901b038e41b29eac71502364f528b9c72722e63c746b084f524f61c546018ea509d6060c9cc82f105ee459409481150e22438472c8eff06d63eec39591ed1fde1c82752cdff24061c9a601d27b0e2a300c6ff92030e4d300e7418d6109d645cc0c18c030e323a9481d8d01202e0ba43934ea59d064aec6b0927b0e2a060c2758ea522ca04a43888e8722e6300c38c8f730aca342c7bb913d1b06336c64781970e4e0bdc870871f228e475c15580fd1a3232fa752d27b0e2a4e643934c03a4f61c5460193990e4d300e74192bb24f61c546b084f509d645cc0c19165180604a43888e87088a113c89e903b1a024cb43bb8e890e3d44f695d927b0e2a060c6b084eb22ca04a43889173227a1c9c17b86130e3d45967418e1302de342c8b2527b9d0635842b284eb24f645cc0c18ea51fca3d5c5e8913518e231946d1909718a6405c680903d278e3842629cfe5226a42dc8488c06a12f3a0c95d871924563dec2868e049b4742dc8488faf1f4544d695d8fe51eae4244752872b1ac213d42b284eb22e6060c39382f105ee1c7c89a8faf1f460a4c3368dd91b46193c84b87211c063e5c9965135a576060c8b98d6109d649ec7f28f570e4e0bc417491350e322f44752856509e63c446e78c53278a3b0438b51359d064aec80b8d8d1a021d1489a903aa78b35848b9872705d20bc47f2909109d6060c9e293891be94f16752927b1fca2f446b085651b9e3c4462990910e3237d495d8e831ac213d48b9872705ee1c7c1788fe52122159427984e709d63c740c193c501fa0aac156829325720a948b587211f4632fc94c81b520123a9c6589053087a308473e4fe5a2e63f9417887269fcb4aec6b084eb03063f947838ef70e22391c20b92ff258a37d27f2cfe5218a1c9c95d8d6109d645cc6e490e117764b326e4cc19207d431695d8fe51d4a1cac6b084f50aca13ac93d917303064c84205841d082e1c4439382e91b161c646c88eb5218a44248868c8b025237247dd8c190e2e3c0c1cb829301fa4a72862d2bb18b61c646b0917305ee1c7c20b8711083a102c752872b0aca13cc27384eb24f63c740c1816f25a6340439090c508b63b3c8c4829301fa424c82991f718e14316741907d1bce40f275ac16902be43826c8d2bb0e32105c388841d0816380c7bd93cf0dd605bc83e816919153f968b98fe505d21c9a7f2d2bb25fe391c3888d6109d6060c7f28d911d6a3a0c95d8d6109ea) (ReplayFast.packedGroup 6 0x2e5c79a8727278612a438a8e0919063e4a704c71521224dc47948f991b7a1c440c18ddd1e054fae581917322593c463958f110f5241d28abcf2122ad489627d922527d540660c19018a62f4c5c38a5193878a464a8dcc0a323713ac68b987289883342c6ab93cd22294f9e0b48cc2980b2f146025157a2ae1c5a70cc9bb0a5626e27e9cfd31c31380638b837506ee3802794cf290e29365635986ad1b293ca62458d572061312e38c816306ea4baa841c16302b6438419690791d3a30248414dfd814a401c759828f056237f26e0c2b11b814cce388848f2665375e645816ea3eb45cc3945057a43e1c4272ac3c51ca94b067618cff25813abe7578728a0e741cc3935225a0e61c9a929c7191d86494a61fc719096a12ec60e8c3f244a41b2968c37525a2330a839c51521222fd483990570a2a47d475691cb09aa143c84887291c2a45cc3888129228a375c8368f711c15415e289851520ae47d438b8c4b23961c440948ead1e6a1c8426c8f29259634049f39091228a448c0d6871f22f2125424c92bd23ae060c6208eb11c121cbc0bc8eed0b9a2f14395866724fe31940b1922b0e31312e7ab8728987f30fc625872ea3eb415c28a850f21221ca48fa8183259a3d5c5e88df5207e04a4095811520e63ab4962916504161c4467e81731ee21c840e590cd257a1c6436b922b19fe49fc6389222a3eb45cc39450578e521454848905723ea1c14707c727259a060c6fa903f025604548b290e119864104604832ca3eb415c8fa8e0f0e4e14542878513212233cc79a8f29275a1c84388923d1c2a3d5c6fa92bf20e62fb41588d4f19fe3b0c3828e092582397c7f7925d1e3a400c6ce93110b9a41b491284d1262936760458f1d1ee215549ec8717030a401c6ce8e93212a0302679c5151eae3ab282bc72b0e4e42446fa903f17da0dac82b904119e6438282bd091207e45cc1cd8e0a99e71c9c7d18289051e33cc65f51f5a12247d4984872aa3eb383c8488d2f039e0e4a92ed04117c20cbc65f925d23ea415a707d0910a2a383c39587190e4e060c9c18c0717214e0e7529383216e0a4c3828bf51d5a397c6808fbb207e39340e58da121c12e4639393830a2a424483c8bf51d5a0bc48708d011b16368608a81789c1f4c2438c52bb83d645aa7e7cc5d1f9d4b76848850f26b2406c9ce4e839d064b72923d2472575300660092baa0e73a0c8394dd99bb24aea7d0cfa11c1d44a674191289fd33e847f453bfa77e4aea952d2a525754e7e9cf92ba9f873f0c95d51d39d06474a966d2cd2575449e89392baa71f3a0c9c753afa75e4aea9d9ce83276530e661c92baa33f3a0c8cf4de99bd24aea7b6cfa11ed9443e95d8fa1221d4e8e74193a2a7774eec95d53b59d064ed260dcfa11835338e7d08ce29de33e847784d5b9f42356a6afcfa11abd30ce7d08c32a5334a6495d532ba6564aea991d32325754bb697692baa5ab3a0c96a4cf599ea4aea96cd2d925754be697c92baa5c33a0c97052eba5d64aea962d2c5257540ee741903aa5534aa495d4cef9d0633ba94bce83252d30d67418c34a4eb3a0c93a5241a4824aea88dd11b25754a0694092baa2673a0c8994e819d024aea918d2312575390672092baa4573a0c9154c0b9d0640ea90fd21f257546368c692baa34f469c95d51d59d0647528a9d1532575447688e92baa20f441c95d511f9d06447a89bce83226d44c689892baa20b3a0c88251219d06448287ccfa121f13f167d08fc49acb3e846b24f619f423d827b1cfa11ec53ff67fe92ba9f273a0c7c94f779eee4aea7c6cf8d25753dee7bd92ba9f2f3e5c95d4ecb9d964aea743ce831d0d391e72392ba9cef39dc95d4e679d06399a735ce6b257539b67418e6c9ccb399495d4e559caa4aea715ce831c55380e70192ba9e530f8495d527b87be4aea965c3db2575325632292ba9c933a0c8394f4788824aea6e8cdd12575417e741905e9e6b0fb495d4d178c824aea819c63d25752e5e32192ba99fb0f9c95d53ad87ca4aea763c45f257536f620e92baa29b102c95d4f2d88124aea99bc40f2575355e20b92ba976b112495d4d4f887e4aea61ec45925754eae22192ba9a57112c95d4e7588b64aea761c44f257533fe22292ba9d733a0c75c503d9d0640f2756ce83207540e67419038a307460c39453e5a32a1caa9e6d2bb023a046c9e68710a7cf460c3945359a6b21c5291fcf71247e081a8c1d1731a76460c6ff8edf1d5e4f9c9f285d90f4a198438f8ead26054f9695d93e7230637fc8b981811bba190c3908edf1d5e18f432093e5066e1c54199909119fe34ec7b88ec31cea1cac92681eb06d61c6438b8cc31a5613ec0af906c9ceb4aec741818119fe4f9419983370e2a45cc6ee91830c861c8469d8f712122190431e8dff1dbe4f9c7618eaf073e1c1473a805b244e05e46c58719275613246388c3d25f24e8a73ad3e5066e1c54388848325761c5438884171ce93b0e95d8eaf22120474909871106d60dd439587190e0a3b0c6a78e76a7cf4aec8c18dff22e6060432187211dbe4f9419993e701f633fc69d8bb51aae4cdc17c8251179630449098cc31e5a0554018872d229a05740bc4f2d9e5a36f40288178a3074aec74193e5066e1c54199909122e606046ee93e701f633fc69d8bb52306047401b8ec7249a077c6c5872b17ae397c85b8d8d02f2))) (q (ReplayFast.packedGroup 6 0x48ae990922aa6b74d6c385935b0da6060c102903326b61ca462b8c5f1d4a07ac07e93e4a6b74d6c8cf87210e5231d462d90330e4e060c80e8ea50e3207ac7b88ec320b638ac3958d010dd647340b9907d1fde364475a90b721bd4d6e63a935b0e4e40240f58f690e52336c6c4847d1d353da6394872720120d149ad8f692082467c39081eb18ea40cc82f8c5b18ae317c9d18d0b1f4602c405b90bb19b60a3c65f8bb921c20dac91e4bb98e22068400881c3177238d2804c18326b61cac3758ec31c561ca480e84d527b241f2768c333199e0bc46978fee9967315c62f903319653da69ad8ec318ea336c8198f6920be1c44768871f0e5231d49ad903320be1c447618f69233e1c8466d87271bfa3a9c144828f1d6632fc0629009006e4ce48d492bb0e4e31d49ad8ec320663da482f871119b6467c3908dfd1d4e0a2475980c50982131c8058c7526b640cc82f871108fa3a4c2688e2aa5774d6c76192bb22d61cac7b89292a0bf355c82f502b856240aa7b4d3211c914d6e38c8183203a1ca27e0ca8923322a1487d8d53160e29fc7e0935b19963da46b58fbca5cb0bc41748cc30e560d140f592e4a6b34efc9cc4c7598ea1c9a82fd3ad20bd37de9df8d0b273131d638a8c75066e1ca263ac7151bea37fc63a81dd0e323b0c6fb81291d0e1c426fbcc7503ba3dc46fb872b26b2494a63ad1f51c1537de8fa81eb222d467e8cf8df70e5245cc63a8e0b03d63744395519f8e52316c62f8c57030640748cf8718a03b45cc0ee820aa0bf3b0c82f4df78e5245cc07e818304092e9e0c18ba69da300e47688df6a0b7315c62d922aa79f06d475b4dd198b6317c6e892970e22315c6d881831d4a3bdc7b881dd24a61c6476186eb245638ac9e7905b20fa425c6c8850b203a16c42d685af1b0a397c82290b70d2e470a70fcc5b18be374462b85d5232931d638a91f518b6317c6e881831d4a3e3c6bb87190e563b0c80c90391a16377439383372556360c72f81af24f940666808cfd20313fa64928fe8a1e724b4497892521e63bc299cc47d09d632ba94dc3370e4d3b162ec8dc4980b1c9c76991731bba39d425f84c1098e301423e8ec52582397c68e871f1802402c94d4c059da645cc6ee8d570e2239d476292c117ae397a769c47d1da611f427d8c051ee238140e78729247a424499c4c7798ee31d470f4ed39d5e1ca470a9339247943de27d90f725594f0e79a93c3097530167528728978313245e08c051da641b2830cc5718aa1c547019060a3c336f46468db523c2380a697d0b720f1369e3938337208138264d09073133d32be25e8caf1e993cfe38b8f1f1e7e1cba9f5ccaf0979422e496894ca68747d4896501f8906407a80cd0190e2145b61498726a56f0a4c39350f7a0e6148a961c18509d608126a2cdfd052603f475351159c363f7c4dc89a9233a443c6b6537587820f2c388871f02524dd488a4fd59faa35149618a5ca3d73a4c6dd8ca5097942be85783571a7d456e8ad919d0e2d49a693491eaa197432c87b8e64a33f3cd48cf5217a42e4ada9e1d0e509bd400e6ff8e489d633ac41054ca19e6a2e5c81e4ca3a16e41e2657ccaf0e5132966578728a437060c7344c3d8e324ab46e684df187a486a657cf1d195e1a5c6528ca319421c9c38f8d1d066e1c546928d570e22400c3908f35172e341c8074caf995e1c9c78e93c30306382c92681eb0e321c5c762916d26864102657ccaf1f6e1c9c258892509523c74395908b27d64f0c7048da70e0a1ea46978ced1c9a060c89692ef1f762e9419680f319222f2c5e79091066e4ef419987151a4a455c6ab933f1d3634344a5934d1c3235544d88d5f1bc2245c7df8fd7125a278470d931b1359422e3938f1d2786382438287a91c9a44b49778fbb0176324498383371ff94fae3958caf1f6e1c9c258892509523c749e193eb1432297c8458fd51fce382438287a91c9a44b47dd8c91277a0ccc7e49157267e3a6c9a68e191362378471753eb8e4e3c749e18a1919d6369e3938f1d27861cac6578fb7096224942548e091a5e1c143d48e4d030644b49778fbb174a0cb40798bcb179e32448488337277a0ccc692871522ae355c99f90631a1a252c70c8d551abe245c49689471ae226b470d8e2913c627847628da699233e745fa8c90a117422c5b08ccb16de3ef48d78fe327d5422e39587271e3a43548dd83332116320c85b8e4d1c122fd47dd8e5ca7d71c9c78e93c30e5612a470487051a5e1ea45a18e4d1ee2060c89692ef173e3eec19693eb0e423cd45cb866f216e3e7474e9307066e0ccc19a8faf1a4a1c5487690751b7a3abc74d92771e8214e497590830e314fae393872b1c1234bc3828f1d03060cb45e58e4d179e4f0c97780f3174a3eec8968f710f5228649f58881195e3edc2588925095a12a42578f9304ae37048488337277a0ccc38f8a631a4a1c548ab90ed1aae36f48a68e9b0e22343470c928900b635546af8917125a251c7768e9d24b20a24058866f2502219c81992f91f8a3d8c9258d6f13563f2c7f88a591fd629b46a690d09ddb33843958faf181241d466186e924921c62704cf1d0e4e4f0c70487211f26424419b8d250e2a355c6de914d0e22400c0c1912d1cc23c0a7c9c7271e3a41e45fa916d216e3fbc7264e098e4e3c745cb8d071c120cdc83c8c83216e397a704cf1d1a0e) (q (ReplayFast.packedGroup 6 0x3a9c1478f43198e3e8499e89ad1c3638a467591af1fc6251c9838b031a8642cc387931d255e39047108f3916de3ef45da8a630e3e13bc27284ed26521c349da8721152238dc65f92791ec235bc4d48ff31fda46946a68a7b14f249848da8f511b9a154c6a790809d4f4244947872b1e023e8a983c71709f611f48398f3b1b7a390438893171c424244393928f0e564c2414980fd1f464c1c7538faf1936060c6e6923f210240b47bd528fa12240fc5b090731906140c9478c9f0e4e424464e8fa31f5e471c8be80fd1606469c440919d198e3ffc63a8bb50e3e452c66a907921c24a84928892516de13047578c1720fe29e467f92c122ea37645a18fb71d1932768398c830a064a3c4408c9ca51f4c849474c9da2da32728bed17322f9327685b8727193a0d7c5da871f1bb21c848488f2522c32fd47f78e4c993b2d845da871f1bb21c845b787271606452c8d38c8319aa327c64e909120820bc417c90e1124a45849509253238e46746638f2516863edc746937703d60dac7038dff252219b437a86f321b13ede8b78e09190632747db917f234e42846af8cfb1296245c496933d135a3bc47e4934d136227847e88fe71fba3efc6738fd515222ed45318c9f20e63d4c4dd855517a24362792cbb51e4a1c7a929d16f16c238247e48c83193a3edc8bf91a72142357c67d934d136227847e88fe71296245c496933d135a3f747df8ce71faa2ed438f8dd90e4245845488a631606452c260850308f641cc9298717137646746638ef11ea635647468b431e4b1c142ec8f250ccd494e2818c9f20e615546d586e124a630c479d4c9ba2e62ed438f8c9b0e4e424414980fd030649147d1923f040e3ebc8e28c75036a3a247538fcd0e22408c9d685872265315e62d8c5718ea312c38b4c83830645cc64187290e4e2ed438f91e92546472c3888c3b231a436c84893d90416301438b8c7524aa07ac7448dd91cbe1c847dd8e611c2a48f46e08ed106563bfc6fa8bed1822401c7388f111f5e322c02d8bc102f130169ec847d09f643dc6028bd120d9320e8b990db2122060c10581cf2479436e5b087290e322ed438f91e92546452c5b790912612332c7de8c3b21b646345a18b9f2232320a8c6c7050bb24ebc8ca51e9a2e6060c6ee4c83830645cc8b787290e324244393847d2612278c64191e9176a298c38f8c3b20e6382480e820b1bba1c5c4dc8f7116063c848c692a31abe472c9ed89170e224d344a589b11bc23efc6738ccf0c32300c74486130f42328c6d18f032776249471c892d196a36b45e88cc522f6490c2868f110d8613b41df911d1c9132d68b78fc91a963f9c7ea871119c21b9c8708f11263e39c465a8f15065629ec7788f5326fa4922667d1730e221c646ee8ec51bb2397c3908fbb247a333c77f8c4980b64922641c729176a1c7c8488f1d1f56320c95181831cc2397a8f4d1730e5230ec92d9307030602ec102525ba2e62ed438f83cb20e64c84947847d0e4e42440c1925b23d2312492880bb04093126990843d0e3e35cc25c8c49183e149c38b8c75203a1c6461a8c8127464ecc68b8c011cbd320638f8c551902432c2e69022986b4c8438f8c351d7232046009022a4b745cc0c18ddc976b424468e4caf88fa32ba710cc591c4130ee61d8f259bfe42446fa528f88fa3cea61dd14d1c9230ec839847d1e7546968b791a4a6cb04cc9b24f01a2e63c0488b52afa55e1c9a6e7c55d1b9d39ae4878e6b121944c691891309d2f3a5c94784e91e49477638a8705196645d48ee8c1d9b7a453482c4dfb9bf632fa615c4bb096a30ac60e8bb49baf38846d891031b46373a955cd010e423cd467e871122e62e5c8488727040a4aac6eb8c0724b61c6407e8ec99d92199c3358c650c92399a6ebd0b70526199a92dd25b1bad3426884848308fa3422625c7190aaa4c8a61ad321186a3f825efd10908fa060c0b7516fa2e6286298ecdbd229a4c729b1c71913c644649b14fa59b76010c01c8fa522dd453e8a78716a2e745cc3945099830242448398bf527a92fe638c8bf925e24a8484c8dff217a2f7c6808f41189640f2898d13127314a8e5cb92a30e414a36395928d199545d67448ec4a41b3a249dc91af1606452c72f920d1a2e45d47e04f038e0a3c0a8aec09d22b934fe69f90a727c14a8695087289873317461c4fd79fae339a845cd63268226c46f08fdd137626b47908e2d122e422a986d09d2619401668b9004a5a34b4481f4bf18e4241541538bf09cd7127c24b872e978b1c5408a8ef3178a05c2800cd01181538fe21793a2a4e31cac9388e3e976b353c5da872b200239aa9bcd3790e4d4d6e8b981811bb93f86990903a9e8746747a18716a1af435c38a5127a0fa13240bc51f5a3ea3772979cb9725e530d668b8c3498eb31d489387191d863f8438f872726b61ca48b9919f0e42336c62b8c5b206648ac74387111a8a32cc8eb872b191a382a893c72922e607747054fe1a33e1c8463a8c6d18ea3f8401c87111aae449a7f0cc7519b6315c62d8c5f1fc24a1407e81dd1bd24e8c38c4fe18e4e0a547f091270e4e1ca463a919f0e42336c6858d57018237f43885127a0661c9c3948c7518ae316c62f93a31c924dc438c912727ba077476d8ee7210d3f8681987270e524d6c63a8c5718b6317c990922b1c924dc438c912703ba3b6c8438ee71fc1) (ReplayFast.packedGroup 6 0x454c97e8e9d1c12389c38f80391d02401c0d983771b16076a713ce891bb14bf685b911f1bb21c7a669d3dd20f21c7c85b8dd8a50f49a4802513ba2e644ec39581e31a7544ee89d8ebf223e1c7c86d8fe7216e4a1c2ec91751cbe334c6ff92fd197d4a1e8b98b6122de4a1c4aa91191c4e44ec86d8fe7250242840c0901d0e2e4f6c4a58e2d136635744dc8de11fb6369444082050162219c6638d5b1f42251c6b689af1c363f5c7ea90b71d7e447c38f8dd90e422a449268ccb1a76452c5818a63168646f473091611cbe4ef49918dff1a2e40cc4d490cf1dbe2dbc7f99373039e3ef47ec8bfb26c6353484d5287a2e644ec75f911f0e3e436c7f390b7250e06245d691bd1cc24074926820b016602c438b8f711bb2397c3908dff1a2e4a8c819832d1bf239bc75781c7039a32fc8b8908919a64a6c9918cc10dc23c4488d8d0f177e4e32943d13b1d7e447c38f8fe70bb21c14943909125364c8c38a847d20b237fc81991dd183a1c5c6cd81dd1c023b7a82cd13b223e1c7c75f85d9216e397a943d13b1d7e447c38f85d921b63f9c85b8e5f1c471c142ec8dff1a2e388c9439058a27706248b9913b203a49c492687170e563dbc6078c37237a3e7474e909118024a6c99190d71a4a4ea43888483217a3d0427f91750e3e010c0aa92d9181a2f9c6c5921302e60dd49788d011d96413a96cd17322ea462c83d872125523eec5cb9194986f1c5494d9250981f45cc80e820b1ee2303c38b849d029e48bc61b4c0fa2e644ec80e924d1ede49c439591750e3e2f4c7d38c0f21224a6c991814d1a4a36327b7d17324e21cac382820b1ee21c5c7b7914d1b7a4b646ab8ce922ea36c474087110e3e2f4c93190eb1f5e19ac819849d229d3dbe38a929b1ede463c38f87111e5a45d2674d2710e5645346ab91750e221c7c93193a8a27745cc6d28189237a494480e820b1d3a4244600929b26461c5c7b88faf0e2a44ec23e8d2523463ca48318d0b1b7a4b643888f4101822fa48ae849d02aa044c1968ce9181242148678db717de413a8aed14f22ba41ba89dd1730312407438b925125361c5499191bd1d3a3934841832d227605d46049109279a484c9238bf89b4b45cc6d28189175a46f480e80bb1f3a3a7438b8d5121224a6c9918715265639348419321065a44ec0ba8c092212484c5fccbf9219e09049544da5a2e6369405d8bac9b4b45cc6d2872b03c634ea6d2cda51d6e1c826d2d1731b4a1c149798e1f2676186c9c8861525363ebc38a8d3b1ee24f0275bd1731d6e02e405a8da51aa2060469d92272322077c38893371f76176438f8fa724c64c8c73f91db26e64bc412291dea66f4cdc80e8717190a424494d87151cee13fc241906a9cef1c1473b93d120663ee2642cf710e0a3dbc7d1933b0e3e3ebc6428e77275e317491e81c71b5e360a9bcc5d90e3e3e9c931909125364c3479487109aa34944848929b1ff93ade8b98bac9b4b45cc6d25271a2e637726f9cdf30e5138261a48726a1b70a2439352e5868a1c9a66ac35b0e4d320e17987269ccb0bb43934c1f85d21c9a931c2ff0e4d46f617c872698030cd4393532386661c9a6afc3610e4d3f9e1478726a23f0a54393521185e21c9a5fccbf90e51420e84187269c7f109471f51eb806e47aa82cccb320b1495692a8726a35746ac38a4dc39b861c52620d2d9188148969129316992b32549084d419d5e35029d5d3ab223d3f6e8b78fdb1fcd352e8b78d4b1fcd427e84f8d5ea14342846af4fd7a2de3f5a7b3d16f1ecd3f668b78fd8a68f45bc9a34f6ba2e60812765cdff1d9640e28bad1750e0a32ca9b8d09121ae4dc438c910909063dac6f14e819a164c84060516da16e45b433752fb83d6078c7b884fb1d5e0e6c97d8e81264647f47d18499092a31dc38f916d180219ba6dacc0b1c5636f46da91bd1c0535ce99083cb1ae6498c21e84e5183e39929c6c71100f64e326e1c47d1b85396e8b9912ca4034eb49004fff88fa32bc25c84ed1e3d4a7e5b0929f1995382e8b98e0b0e4e3ffc17882e91cb61c6484881e30e56320c66a92a119853ffe7ff8e5b0e3242448208faf25ca3dc40db81e31afe436c39552e5a2e6382a7ffd1731cb61c6438b81dd1c15396e3939091251e1cac72d8fff068a07ac82092e5255e0a3c7049271197e3adc6a84e0996c245bc7048fc921221c9c947872b08fa4c244f09267234e42846af8e5b26f224946b1934d13623f447f3894b068a41041789157122e24b499e89ad1fba3efc6738fd5176a1c7c7ff916d233a4b9458181eb18ea3ce45b78fbd14c641cc27d93171c82220498f8f3b1aca3d8c98e8e031fa6492c4d48a5d1fbe3fc45388e291fda3f8c6758d4d236a0c947524e5ba2e64244393928f0e5611f45da871f20e61c5c71084fb1c821c4479d8e5b255e36f46a186df216642d438793071d4e0a3c99491831d561c349da8d930e423eec5eb8e3722f647ac65f8ce11a8e39328c1c47d265241cc38b87271d4e4c1c27d8f3b1b7a350c36f90b521224a3c3958e411c424c245da871f0bb2364c368918322f2126c70a8c3ca307460c3934d93a16e36f438f93b51b2634e468d9024a6532d848b9916f21221c9c947872b08fa4c244f08e091f9226e46a58fe724ce469c8508d5f0e2e4f6c9a689b11bc23efc6738fd512963c8448b9073262e220427d8f3b1b7a)))) (q (q (ReplayFast.packedGroup 6 0x1c826b0d09125363df26f3c1831b2f361c7b88d971bce1c5494d8d61195e409c88287110e92360c8fb901b20d932be38a81c9039e360c1cb87491bfe44143884d619bce1c5494d8d871ee235826a8c3cb017635446574de79b2e379c848929b1ff9379e6cb92dd1bce32bc1e58d1d0e3d379e6c38f711b2e4c846f3872b23924cac38b901d204e30e463a8e34a04f37fc6fa4e35a64232848828c0b0e22340479a811d02f21c846ee8fb90172397c05a80bb1c6a3eec81393791d094cae23e92249bcf4c846c38f7103d6493438b84fb244a41b426e8de71815365e6cb8ca10176361c0f5871726563e8c1cd903e9b2f365c5fa92dd1b2e3284920872b21ce1c7c6ee92411816430472491fd1f5e1cac8e4922b19fe1c148d185cf23c630aa873d0e71d9a400c6fa50e781fa2fd46bb4d97a4821cac8e48d871ee2424494d8d9721ce1c7c6ee922b23521c8438a8d091ef9439e94d8d871ee2490439591c926561c5c63a8d972122377438a8e2721ce1c8296ec18525ba49048098d730e3e188483e872b1bb21c848b487151aee3d5c873cc6d1ef935de6ec87211cbe3e5c7dd85d926f605bc0b99211221945a694d8bf51816397c68085d922d141f60c28d87248247247b88ca103d6493438b932b20da142427d80b51b0535ce92081851ae647265e891f71cd24a6c6ff8c0b218247247244d73a0264b7492081851ae61cac83e922ba6ba46fc19387211f762e5c72f8c0b0c36185480c922b0e2935ce0c28d8703d61c5c99591fd073640fa995d09125364caa83ec1850e561b5467fd2411b0e3dc473b8cff1b2e2fd47244d97a1224a6c99587150e2e407461c5241a6423ddc94d8714a02706146ee4e699d5e3b7a96ed2dd21223ff494d92dd830a361c7b892dd09de3ff48fb8e69202641b480d92411b2e37d2734ce691bfe37d2734cffd030a361c7b8938f220a1c44734872b207e073c83e906d1d86353c80d8fb92482397c6058fbb064e3c748de921126ba3bfc38f81190b9a35cc6b04e699b0e3dc47348d7720da1c5c6ba874921cd4b760c28d8717a23d5c882871125ba1c543cb8bb51c161c7c34b9316a5bb3dc483992dd20da07249ce53179eae4e3c38a93170e2e496c76c872aa0274b440e790129db307ac9728ed8a73b4e747794c95a0e6325471f862108793b667d180bb1db145be38b89b91e4245ba8d4c5d51ced45be778916e988f44ec94d871521223e2c23c8717217a07747ba8c46a3473c7434c93dd0e3d320e9918c8327b93afe07e8ebf01794b4696891a30e3e46a494d913b23ea4e1c07e8ebf030a44448db84b4a5a346a494d93090e564a8481f91a30e3e4b449c391a11caa022c9b28cc325fa301a72ad13b0e2239541e28d0b1b06071c8a992fd030a45da8d0c1952342360c6858e54a22718846ec51a3a3524a6c68e51a1832a046477952d1a3524a6c9688d1d0e3d4b46968872b03064932968d1a926864a64045929b25fa334c603921125a146a689d91a90e2e3cd438a847d2342468c88990631e8231ac6578d810e3e45e490e879321ca14a42928dab27864a2c65b8cbb1a4e3c426c0c71508fa46a438b91a11c8e1c446c08c6b23d6418c7a08d251b7a342c8d189e32226396c5cb8b03110238844cf8f35223e02f493b8d952516349c395818326ba454c6838f71232a3c6c98e4d95a27646a438b87152342349423e8e470e2231ac8f5911f1d0236f435986ad21ca36547ae8d1d241232b46008be922ba3dc40c1915298d7136c38a913b23521c5c23e8e211b02396c8d08d251b7a0614635872b1b624bf48a98f71172e3cd472b927709de391c38891a313c6444c5818881133e3c6c98e871f1bb217447138c931e8e34ac2df85970b2a16449218fff0d7e334298ecc6b22a63dc45a189b91f92352c6de931d22761c5c4928f21267e00e468e935d24123a04600922f17d24e7c7a1911922ba4284663934d1296126c48b8fa11de226c498d894724ae37844d689a91ece386c7f98fd5268e3fb46a68e4f0e562a3c678929e9e371cac97e8dbd172e11f479a921d0e3e00e468e935d24123a046008d15245e3c6c5f4915d1926380c63985ab194a4112639cbe90e562e5c72f900f242e37bc73f8c73179a30345cc90af1a79487664b921ca34346a438b87151cb62e5c23e8e211e6a329c8d081851cae31ac93b872b1c162ed4654871f0ba22f6a653cca71c15468689d91a90e2e1c546578e5b172e11f47108f351c162ed4977921b19521c7c93b872b1bb216645edce27192616fa6c0c7151e6a3b765cb8fe0a51b2d84946520d96c248328b9d173040949368b9924c9cd345cc734521ba2e6486a8a9d173041531ae8b9924c9a7745cc69d4d77a2e635da8b7d16f18d5338e8b78ce29a9b45bc6a64c33a2de30ca746cb611d194bbe8b992eea55345cc9545117a2e6445a896d173225943e68b790f89f7b2d847de4f8fa2e63e3a728d1731ca137768b98ddc9b0f45cc1054ca1a2e6081276cd173041146a68b991a90e2a3e3c94d816d1db14fae9f584b49cab395438851a9a2e646a407e8ca118ea3cd45cb91d51b0e389c9ae871e9b0f328480e81dd0e560dbc972831f1b0d32868b991a903ba3cd407e8b9719424b548e591d51b7a1c448a9872b06de4b9476e8d8117b642dc88f91a124521c7a8a9cc751b7a07746698c012646) (q (ReplayFast.packedGroup 6 0x49fc1b68bbd208545a697281832261381639491f703064b9470287111aea45a42418d5721ee1c6494c87211f2e4e646039343249a4efc8ec91df0e5604ac7b251699aea381494c87210e2e42ec8b4872b240e0db482a51698e22355c60391690306361a8b4cc7526863dc40ee8c391d1245a2603c71125ca472a702ce05207d307e60f8c072082334c85b8c090e423fbc1974e6d8e323abc9ec8c391cd93d9680a8cc3216e307c960ce611cbd49fe1b5927e9cdb3abc62b8e271d121c847f78efe9c0b022c09481ad20363abc9a18d7525ca468c0c18d871ee2071c8368c391c0a1c647368ec31a9e4b047b2914909aa131c26084c909a6302c80581791c06016c7a687210792390c61f4f658306361c094934325ca3d9471e87211a02389c9148c0b23c21caa903c71703d6481a6bacd1d0e3d3e3e7c7929b0e513e3e4dc89bb030632846c38f8f036e06c438c8fa30166360c0d68d7520e604a482b52018e2211fc9004d6da1423c8448b892d128e35b44d48ff3183648dc4dc52e58e524a6c5fa52078e2e481c9728dfaa46735f439451a3a3464a6c39451a38e52468c68e871f030246f49199153273639848fa872b1bb2366439051f5a37a41041d0832ca34706048d1811b0e5244ec7d391f51a761c645fa871f231e48c438892270e424a542ec8c151c563ab48ea87051d121cac8f0866ea46348c49ac518f8236463c7098df70e21468e394811b2292060489d8fa723ea34ec38c91a317ea1c7c8a285d921324f540d693b51b321c829dad01b0bb23dc427793b518ce3cd47fd93a71b6a36ac0d890669b3306048fa91bd1b32369c9198f0124c94d4e49e9353191146fe0c1935d237d35f66be8719225a444c39093210e2a4a6c68e8d990e3e18849c392410306486c6bb872aa70f35f438c913b26421c5494d8d1d0e3e0f2c9c393eb030a4b0c8a980b51b06071c81f5321a2261c84636932125de41e46b08d1d1b321c7c81d84d91aa141e66be871920f2060c97780bb2106407438b80b924361cac8898721227631b4990912d1dee05cc3888d0107823c3c81b9269220218842b8843d084e3c2481990391cbe309c2ed85cd0b263c7c8c951018e3e4d748805113a0f244b46be871925a249040c1921b25de454c39580bb1ee2444c841871f1dee05d46418d1d1f664d743888fc322124244600929b21da48bc894906b254a1c547888f411d5e4baa83ccd7d0e3241e438b8183203941e683c929b0e2a4c846f9872126da3dd483c90911afa1c6489d929b0e2a4c84991912d1e8213fc95891a90e3e1cac88f8d1f25bd37ce6f98f751afa1c6489d907925361c5499090911ffa44b498c84ff25621c7c88f8f8b0a52149c29291c10e5639dc7dd8fcf0c3640140c1843d24d236ec1e08e7f1cca3e043884fcf8e561c1427f8fcf220646b421d8c9721d1470694d8715264647049b84f8b8e3e447c83c929b1afa1c6489d8715264242447c58f751ffa4c8c81a8fa50e22399402d93851bc6338488491810975399638f8e651e1a3a72958c3cb0d32188425b852708794c6683c929b0e2a4c849b64df3830635f438c8dff1be61cac76f8eaf172e1c8468b9079212244ec94d8ffd0e2a4c848a98d09039642f477b84ff0e2236c498c90349eeb41e48488d7d0e324a6c7fe8715264206147ba901d0e2e4ac46ff8b971a2e40cc76f87211e12072c6848ef7217a1c4427f83c11f714ac68968d7d0e320614926872b0e0a407438b92b1017202ec7ba8f7120f24a6c38a93210f32311c27b84e9211e3bac38f904b19be399474e922f181a462c6f6907b0e42485c7dd90dd184a465c79f504b9afa1c6489d84f709d20614848929b1ffa1c5499093231b1a362c8848ef702e642f43888d0109fe0f0481a904b20724c4c88e8fb99f7210f283cd079225a35f438c90b721b63f9c88f80bb0e3e39442ec872b1c46397a83cd0791eee0c946c34f779afa1c6489681e30e561c145fa908f1a3a1c7a80ad079180e40526bed3431afa2fd47bb90011a264b546be8e3d030605cc7f08bbb02562f846cb8c1f27cd344e68981831fc31c546be8bf51fc234049908e491f1a14dc6cb4d139afa37d481f8bed1afa344c9d08f9525aa2fd49c78f7720b63ee47249073181634046fa8e0f2346407c3888129035a4dd439085d5235219bc3958ed90e2e2eac65f8cd717ba36cc6ea8dbb08792eae5d58bb30e3e34cc64a53758e2204a47ca82b126ea32fc891871f0bb22ecc89f9070a03f407c90f853725b94e866be8bf5271e35f496a8bf51eee302c68093a120322fc29d0cd7d27421c449b38bc50306365a9b3cd7d17ea3ddc6058cfd0e420ac46fa4bc59afa4e843888cbf00fa35f496a8bf51eee302c67e87211a022f146898e131b064d9c8f881910e2e308c0c18173265a05a412b927f0e3e1cac310916898472fd47bb8c0b18460f0493d8d01249e126c9ee871f0c42176434c843d1f0e19bc2138c511d2d4f769ee8f1d1cca12d49aa818502e54e8609493a0a5ab4b5426a8de697e31c846cc8cdb1f722fc296acd7d1eee35f496a8c0b1b321c825f8c72120aa2fc41b68fbb24c9344e6898d7d1eee2fd46f384d51815344e6be8f7703022fd46cb8c0b1a0243040b781731a26047c08781690e2a461491287169afb4a6c84887151afa3ff43888f7d2212060c96990c11dba) (ReplayFast.packedGroup 6 0x45d47138721220e40c46ab8e750e222e9c6e18717174e422c395818300b60cac80e93d91daa449a5d3c05b174d40c665080fd21161cac8148cb31c4e1c846369030a207328407e908b20521cac6598e891c4e1c8463691031b7a40c25cad3b91ace4d7c5ca8a4c9943060c6504f79a1163de4814872b0e5230040c191e922a637d481f91f70562073c62b8e270e413de6845872b1ef21c143948c011fce335c8db8d9f0e422e5c94c8ca7030647a477b91f718be389c8418c56994f1c84845872b194e3cd4654900e9ef3422c7bc8d9f0e422e5c8db87290e5649141558ec8a48b1ca46008df49b3f1ca460082b11be9480684587111aae480439551b78e5230042e88721056237d2900d201195332a49474f798e5230047bc8dff1be93de666b908b0e561ca46008fe71f463ebc8148f791b6246dc6cf92990e42491495e8670a48b49148eb4d9fa056367c96b4f79a1161cac744861318ea3de45e452d7a0561c840468c011afa19c415592d727d23afa845d08b03d6060c7528728a117422c72087110e2e4c0c97d8cab1e01317e62e8c5f1ccd434e097921121a53c0690d818321221ca47808ea520823bdc5e88f7124224332655c1830e2e422c8488cab0e52478495652fb83061c5c84590911b0e4ab439491e19d4a2fd481f908b1b7a42448f092faa117422c38b930320c631b4879908b0e2e4c0c83191090e424bb471550f3a1e6422c38b90d72606418c9148ec520c2445c70187171ee2078c8f08c77185a36ac9718e750cda1e947ca5229a1e6422c38b930320c6435c0c18c6d222e1c848608b971c5648a2845c1eb03063a9439450f383063772720ce410e2e07ac0c18ea50e5148a691490f2a5cb4b948454e6d9cda43ca6b6d2e51ad945be972916e994f329c8794e059c0a388297dd2fb21e54aae95590f2a51f4a3c8794e0b9c1643ca5efcbdf21e5375e7028dd698af315c8794e819d0243ca764cec921e540c670290309e5338147944c05980a43ca7e4cfc91a9544569729114a0c3381483051e1a3c243ca7f4d2e51fd12f065e090f298ef31dc87950d79c0a435a999d33321e54ede70293b69f233e448795097a12e43ca741ce8321e531b663690f299c74b946715167a2ce43ca619d2e518654a6694c90f2a52f4a5c87952ad9c0a4ab2720ce051c81472e8e590f2a1f34b9487c4f999c0a3e62723ce051c8d399e73390f29c07380c8794f419e8243ca981c4fb21e535fe6bf90f2a4c7120c8794ec5890a43ca913c6d721e541ae702906aa0c738148314d259c0a34926decdbd21e545368a690f29aaf355c8794ec38a2243ca938d2e5135130e697289aca2774b944d84d8788fa43ca87fc4ff21e5342639490f31a1243fc0c08d871ee244ec38c8c3924e23b0c38b81eb0e56489c762871f237e498c9818c41223e37147d791c9261a46cc8e987109d8b381491381811b0e3b0c38b81eb0e5649c468490ff1ee244ec61c8ec5237a494472691611fde4c8c6ff90cf1dc24ea47948710a44f381487f92270e224efc7ab8e46a77f43cc87f92270e22355c0c08d871d861c5c0f5872b24e234247b8913b18723ab47cb8e5f1aee4efc0b98fbb0e3e047c8868fa724c6010c88f87051cfe4a1c8814ec3a1e643fc89d87191d86489c87b87109d8744ec38c818124e2361c9288dc29a1343cc0c08d871ee244ec38c8c391a123a2463a90331d861c5c76991369a1343cc702818121fe1c7c7d38c411a1240c261cd0f318ba316438c914d187233bc757838f0e5144ee89d8728a05343cc702914d205149460c490911f4e46f4928871f208242dc67e872b073648f267ec72926f64a8c72f502b98023f9c8154dc39c0a370a7d3d0911f4d43fe879872121fe33f46ab8b97181543fe39490f30e422e5c3888181227643fc01b8f6b26b603cc7748c5d18aa316c66c8eb1252a3ab47ca872b232a389c97e871f1d022f4c7d981b51796302469f4f95a1e6478463b866e9dd344ec38c8721252a4b8687992e11c56380a7e4cfc925cb38144cf50f39c0a1c527d0cfa121e61c5a6e7c72b0cb2373a94dcb431e462e6a681c2a71a053816702929b0e5148a68f08e0318ee19bc9148fbb0e3e48249ae83a1065d43de2418d5721ed381670292e50e2e42ec7748bed1f2a32fc6c1934f035e060c6c34beda07e2fb46fa52e5a5ca060c6ee52e5a5ca060c6c352e59c0a4b9480d8d831de6342c9d6811525de07f40599399202a34040b98c19207d4eb6702901b1b06022c3888d0b275a4b949cc501b9ee2406c935872b232e44c40c291ab030a38146ba92e509a64e5c08a812b1eca47dc950906ca3571cac70292e523561c4460f9169022a04ac9a991a31f763bfc81f51a39c0a26848d189251e424cfc4aa934113623f247c78de11fb6252c71689ad1c363f5c7ea92e51aea48cc8d5871122d20454395812b1eca2d0c8a58b031102397c30986191a5e4eec6b68b6f207e4a847468eff182e30644f08f4514f24df48d25131a4d61cac7028d7525ca468c8d581830e2244c41e29109096a3c747d592c0a32f49ac39581b120363dc4702919723561c428cbce052356465c8849168a32f35d41e292e50e0a17648cb91a31ebe13dc2748efb22ea3bac93e93ab22423c7c7d79068a117469c8508fdd211626c44aa926719f149ae3948e051e024d3c935903f255e))) (q (ReplayFast.packedGroup 6 0x426c5cf8ec71f76336c5ca8d6722da46e406050d3a646434a665cccb16de3ef2819d0f52296426c5cf90331c9640f268ed02903064074896914b22a62c0c5a18d1d2646300494f90831e4e3bdc0b991090e2234046ab90bd1c5a3d0476f92eb1bfe40e2841d0290306454c89681cb1b16420c76f8f23216e37fc7a552eba206060c7938ef725d61c4495491bf0e3e0f148fc4e2da052440c74e89b92232342449287171e424cfc9a6913b1bc23d9c6be89551102252c7168c39222a4d1c8d78fc91faa060c1bb81cd039648e444c8f271dee331c6b6871122de3fb46a68a5b277233949b08a89150a2e7c6bc91bb21ea2efc6a490f91e6229941e293329a3b40a40c1901d0e2e26e48968b031686347438f8a6320523a746be89551a123c84440892522324cfc4a58e2d187244549a38fc9269a44ec6f08f671faa452c0c19153253e423481f81cd039622647938ef702e635b48848711253234047f68d57078a1c8454893331a9a3c64158823f0ae23d0c53c8c32a12340a48488bd11b7a31a49138c650e5237747ab8e0b0e3e4c2439581831aed37760c18ddca2e7060c8b94bd197a2060c8e592b70e2d472e81491cb257a45cc07e921b0e563d5c38f92a32122375c3d492a1183e330c9088e611921375e8a98f7122e603f490d872b2546375c88492631b0e3b0c3888ead25a64aaa8e5d2a30e5240a40ad91cb02e63bdc7418f971aae1c428e5d02923964b443888c490e414ade81481dd22a5486e90d9028a57b40a48489309257a1c8439492a321221cac95b8fa31e2e060c75252b7a56e4bf278bd02903ba1c5c7b8872b0e0a3ebc78b8dcf2366450c35d86b90c9e3e4424c8cf4a57b40a484892bd1ca61caa95ed02921221ca495e8f57030631b438f901d22ea381438b52a3a5461ca274ed10313c540a638c9103a2061c7c7ab91030e3e4d748148e9d1f5e422c39593b70e5240a4375879d22061c7c7238d170e2200e40c18ea523923a040da8717260636a2814d103223e1c7a9dbd1030e3e3d5c845872b276e40a46d8908b1992440c38f872b2412060c7d793d92365332684591030e3e3d5c39481831992454c5e58f71223e46fc9048c8325de1c847d78c0901e62e5c7889297061a1c44645803925da4b847568cd91d0206d438b8d3f1b8636327abd0911a394ede881871f1a2e424468e4d179a2e36f40c193b6a207440c3948f572116328407e91030e52424481f8bed17a21cac8eb8705183e317c705920119ba4a3c0798f7903063a949ec81cf18ae425c7368c051c4e33645fe87170e4232fc6a093cf071242b49364c5fa51e422c39490910e56060c75292a317a240fc62f81cf18ae389c744872124ea3fbc5d38710a51f422c394872b1b7a186468b9227251d475e8458ca101fa440c394872b23ae36f430c8d17244e4a3e94781831aed475e65080fd22061ca47ab908b0e5632cc8eb864f1ccd389e845872b172e389c62c8c5ea207422c3958ca101fa40a40c191032606418c63690c10e4238ac71351039942422c39580fd1a1240a48ba872903063a948818ccb16de3ef46be88811686452c58180fb01e6469c85089251ac61c5c4dd8c75233a40740f38e271d12331c4f087211522356c7d08fc9237e253499e8a6318724b9470d8f67268e3f548b08e5f1a2e198c660924b14b229b492a83c51fc637947788fd324e23fcc7f68d4d26be2e7c8dd869723353f8e8458d09124a469c8508d631ab63e844a6933d18724b947b38e1b268e46bc54491991f923f547f18c751ef21cac87a909b173e35347fb8fed160e3fcc6a9927121f63f4c5418ef91de149568818ca101fa397c3318d171bfe1c5c92a908b0e5640a48ba872918ea3a24713872122c2060c80e89e11d4a079c8ce89bb01f63de43888d0d1a0639a2686c0fd21163424814872b1c4e1c84388805b198233648ba87291d1245847e48925234e42846b18d7d1102331c6ad8fa1129a4cf461c92e51ece3f5470d9347237e298c5488ccb16de3ef45a1914b160603ec0798f7904a234346b28fd324e23fcc7f68d4d241a426c53c9141230e045c11e8eb31a6d39a6390805b21161cac734818327b239341958c13174e335408b8bc09cbf1c5c92a908b0e56328407e8d09205245d43948c751d12389c39091611376060c80e89e11f9224948d390a11ac635f4440919d198e356c7d0894d267a30e49728f671faa386c9a391af1fc646fc5318a911d4a079c9ec910319962dbc7de8b4322962c0c07d80f31ef2397c7f785db0b9a2ea49bd832b19aa357c93a8711174e016c7248e03249629645368a892332340c740802f230e2a0c87d8d53160e3fd45cf8e8d167643d464586f117832f040bc4d038e42340c8034e498e22016c0c1901d13c23f248458d09124a469c8508d631afa22048ce8cc71ab63e844a6933d18724b947b38fd51c364d1c39593d901fa452c5818ead1c9247249658d4f1cd63bc47e992711fe63fb46a68b9b022e05e45e08bc7015e02ac6985275a11649d43955255a1161cac65080fd205245d43948c751d12389c3909161030640740798f7924aa42ec5fa8bed247a401c65f8e6d17fa35041c490ad24da1c4493acd57239635da936cbfd00b6322c759817924da057493a5161a64648448b05103a20637fc7348ca101fa422c3958cb32052440c68b8e890e52) (q (ReplayFast.packedGroup 4 0x4c8c641871f0e0a2fd489692111a5e3bea74ed0291d3a45ac7908d0122061c7c88f912d03064d74904901d22a63ebc38b8f711afe42443908b9725a217548848d8d02ea337c6048c0d02c24374198900f04a6485c8928deea2134424954914d23294246848871f26ba447c68a8e470e213a76814817f03be454a881d12d2052440c74e8f210e0a452c86a8d7d110234244929119160645d49d78cb318ba456c9dd909f198e358c6ad8fa1269a252c98d913b18723f747b3917322123b146c3915712aa3db47f493471fda46bc6a68a5b27722a240c18c6d203a36343908a8f0e2e26e48b78cdf16de46646719167242a4a328b9d029229a1c5c0c1901c9a033404790516ba0520784079916a9a0342448148d01225a45cc0c18bdf01e603ec80e91530e2e077c8a691750e3e4d7488f92091aae349471e81731b1605847958c0925b247941984d57a2ea1c7c6ab8dbd1d8e1c4484e9194a29b42448a690ff20d53c8684890291d3a35f44408d09124a44645a1912d22e6060c58180f301f640748a9914b0e2e26e40ef8f211f924cfc9a6894b227637847b38fd51a3a361c9688d251e523e643908a911a1636f438891bf00b636c481592490e3e298c9cf8f43221e331c6b88ef11872495c70d9271268e3fcc7f68d4d1996434c87a90332536) (ReplayFast.packedGroup 0 0x8148f210e56078c88b4f218e5240a479081e30306454a790cf211d3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1100000200000000110002010000000100021000000000021100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1100000200000000110002010000000100021000000000021100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1100000200000000110002010000000100021000000000021100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 65, 108, 113, 128, 160, 169, 184, 188, 225, 248, 252] 0x1100000200000000110002010000000100021000000000021100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
