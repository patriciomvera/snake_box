import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16a2944a835)) (.fork (leaf 0xba16c2a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x16224446889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346584d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f470881)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2d45689d)) (.fork (leaf 0xee19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45782f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xd618c2582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4781f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f636c6985b)) (.fork (leaf 0x19623c45883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e22c456891) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2dc53897)) (.fork (leaf 0xfe17c2781f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc29833) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5d03a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b859)) (.fork (leaf 0x12622c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615429813) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc56891) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1b432825) (leaf 0x121812))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x107145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746689d)) (.fork (leaf 0x10f18d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc5d8b3)) (leaf 0x1ea2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2e45b837)) (.fork (leaf 0xba1542681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16625c49883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c434851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10d1ef)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3b85f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61ac33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de39c578a7)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842f821) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c718c7)) (.fork (leaf 0x10e195) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1111a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4781f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3746d85b)) (.fork (leaf 0x19224444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0x108153) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c457891) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62744d893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43b859) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1422744c821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1d239c728e3)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xc21742a84d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da394718c5)) (.fork (leaf 0x1a22c448889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a23344684d)) (.fork (leaf 0x108a0f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe619431823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12781e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2444688b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2d4568a5)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7506a)) (.fork (leaf 0x16e2bc53827) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108177) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14227c48821) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1b235c6a8d3)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xc217c2d84f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1d439853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4e01c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ba2744681d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043f841) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac31823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc39867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b435865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844f89d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2744680d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c32863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11620c05803)) (.fork (leaf 0x1622a452889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63746d85b)) (.fork (leaf 0x11e23445883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3986b) (leaf 0x131832))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2fc588af) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a23346584d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x116a2b)) (.fork (leaf 0x12223c46889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb255d2b8)) (leaf 0x1722d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2681d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x102131) (leaf 0x1ce39471863)) (.fork (leaf 0x16228448889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19a32c4684d)) (.fork (leaf 0xde19c2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e478881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc32835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1181f5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c456831) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2dc53837)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xe618c29833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x72064)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0x18622c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc56831) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1ca19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e2444788b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3946a8c5)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc59837)) (.fork (leaf 0xfa1742a81d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a2644a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da3344684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c32849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023c4778ed)) (.fork (leaf 0x13a2544681d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619c31823) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2b44888d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622bc568ab)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1021842c851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x117195) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x102169) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19226444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457831) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d88b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e434859) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0x107147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11218f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb155b2b4)) (leaf 0x1722d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2e45b897)) (.fork (leaf 0xc21742681d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea394718c5)) (.fork (leaf 0x12e25449883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c436869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43683d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba15426845)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235462895)) (.fork (leaf 0xf21d42a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744688b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3945a8a5)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842f859) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c63867)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x18e31461883)) (.fork (leaf 0x1d21a432849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4b81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1b23544c859)) (.fork (leaf 0x13224444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c457891) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45d89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b875) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b42682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1be36c6b8d3)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2cc4b837)) (.fork (leaf 0xfe17c2d84f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233464851)) (.fork (leaf 0xea1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5702e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0x20220438841) (leaf 0x133836))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622bc568a9) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ca1d436865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1541a815)) (.fork (leaf 0x1da2c45688d) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3282d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x17a2ec5a8b3)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19623445883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c456891) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1ec3585b) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2c45788f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f47c881)) (.fork (leaf 0x16629451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16224447889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb355f2bc)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfa1742d84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3346584d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec3986b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa34c62895)) (.fork (leaf 0xea1cc32855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac2582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1be27c4781f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1be17c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744c895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6a054)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21a433849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x14622c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1ca1d432845) (leaf 0x121892))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2b44682d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4c821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba354668c5)) (leaf 0x1722d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722dc53897)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021c428831) (leaf 0x12b826))) (.fork (.fork (leaf 0xb613425843) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1161ef)) (.fork (leaf 0x1422744681d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1942a835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5588b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842e851) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c71867)) (.fork (leaf 0x10f195) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a632c61883)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12681c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15226444809) (leaf 0x134838))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc48831) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e43a869) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x104147) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6b85f)) (.fork (leaf 0x11018f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb0d5a2b2)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc59837)) (.fork (leaf 0xc21742a81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39471865)) (.fork (leaf 0x340580a012223846010) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3346288d)) (.fork (leaf 0x1021c437851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422744d895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214427811) (leaf 0x20230440841)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ea1d439835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462845)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12789e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da394568a5)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842f85d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239c638a7)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x79072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23646a899)) (.fork (leaf 0x18628c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c64869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10c177) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b234464889)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e2cc53837)) (.fork (leaf 0xc217c2781f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2744a893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61d439853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x20220438861) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1722d44c839)) (.fork (leaf 0x1c61cc35863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b45288d) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c63847)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x112a23)) (.fork (leaf 0x1c22844f89d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2744680d) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2644b893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d439835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12620c09803)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x13623445883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b454831) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224447889) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb2d5e2ba)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc59897)) (.fork (leaf 0xfa1742d81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a228448889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce19c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x102a03) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822e45b839)) (.fork (leaf 0xe619431843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x19222424809)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10815f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10e1d1)) (.fork (leaf 0x1e61cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x73066)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c4578a9) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec598ab)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1da1b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16e2cc53897)) (.fork (leaf 0xfa1742681d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da39462865)) (.fork (leaf 0x16a2644a893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c32829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778e9)) (.fork (leaf 0x17a2744a81d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x2022043f861) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426849) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac31843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba35462895)) (.fork (leaf 0x1ea1d432835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b45588d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2644b893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a453889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x107169) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f63746d89b)) (.fork (leaf 0x1922a444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xee1a433847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae34c63897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5382f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc778df)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11518f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb1d5c2b6)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea394718a5)) (.fork (leaf 0x16625449883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c436851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x20238460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1422744a81d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214427811) (leaf 0xda19426845)) (.fork (leaf 0x1de2bc4782f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235462855)) (.fork (leaf 0xfa1d432835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xda1341680d)) (.fork (leaf 0x1762b45582b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x10e1c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2dc578a7)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842f851) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c53867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x610a212422843084)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15224444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0x101153) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c457831) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122814))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e43b869) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda19416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c22844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe16c2781f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x118a2f)) (.fork (leaf 0xf21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0x20220430841) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ca1b432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22844c889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2c45682d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a232463889)) (.fork (leaf 0x1da1b435865) (leaf 0x128820))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844f899) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a89d)) (.fork (leaf 0x10e18d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2ec5b8b3)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac32863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f636c698cb)) (.fork (leaf 0x15623c45883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c456831) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1ec3986b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f478881)) (.fork (leaf 0x1c629c51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x14224446889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11a804)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeee10a8b1e87731a8458c43b793d627bc59b43b58ac62b6458f43b395ca0e921cec98d07390e964e889c9166d0e8e1d383a903c10e865938ac711aa2994524439f865e259c1cec99103d10e463528b18871b2c9c1b0cb1d0f362f443ca4341964e10fc22d8b25157e0d021a4c127025207921a2cac1155e14c21a0c8c714b2287a19dc92b125e078a197cb2312c6074c4b3432d86f60e040f243159f6e3f1a13bc2771c290c2613b8e12860f09dc708430584ee383a181c2771c19086610c8d2c8603086469542ff843234a217ec2191a4d0bee10c8d248443088468f42f98442347217bc2211a350bd61108d1885df088468b4225844a3402176c22519fd0ba61128cfc85cf089467d42db844a33e216cc00b19e10b5e1388c9885ab09c464b42d184e23252167c27119250b2e1138c76849b093463342c7849a3192128c25118b10a361288c5684473124146822318750b0e1468c3685832c4c31742bf962a0bba15ecb1105b505ae588816a85730b644658b24856f2c742808b27056b1c743cc42b38f3a1c3c3b642b18dca1b9c59b42af964a231452c8a20855b047458d42a99c4e236c71442779c12000470540379636046401b811e84a71db45d8876a849731bc638823f8c522c8a112ccf503e233da110cd131a2a060e0c1872b164d060e58e8183163e1cb4593421f9a062dc468242199a4207dc69142178cf22c82084cce119be32cc5b48cb481fb332407e8cca8017002c66d8cc91996042c005825504e2336c0848c89193232ac0058271044e336c0848cdd1982330c6598cb5194e325c1548c86821732745b38c9e8213332c6648c7f16c23202005c2ad021209c464d8255191a094c63e824d18da042c10c821f0442089410b800b1f8a3f0c5fe400b8016302a10bc2171831089611f8c2284430894618421f8442310210cc21918a1042e1258c5e821309c412a8227049a09446578cb1193a327c64c8c89191631fc6408c7918ce31640848223043e30e461d8c351852042c61341099892310c622810904ed0ab61388255044e33146638cb3196a0a846558c9919160aa663b8c6f16b631c2150ccb5196632745b28c9e851b0a3461281eb184d0a3610f8c2884ef1ad458d4271991e07cc6484255844e094c63d422784aa09c41138223043e312c6268c45187230ec61a8c29020a309a138c25118b509561268c6884a7094c128824b18b9094e1268c6a84a3314c0018c54849b31840f78c62849708641138c4e8433088410c8c3e844308941108c2e844b08fc1128c20847f08fc1258fc31f822fea125c00b181108fe10b8c16844f08641118c3c8433088410c8c2c844308941108c1e844b08941138fc11f7e2fe2113c00b180d089610b8c148447086410f8c2a8433088410c8c1c844308841118fbf1f7a2fda111c00b1809088610b8c12843f086460d821f04423eec7dc8bf28443002c600421f842e303a10cc219043e3ef47dd8bf4843f002c60142199822085e58a8c0c80172c445ff400980122ebc005420580122eb4005420380122eac00541ff80122ea400541fd80122e7c005400780122e2c0054005800a2d1c00341f7800a2d1400341f3800a2d0c0034003800a2d04003400180022cfc00141f180022cf400141ef80022cec00141eb80022ce400141e9962e2c4c59941e5962a2c4459841e396262c5c59741e196222c5459641df95e2002a0eecaef0015076e56f800a83b32b7400541d7952e002a0eac9fb0015074e473800683a3238400341cf91ba001a0e2c8b5000506f64588002837722bc00141b19152002a0cec8a70015066e452800a8333228400541978e82001a0cac73f000d064e39e800683231cec003418f8e72001a0c6c735000d062e399800683131c0400141878dfa000a0c2c65f000d060632e800682ff196c003417d8cae001a0bcc653000d05de328800682e7193c003416f8c22000a0afc60f0005054e304800682a31814003414f8c02001a0a6c5ff000d052e2fe8006826717ec00341318bf2001a089c5c30005043e2e08002821b16f4001410b8b76000a082c5b90005040e00385b70009040600385b5000903fe00385b3000903ee00385b1000903a600385af0009039e00385ad0009038e00185ab0001038600185a90001037e00185a70001036e00185a30001035e00185a100010356004859f0015034e004859b0015034600485970015033e2c98008816f164400440b58b1a0022059c58b001102c62b78008815f15b400440ad8a220022055c50b001102a62198008814f0c1c00240a586060012051c2ff0009028617d8004812b0be4002409185ee0012047c2c300010236160800081130afc0004087857a0002041c195000901ee0c9800480f3063400240778312001203ac14f000101ce0a6800080df02dc002406d81660012035c0b1000901a6057800480cf02b4002406581520012031c0a700090186052800480bf01ec000405d80f2000202dc07700010166039800080af01b4002404580ca001201bc05f000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x46e08d8b1a8233046458d452b8a562caa2ccc6cd1635165e0f786128b2b1b4458d45758d8e2c6a174c86916410b463658b1a801300242ca42518f4629f43b5410b85d2042c6748ceb19c2337c08482d1021633a40848cdf19c233ac36e8ccb199e32e41288c9d042e327a168cb19025e2c6c6648ccf1972094464e8685193d042e2ba82d11996332408582d1199216642ba859704a232ec65082cf0a92092c163828d0ac60b0c6198b4d186916661688cc90aea2c6465a8cb90b2e0942085ccb31972042c1284597993a030464f4593863e0c940f045918192031c0f0458d9ac61e946b244438886078208fc11f16350ad658e879d0569162e58e836103161e840f44585934a26ac59b405780ae07922b1c563188d0b461688cd288fb11f47c7457788fa3e322bac2d119a9092e1258c728a93152464144f784d2099c0f282d309ee0d6a2b9c793163915c673c83831cf515be6d988431b6915b676589931d9915ae6d988471b6915a62c284ce8acf0d4c05183548acb2c7444985e70f3508063d9820103d2134600281e4899b37bc1388dec898b37046e18db31b6a369c5c48d9e881320b458f40eb963203b45b180ea85b30d6c5a5835685ab13345cb84c48597263c4c58b3685572c6407a8b4b01e10a8627f819f09a109c659082710556225c58e427191362c6a12ac6490d8d089e2048b2a844b2c74393848c844305a4248421f964a10fc26d8468843307ac2e240fd926a24cc0f140f99cf20e4c73d400b843e159410c8221049a344411282d50596002c113825504e233c466f8cf3193a0a8407c8c9f193a338466f8c6f18e2032c3458b1881f331dc64580fd193e32746708cdf18fe320407c86a9163503f664c8c87192e32b466080fd19ad0b2e1658ca705b2042465e42d585b2042416a8cc119b2002c67945658a9a34ea10fcd4d1a96159410f8d3c8acb093468682f906020bb62a68d38849b0bb42b282d119b2093416a8cc28acb33bc1688cd31992332c6768ce116d6337a168c24d197e32f415082518446328a126c223059632a2111c2d10aca159c12682510ac6088a2b3c24b18e915962a48c848ac715942b18b1b188a17ac6214565963a311402a8c428ac7310c0298c448ac337ec0038dfc8abb38d40028e368ab3390c1938e448aab3c044f98efe8aa7154c5928f61150e3d8a2a9cf61091e3d8a23ec47d1f16145c7c4447d88fa2caa2a8cfa7040a3ea216bcfaf00123ec216ac2cb195a0b5c2a4825519110b2e16a855104960b2a2a8c549190d092e637824b1632024c638454d9a5e2c843a78d3085530aa4593454b963e1c9c4468834851736cc1458db48a9331fc04f8c808a8f337c67086f70de207a22a1c1f303c914fe463896a8a7317443b745358e3a1e5a297c9e313ba2cda253cf45094e3d1a293c6670b961712291cb2514422f94511452192c22c8a0c5cb1d091a062c3ca426184c22c7a28bc5470a17142c59245158a5e2caa289cb1b0d06144644986c68a1f01341b6450d8e9e2c82285caad0a962caa260cb1b0d961304283c6d703d113de132826704d607941ca84f71669141626a84e11669140e59484e50342131a27dc6a3163113e61338163046113de26a839706b513d6104807c89e72c9426e844108d113be22c845703c1137e1b9837716a627dc58d4327864e2ca2261cb2312ce2f944b444c196361b2c0bb86c6897b0cb41aa44b592c62c8a258ca1d16491296133825e84b3096412e8079094709a40f244a18de61bd459b449f94b6295c52a8a5903d21bb424ec6ef166d126e7a28a5d1e8d12664d489ad03d1125e59181e90c320e744b44495978e271a0d8c1b103aa2cda249c7ad166d12461158b57045d123e26f8b28891b1e4458e448b965213345cc84c684f736cc13d8db489131be437d8b36890f187434e44858f821ef459b44838f7e1f1459b44818fae1f5423fc8f303c50f5e590887307ad11f67c48f8b15622c8a23dc849108a2cda1ebcb210e8e19a444983d688f335a46bf44779b6609b46da4475917a25a2235c8d708b7261c5df89808243048458d445596421d1c434445392d62c8a228c15f030e078a227c43f079111364c38bc11309112e3858702856f13fc15b443d898a2ca221dcf7503fe3dda21cc70b03c510d67a28f4714d629b40f4412396360a8c091443382462c6a218c1e9118625aa217c9f10779047658d8b5f023910b65f08aa6813f027c3258b1a88573a7475944159e1607f4786440f9f2a103a209c837163d104627f837087b70f6c7cf440f87b63e72205ca5714aa2cda204c533170a14a2200ca4d164d0fd61fa86cc87ff2c6443986690d3d0fd65db86ce831f1da40c7876687cf199430943e58e2207a21f1c4ff06e50f863e6870287b32b4c1ec43df8e8e221c3cf879887bb1e7c3d18b3687b73e641018f9a87ab2c6c3be877907a90f66393882c87af2f8443443d58d8e2f0c36443d3963221cc334869c87a31e445ea8792857f0afc1e7c8db164d0f360c281e887971d9c5ea876487932cac10583c884e736cc1398db486232c644398310873f0e7c59143c98a8a14c20b4c1690e2e2c9204fc09f0c9a2c7a1e3c52d16550c4658c89d90cee1a72185c311061607821e2c5d50f421dba0e8c97d03a2260a1e1cb1f02ea09821e0c7b70f7a0e721dfc8d712f90ef64c28be71305) (ReplayFast.packedGroup 6 0x131a349c1a103c11a3e58c849f0c1e1744298468b964a2cdc2058a7b0b4119e63a6874b03c519c62e782188cdb0d545c783588ccf2c8c30f8abf0cc506060bc81810b3119963a5844a8cc72c8c46486008cc32c6431186d50771197e3418b1913a6188c36a8873077119765008a0303c518d6437850d05d1184626d84428c1f296452d81e88c1b08fc58c460b862e03143034443898e2df426744418882110a152c29d054a2cd2109c21303c1182658c8293010a03b2303c033034e1692195c67b0b2d0ca6194832b03c118164ea8b228c0727544e789d31632139401e83548c032c8c4e784b48bff3c9c79c43059e363bdc18245899d4e3b022c3cea71d75158e73f8e9485530aa473445619caa39a22acce551cdd133626685588abb36e46e645539b72374a212c4251b4515466c68da28a9b36346d4430b861635fa16dc2db1ab514266a08d5a86070b6c6aa42f59a823552163c2c70c223b92163c2c70c1e3b4a163c2c70c1a3af2163c2c70c163aa2163c2c70c123a5a163c2c70ac23a02163c2a90aba39aa154c2a9058e0bd41818e1e85530aa472b42c78a120b1c3038de48a1312dc3028dce896f11f43018dba88fb10943008da4884b10942ff8d8e884b0c2c2b18d8086170bec2a68d6a85f70b6c17d8d5685b70bbc16d8d42805b003c00681eb009a0c2c0164201884610920fdc7ab03f608021f0c751140607c4391870d07c110a644f863485c710a417142f98a1212da170c50905c10bce2c482f285bb161c16e416d8b0e05b2111c22305f10a361118ccf051a154c67342ef84460bbc2a88cd0887710ec23e46138c2611f232dcf431ea519667a08f528caf3d0c7a846559e823d42329cf211e6519467908f308c9f3bbc184464d9d923b7a325cec71dbd18f67648edc8c773b1c76e46399d3a3ad231bce9f1d6518ce73a8e8a8c6339dc745462f9cee3a32316c2ff1cc109de6ec82768c57376c13b46299b62371230dcdaf1b8918666d88dc68c2f361c6cc400b801635da180c00b1ae90be666782ee84470be41118ca485f3328465d42d79f420b5a176cfa11f49042e0858d5e8587042c6ae400b8216002c6b0424d85863512085c61705da0c0417c810b049a343a30bc2c31a9118561618d4685af3e8c16b43db9f2e0f6a23ecf8508f915de7c0857688773d7c21d46139eba10ea2a4cf5b0a9115567ac854886133bf418443079df60c1a20acef9082a15547824415882a3c42308cecf0c1f3ae4306cea50c173a4c304ce7d0ac3399c2aec2a91ca50bfe71282fe85fb388c17e42f79c420bda2acce1d05e90aa618185590aba386c1548e2a8abb157471c45598ab2391a13bcdeb04ed0b9e6f482e6859f379c16744cd9bc60b1a181c607060615846f084cd1be115862b08dfe8c0f372c302cdb70c073684300cd8b0bff35f42b1cd670a9b354c17dc2db1a7d0bbe672828c85b7154c2a682fb05de341c67182da8a9b15346994553999a15466508cb6849730d412543159866092a16bc31505ae15447d642d785ae3ed218ac3150aa615447d5455385ae3eca21dc43b1ee6154c7b4443b88763df22a4c5491ee2154c7b3454988763dea184c3090aaa3c22184c4151e290c1e18385551e0d0c1e20a8f12860b0c142aa8f02860b105478742ff85fe0c141548e32860b157472042ff8ab2393a17ec2fd05fe0aa471842ff8aba38fa17ec5591c990bde17b82fd055238ba17ec55d1c790bde2ac8e4a85eb0bd417b82a91c590bde2ae8e3a85eb1564724427784ee0bd42668df885eb158470342e786120b9c2668df685cf158470242cf860e0b3c2668df4859f158470142c7860a0b1c2668df2858f158470042c385860bfc0858d0b05ed0b0e2a68d36851b0a3417e82f505ce3422146c54d1a69092e167854904960b1c14682c30ac517662ec803f163111165938445140a2c922fecf6b0a023db227acef51de62754591442393ee108c58d4493931e262c249839c84b3096458f417b83de027427a415583e206940bd81548a6b2c743ce853480fb07bc042807c8a731e8429c45fb83de02ec04e807c8a532b9c590452783d6149a225c1f1089512960f784f489432c7c0ba84a4893f295452b84a1093d121e58c866f090d0f9e0f783e687772b345958ad515a60eec29442d585aa2ca2298cb190d3e2eec1c8452d965614c45ce852c823b047409043df87be2c7205cc1f3017117e63ca8b1c8bef1e6c58e45f58a622caa2f9c529165514ce2998b2a8be320d458f45ef90622c7a2f6c833163d17864178b1e8bbf001c45545dd8f2e2c722e9c7991639171600088b683ff07fc54d45c3943e2c922e0ca49164d16fe5288b268b7b292c593420384062b822ddc00511e116e65238b268b1f293c5934205840a163a078c0f1163116de34e8b188b6b1a6c58c45b38d3e2c622d8c969164516be4b28b22858b000416245ad92ce2c8a0fec1fd13f911a62348b248b5707c40aa443783fa10da2d4c1f70e89169e0f7807c81eb03d458c40ed81da2c62077c0ef163103ce0798b188b4b07ac016447188e22c92233c467164911b62368b2488df11bc5924071800601c2263c4c71651132e2658b288993132459445a383e21c0a12dc25b163d097612e8b1e8577001c15d425f84be2c7a267c4cf165116865108b248b3f288c592459d944a2c922cdca1b1649))) (q (ReplayFast.packedGroup 6 0x1b4116485996320ee45d884fa8eb31e843ac48578fae1f540f14847832e07a2384c021003e00642518708828f027c3248846826b008400f8ce119be051c09a8b190f7e2c6a37dcec30df60c1a42ac435164d21464828e5088ff23d423f484f95d22c82378c12f0de22c62078c0f1163101a61148069045d213658f8d9d0ade21266d38dbc8eef2c6465a87768dcf1fd437347798ef22c8a384c3490e11128e13384a290570ae44154847817209a458f471b963a1e7438d85d2831b2c7c3bf818d07990f661ec8b1e908b24e449e81e2908324f432385968ad736cc6da856b10a22cda41dc4db05a60c6c0198352898b370c2628d9d1b4d0fd61fa8b1a906f1d0c38b81e8906b2c644ec85d70b65149e3a485269067136c25e44f789b613da418c0bb017a0782407c4ad164e0794535880e905f103459a482d8fea3cb2415c4d50a0a04b4206841b086d20a631181e8904f1a2434381e2904b024c300411b82322d8c08d4823813e25f2410c61d1182078a40fc88f0811206602884109027204c59245bf964e16fc5e885bc902f011c08e4815865a0d5a306c8710c4e16da049c0930c1913de336803909ed204e2e18bcb0b3912f618784bc82b3056413384909023011c09044759646273c23a480f800607a2404c8d70b89097e58f825f16be096a401c051163520060ae87fd852608a2362c16108d11a1614c822886232c642eb8310855b2b345934063855a018c08c40c181821a1458d467d8cfa1b123fdc0ed00ce03ba283c6d50a0d01ee114807b045904b6095812d16691fe626d8b250e2a2a1c3b34789950e0c3c264477782120bbc3c18cc88e9f09c4446825e86a30d445cb83588dc72c8c3bb85ae862b0c543a7464f862a1b8a27ac4f50c9d0c163c484f50609105627a84148c2b17f430a44cd8dd6133217bc6eb05ed0bf637582fc8c5b1bac31642c38bfa0b0a126c5fd04990b6e12585fd05b5042e2fe810a8553092c2fe86eb055110962fe824b084911f62fe824b08f90c0e12585fd060512de12585fd096e3732185c5fd04960c2a17dc5fd04960bea177c5fd04960bba084c5fd0496042230bc00b0c2d184e18a861288770c5421d4549862a15222aac3150aa9194e3c486528ca31e24328430789ea0c1a184c4f51de20c223fbc7891e391fd63c48f1e8fe711dc6e044c1963603ec2f384c08fc714e42e887a10fc503c60798b4901e11fc62d78be30b591fbe58d80bf023d1fae3b787e397961da23f0cb2909fe069c21e477993a61de23e9c0330cd91f266d982891b690c661c0803906b10c4e189831903c11f1632089808f7f338436e8cde8f7b05a438a8230827f04fc09e85048f77231c0f447ad8b9622043b347879e8a1e1c7a3479b849617f417d8479061616346a847998c0a10144e3479785720d523cac29301d90ae61be837f166908fe15c823f09691e4e04984b48bc72c640778b5701e508662f185c70431132e59484e5033e132a3c8c08b04d208c23c7c5711d0d1e362b88e828d9b17845ed840886032974593400b8bfa0c043c68d4f0f161b34005478d8586002a3c5c1e71a791e265948f17088a3c622fecd0302d2341218ac5fd1651092e12585d906291b36126810a8d031b3459140438d0217a4338402f808600bc2d2478794ee29d40f447858d0217a410c478399c204bc66f4781809a00c601885a48eff166409985748efb1b6436d8b368ef72c8c15c87798c4e12d23bbcbbb08a5190e32183e6891f123c592477393ce2c8a1e8c3d116391d7e26e84c68ebb2c743ce871b0bed0e261c481e48eb71e7438782b3176a1dba37ec0990df91d663ce81e88eaf19244be474f9e7e196c37187459e9e3cd479d41f59ac607d46b247439b66212c6da428d8b1a354417a42239a7a0bd2084c22302120a323a0ce830e7f3964736473d9ac61eec6b2473b9e8a29dc7a3404581e2011407641e79ac6079c6b24493892607f459b4737873a116c1de88d50e6d1ce61ce845a8e6f18fc0f44735932218fc4c147339e523cea398c84f03d1052e58e82250e4e052a397cd630f663592396cd891b21104e58e8b1f0e36174c0ca84128e572c7458f871b0be206542e9472982ce08a238bcdb3109e36d224ccecb09323b320a1c14303c91c360b3846e831b17b40c6840882ff114c0bf84b486470bac4be431d86460c740f04709813602e2382cd630f5635920a5c14b0ba51c0641d8700828f338466f8141028e0792381c5a303c51c064208b368dff3b0c76c46fd80fe169a37dced91dd51bae70b86b51c310bae17582c4829f1d9c0a7876c8dcf3cb4372cf3d1e991b8e309855507b615dc176840f05ad1b8641f81e88dbf36446d3444388862ca21e6cb1b0c92260c0e883cd0b311b46312896c832712c40c9859c8b93172410c46cf8b2a2efc168443196460e7c1ce862508611b361ce81e9118616c2365cb2909ba122a364cb1b0daa18fc2cc46c79646232455f84b48d8b19142cb46c3963227942eb86c19632189c44085b689a713c426984ce8aaf2c7c393864915a61022285c5570a151afe43784548d73030c06281e08d6b0ae459146af89ca00f41a946ad84b62dd412e46a983c61a7410c46a58a021322351c8c70b351a86222869a8a2f2aa459585170416145234fc211041e0ca22e6c5cd04311a763a9875103c51a6e2218b1d0eaa) (q (ReplayFast.packedGroup 6 0x3a6a020c5db00820d6a2edc9e50bb616da3b9c9e50d8d14ce5958533170e14aa020c773008120f6593871d14b6100201ac03507451b8641e86e093531dcc1a94035806a032401649a582ce1514234418982e216aa0c3c4050d5d057e23b8d9c81fb2c8c59288c9030e078c07e815f0cc5061e0c381890961268e4ac861e934336fc6c48550861726644b1830308f21e2c185428185022cd22a9c553059d267e0c1848c933b23244aa415782ae16aa421cb271f222b547c943919d1e24fc748428987722ecc1c84279908609e458f428585120a140f2499b964624a44e985ac933335e41068d7a8fe72ca427284428fb72c7c6cf8dab0fe5083659087db041a2c7a4adcb2b12b617ca238c47116e611b24cbc03b097926564168f3c930b0e94229497f8fd225c22cecb2514b21672349c1a30d2525ee2ae84cc9067079401c883292f3271c08685b6808301042db4977964a296440942759b6609d46da49719b1211dc6c8884892df1514117470d887e1514386496d85261e424b5c9631636332c3c182fa92d326045f6897e92cf139c2644611965210fc2c086108b8b078c42285c492cb13fc187836c82ab05840aa477789fe0c841b642ef92c60bbc3bb4963993a030464f49239b26369c49149618fee39c2290cb2313ca189c290495f912a2cda4aec12d02391c3659284dd0e19256e5d1851492b31f343e781e284ff0cb413f82b885df0bbc08487bf1995255659189cf08a5254e0f781e2808723d4021494f89ca13224a5c39d12e225d43bf482196461b8c41084c2880310045f3858e928f06940d383a29167068c0d083a28ca71c442914557963e22742ab43fb87f6194a20ac2cf1b7a3742173c9d30c4e25b2167c415059d092e20a824a84ef105430c8dad04ee37043168dd50c660b9c21587f70c7639c44348e870caa3a6c459864e899b10542664945882a0b9a315c4150c55250e20a827685531054154465b9e6a2c9c17f8f3d062a196c794864f1e4a126c7a6448191ea1202373cb1913ca175c2db46379cb239cc49e862f1d3618dc757863b1d8621a476c865511461b9c327493d9ce61e3a49dcae716551cb66e084c50ade1cb2222c445165117362f485cc842714cc2fa805f0425249e569864700cd249658e871d0f4e174a48ac4e709b6148a395c91917e22452209cb1f08262f0439547c39ac61f0c6b2492388ee36f248fc4e709b6166a423c14f108e1db20b9c99102e6261248ec541040924664a8894d0b3524564a8894d0961244e59385b917e2170235fc7c7164222345e386be9223227439388388ce73d147a38a6d0ce503e673c8e7b01f20e22487c5f70ba6014c280836c92171dbc481cbb50ed9240607d81010d0123c64358875166d23be469822091db18144e786ae905320a459148eb821a1faa474c79f0f460eda473c5cb03c5239600281e891c7022c07b45c78f42171c3f548e1873a1fd432083bc91bf2c9410f84db01052376117822b0532024c2db4083810611c246dcb23073e188c3fa482990520e7a384c08b0e11225e591898d112d236619683e291a709ac1328b34919f026c03248cd86ee2d4c1b9482f8f3a16a2379c417105d13ee58c84fb17621982376c6ed0de610d220acddf05323772085c4150216203c6ac410b821635c2407cd631aca35445c08d4e8ce73d144078f468b9b19cc2e648cb964a1c5446488c58b3620fe5f884b08d472c9455f883f107a183c35181e8917705440f448b78c921dfa45ac3f9080e0ff459a469b91ea172233dc1a30d35113e2278b2a8b2f19ec33f81e28173014420f836c80d718742cb406792fa2fa44bf406180ce01ac03080b891673abc7a68ec31e7a3b64451882c91632c8c4ea85ac915f15b476a48ad8f3a0156388876c80a701540298b1a912f231c37147f5873a07a446a89868f2f183c375c71f0b79194e2018b3489f713ec58c4651963a227411244fb8c461b5427d46299b660a146da46198c5218646d98db51b56367c5c48d9c8bfb16cc0be85b683b312c40ec85a089eb14143cb430589ea0c12184c30906090bde1848650859f0b3c17b42c3858635c220ac10b1ae50c163fa865285ff1fd479742c7882a3b44774424b860a1bac12585fd058d0bf617e86eb05fe398a441c2fd1cbd1fde17e8e5c882b10543fb43079dda0c1a14cc29911062c623fccb27149e292c54688db06d91e0607488968e9313943fc40438e92010a260c0e909811a6e05e87808c3f1afc59046078d362ca2195c7cf0c3e0caa18dc31b0c0d184659483170c2115a6280856890ef142c56145278bd2149a33ec93d0cf9203e257880e8fe31fc459142c181260b0215ec6b50579142630a85088f971f2c43b46cd8d9a2c7a055c0ab166922ae59584ef0a5522a628284c8914f13bc16248a589b6131a451ceeb060d228619d81e3037a261a44bc8971649227e49786450779226e2eb85d906a5225e30787130b85222e5938a5911aa16f21f3c61d07cd21fe026812090f7054409985f6888f111c22481e090ef187c4204217883e0fe2060c0c1042e2c62434c4f50ca117ae24d8b26886715b4591405580aa17ac58e40659636047c5a9843280c30184032822c90c33b5442dc7f71dce1052356c65d0a45120e0108019163e128c04d86ac80df358c2418d6480db1ab458f406b80d601bc116406780ce) (ReplayFast.packedGroup 6 0x244c0a588d70d390bb62858aa90a550b5e17682d6957b2c843e3888d05d12aee2368a24909b11e44ee47a9909a290a3d3c7a70f522cda55acf3704ed2ac61868216955f042417a4aad9ce22aae74389b0954f3adc2c34aa59efe0e447504a77807a10140764a338a7604b2514c3a307f127de76a89f71e9901c6023807092ab36246c8854d14ed250e7628ed88a5f14bc0fe415f9b1211f44bd815f096d19be4e7895507332ef42d841f983f20aea13fc8d307320e5213ec27f04fa0ae2145c0ff01ce20a2035c66f00d50a066d98db505160a020fdc1fb1ac51eae6b187ab1ac91c4e38985a89043179c2fc462b8596208217ec62b05f918e64a182fc8c5b18ac31643db928618b2176c3db05d9176e2ed86389437176c75849b18bb63aba161c2c31361042e08589b0928b375c4a249ad9ade26b24eecaa5163d20ae270882a92472774591490194362c62401ca2916551e0608189008e57108c4f8880306e117363958b248af71d4c2e644ed81fe1e02102c57b0409100e27684028ee702f451947258ee62c8a200c401164d1c363868b248d7f1afc59046658faa280c392866482d705a40b5455d92462682255c55d099912a625484ab0691119e2338b2487b32c7c3eb8647111a0f62552cd9f0fb6248c167cdd51ba225141674817963604a440b4925963a221c49245e58bce0b422e4c5e50b912a8604285fa953f25c452849cb93963d1a40fcb1f0c92207a54ec5450a552a6e76c8eb71d852a6617282c4952f027408c4097876a019a040c0c7012e020225bc4b7099901060208b18947b28f47a24a5f94c63d1a359ceb714bd1aae35988990d560b2c1de4a13876a284a020c04106ad154e6de8552893b3d147a38a691e8e10d43768a6309390e561ca84a28d9b0e7430786cd03d1130658d80fb098122e645c85b0952b2afc44b4a9380b208a2306c60d1631018e031832c888f1514223852a95233c8c7568ec51db20bdc51f83071daa3adc75f4a8f8c8a0f9a394c5450e512a3631d8ec310d23b644518a3f9e6a2c9c5928f23093628fa372c6550dc9292e4c885b0944711e42a649f381fe288a173cabf05cd157621284770ab926ce6c4847713e51d062f4848c8d9b235446385ba8a872c7c5698649113a1c9c366453d9d0a26ca274cebf080f1d04525413799c204dc66f429b8a1612d2102c4e90a7a101c14d820487f7337c09c83fa88db11b426644ad9e8a3d1c21a84af095a150a544c2ff1e7911b6527855c88cf11b45d18466944b39447328571144927de79e8307105921f64fb85b685132c6431386d910fa0a22542ce6d14cd29de4d084771b7929d60fb81e494e737544a243019e8a0c047a34a71812613e2201c57b08060a524b7c16712dd29be6b689ac83f707ec6b24a679d0626ca0a4c1490b310ac6158860e94cb234c0364395872a234a530c20f04220782167c7f7059e0e420b8c7d702e1297e7508390947b28f47a34a5d84562db41164a5388f2364a50aca17142a12d2528ca430721293e23c8550933f396c736425b933e096a526ce83149726cc755478d8f1a26ca4eecaa913b929262ca8005106d291e3138d889343364c6ce884d1b4e2682522cebf10c1290e6e882ce923b11e46c98da6810302042d34233894608ca01dc03b07020d5a1fdc13b16690d6618683fb05720d6214ac295123929063a089b289d72c942a2816709d6111c2344a3f8caa20b4372c6e50c9d28f625684af03c90c6e3ce87110ed5012e02580bd0635050e15d813d028528ee31f83bc946f04b40324a33806600b2517c0330b49105e14b841712391a6e2f2869a8d8b2c942a286c4945b2af455b8b368ac7078c195c64506550aa615485710ac526964d28b249457101c1024a298ab614ec2fa4a258ac2158a511c0e7073a18fc2174a2193221fc250fc40506a5287658c82d90556029c1a4411b82362c6a13ccdb304f236d22d5c1610b55286e2e886d70a6111c62388b249427027c0334a11856a2c740f485e70b15283646a845a94171e74387876e940b141c29847c593221f12035c7d700d527f63d085d10ed127ee1da89f98a1617d24f0cd4f13c22c724fbc14d077127ce2a8855c8e83399472885710e8127be4e985b680d7191c03549e1860627824f4c39d0c46130a4f3c49703c51dce313877293c7191403349e18b1a11e23c6ce651cb639b43c6464384ca09820b8c61d0c85055e0b8815693bb232425a459d964a231c2ce47b3912e20a23d5c7ab0f6607a24edc5e903c516566d982851b69130628384c10bce2efc2ca49d782ba16aa4e6c8c112b126a609981510bf10a2629885d9051226a41dc49cb94c629a459b49bf91821de22bbc14b03d1103e3248ad300cd02ae2bb840e81530d4c1ab80a9015526de4e989290c6d266659585370ab617d24b1c5370a7a2cd2421c50b157e11a231bc66b13e2271a1c8c391108618da32dc8430cb5092e1c889631332092a13bc391108609da18ac84306291e6e4cc89630f35193e421864e8ac70e442b14639872218e2215c39108550b6e4b182da8553258c4cc82a8884b258c4cc842488fb258c4cc847c8607258c18144b792c6266425b42fb92c60bea084c963021111e64cc84788c2f266430b400b9332002c6c38d9a87b7210c1ed440f9086103a4d9c3911d3126c64cc8d84935b26646c145db8722)))) (q (q (ReplayFast.packedGroup 6 0x2442c081ca820f2c7c10580910b022b9c30581070a8a055456f41079b3e2c7c23b8091064216041508d3d049a042c005861b080a15c4573820b1d423724494856d1d6e1ad427f8b251e4626e47aa843d099e251c2738347164e2bb41768e51199212d422983db0212173414687151b2e1f6c4b88a7314861fdc72c8631127a10ac4d8863b1d863b6417b8af3060e3b5475f8a851d55033e322897c812324a408382710d0613fc18781c1011a10fc59389f101222b4c3248b4500ce0f3c5a1896501460df406781170402109c17082bc8123070421f8ba7011a0c3c0838ee109fe2c7c1518cc91b920b547288347066e13240e4809085ab042430a810b09fe0c3c4a78d3d051a365c3ed8d9f163e11dc005861b14e60bf42b88e650c6615b475b8f2315ce3dfc3fb8e711d0e176c31d88691d4218540858f55129e28fc69e88a3051a3b646cb87db1d8629cc58841c1820e09c43418ae913e207043248b4503970c3c5a041c18ada3adc1878ae9054234f4126810b00161d2c7918571020e3b845738f7f09fe2c7c6cf84770546186c6648dc91d4204241468d970fb629cc17e8f55099e0b541a381c1039639446b18d510fee0bd431884790856157431d8a4310d2396449e89b11d863b644518a3e838b2c944b8897f157e25640e284b08e970c3c27f8b8f15d2133a276c9711a7a0a32167c28d1b2a051e3ed8971059d041e494830f028e10fc5d3808d09fe2d2c27f8147174e253c5728ae313e22c9c4f9843f164a111434186b503de0214276888f0cca1924569842f03a22d141df897d131e19e40f183cf16860db419a833114ae1924447810f021a2cf436980bb020e2cfc07987eb0e96141a52bc9c70432252452b44ed89fe051c5d3894f1eaa2b94571856d164e27cc75b8dc91dc22b9c7bf8b4d139e39442764b4d83de13fc0a38ba7129e3d545728ae313e215b459389f31d6e372421f84451dc21a0c5738f7f0d6a12540a98e5109d92d2e27781a7009e1324199809189fe0dcc04882bf05e20b7415e474b8f721df2276cb1f08ee34f4126810b0016367c30d83db042215c421f8b25164e2e9c22286b51cca18cc5a5886f157e1c542768341102612c40f482b10f12000c670850d0e963324599809d1542147c12c4b4b963e11dc126810b0016367c30d83db1cca18cc7918d891b2a36ac6e08a730fee39c474385db0c7621a451f88a31db23b0c4d88ea08e971f0c7328d9f1a7a09340858f2302120a346cb87db14e61fdc7388e870bb618ec4348a3f11463b647618a1b150a3964521855d08f21e6c17a8cb50a7235420a9cb2515062124482874b0e16076429187670ed6183c43581529693262c5728ae3164a2224431840b0cfa25444094a578c1e204a158ca5514ae0ac25a2c05300a215d24a7c19f129d051e18784ff028e1434574843c8387083c1088592828f070c4f8814715d22d0627f84cf066619241f183cf12fa2b4c5934b3f853221cc076414793e2070c3418ae70d6a13fc5748ae5087a133c0cf84e7168a051c001801900362c9c4f98b8f164a183c1998b4316820ed439b897d08b61c44322898f13162cfc2d0865d138e04340c7876b0f7223c25a0c22701120af416f82f3057e23620a3cb1f0416200c2518333171e2d042af83b5168625f422d809f13260f0c0f2808b028d2d1e15f83e2968b13fc04880a306e52d0e1e783729683089c12c808900b60af41d682dd075d2cfe5928949073a166e388859a83870144029868303862c7c4f88b3c9093273c23f89c688bf024405184de839b36444248a4283872c9c23b80511992042430a810b0016014c770868315ce3dfc27f8ae9167e126c75b856d13e22cf46cf861b1eaa10f42678dc9033e07340e1845f1a7a35446b18f23051a3a8417a8d9708f21f6c53982fd1e6a27741a38e5085431394150441789c2105a59fcae909fe2c945c784ce851b1424537828d13592cf64478254967702440518378919f2c6c09388ce96732a1c267416584ce0592599c09101462332598c50d08792cbe27f87e1162a10f252fca5f1e89051e09f8146965b2c6433b88730cbe24043074a979636069c0d281e10b222a5a58bcb2501fe040c38888470b352c560d281e082cb0594248460b809e182a3e0c43f099d14be05284a282a71f04242815102a60b2c2974b139b7a2512142c84b11ca0a12588c7f715592c161778b04961f00f420280ee900f201c6da45018a022ca2586ca6d14d6151a290cbe90a412c2e74385da961325ec2b7815e960f057c212856f12f52c162848a6e9607232448b4b01887e1b2a0fdc7170f9207ea57fc64913052bee57d8828950b39942b88a8495fb0e743d882ca95f7230c3714a2b906e000c2ca454f8a9e28aa57cc9a1059d2bde5378d90957b2c84438867715792bd610687d10be52bce7bf85330a8a28fa1fdc3fb19c1288634984c68983189451040e981d21302578ced5060d1d0e3a1854695df21b41dc4aed817e085a3a0cb1d11261d02575c8831ce12b86105845909de0e8c5504adf874614ca56ec29f05752b6e20688d28bf708542fd46d193221b4256cc1ef09dd2b5e58e888d0ea617a411247038d3a1c0a519c54114652b462c882169597183c32e858e9497188c5254a8d9436176c5464ac3918220220c3c317030d1b863e386e11009168e38385a29583) (q (ReplayFast.packedGroup 6 0x12c277805105aa088c1088aa1163e253c69e828d1b3a18540858d971b561cb400586191b9229cc17e8ad310623b8475b8571088a2b9c7bf8e65166618cc0cc872b03860f8a0ccce651eaa24a42b6867710e615c45938f23164a1ad427f833707020ccc728859509921fdc7388e870bb618ec4348a3f11463b647618a1b150a39645218dbd1b4e36446c48abf0e2a0b9c31387c7100a18d440984b1131e262c0cc889114aa2a0459b42d5883e2b4459d8331057a0b541bc42238ae2012458d8087011a11646658ae71efe13fc58c8cb50f06012c27781ef04222a8475b82a11dc215b46ce8dc91e46042430a810b0016399420889cf1ca23d544a78d3d051a1e6c6cb8d93134218646d584c514860f6c5398e590c66220c11144119cca3b845938b25163e1994494856d1b3a3c8c08486150216002c7aa894f1a7a0a343cd8d971b26268430c8dab098a290c53982fd110618cc7388e870bb618ec4348a3f11463b647618a1b150a3964728833708fe1cac24a42a1880a2b42100c70b055e07a2043c30f09fe021c4398ae700922c6c02882a1087a133c286833315c62b9427f872b1252274c11383b5164a2ce435a83e304020f3c108898705da263c4c584270ba20fb62428768810f0c3c04343278bc217bc5ef8b1e810f012458d8b1900a213fc04380bb04020ccc267408780922c6c58c804b15ce089c1da805109fe021c19984ce810f13fc39583e3010e070c0098b2e84030f8c0438b2e83870f3c043806703c2027c07ac21100f9024604580f480932ba427f8ae701222c6402481c30402022421f832107522cba100c43f09fe26dc1938b8f099d070e2a2843f0cd221cc57485330a562c7c0e1888f04010126574804882ab2afc3bd404995ce3dfc048815507da104458f820b1b3e1ad458c8b2513a60c3c33488731202197c3c38937011232cc17784ff1d6e27c44db8ae315ca3d542cd84450a3e2c9c5968813157e13b43c4845f073a07a4366842f000a0e0c04f82bd00da0b7c25182f300922d1a2cdcb25061e13fc59c8b2f087a07bc0cf850d084e142c2fa83b5164e1cdc252845e89db11dc30a810b1b1236546d58dc11e6a2c9c222856d0016186c7708f23034e067c2778dc91a7a07bc539828d05fa25c40a98a431ca2220c55244a5831e172c32e4427964a225c58b882888233a8449b8b1902e2223c334887312022c9432f878713a63b847918cb305de1ad44f889b70c9210442228b27165a1994569842f077e204c0f1895112f110465a28f550ada3adc18786150216002c43984ff087a133c0cf850d1b9234f4174828d0f8e12046cb8d891ca239942b883331b220f8c1e7844d00ce2634569883715690fb60aa893701122c940488b190cd221cc48086b509fe0c842c083a9128e1e241f68581164a13fc0aa89470f120ea4190893701122c9c208844509de07240278423084d10461908b2e87db2c7c1058411088a147c2778b27009e0fb42118426882316041908b2e87db117c1ce804f163e0c8459283bd013e18fc03681e90d9a099c13480050706079401783ed0821117e592871114b61682213c45f068e1dda16ac2d5057d0d1e15f82bd05ab0b741784155861e2ba416a8d9f012232cc17786150216002c58f84770c36082c59284ff15ce2c9c5968f3502aa3b8458c866910e6240432f878713a63c8c7bf86b51d6e15b449489f1068e3d542228813157e145c6c483b51b2a1fd46d587111b82168454187891ca2067c3168dc91a7a29cc14687f712e20fae7508a5085ab024427f82d487a719241ce88d515a626220aac0911632274c592866910e6240457386b509fe24a44f882d5163e082c5938b2d068e11144098ab31572145c1da87370e2216845418a870f1229ec0d384ef07a6222444c86ab02aa0b2c298885903fa10bc2ec80930706027c1aa83eb09490f4e1da89f112522c644e9866915ca1df442c809312a210bc22d809f079e129405c83f105a2014c4b24347964a1ad459c822705da0ed42cd88da85ab27c44948b1913a62c94334887312021ad43248171164e2cb41de866515a60e741df871103c6172c1e989510b9a204c2228b38844724f45428a8c8403072c286843c8397083417441c995a62c943328649111e019c1df83cf0b2e02e4083c6490efe2b4c5928735020d0186045806083833d5421e8391033e13b452141078c1e194c1e64091820e10fc5928b2708b2024404686b9088a1604190868315ce3dfc35a84ff080a182c27783a3042202142d38ab107f2027c2118929085e27cc4c78117111e2b4c5a285990efe019c1e68b430c1e07dc388871f066a204c291832d08022ae453d814103be1df407941178642160420283f9164e084404285a7013e24a4217898b131a263c4f9856d1d6e2ac46648109084607bc592868309fe2c7c6cf84770132372408b8889112622646a881550e161c440f481c1101221940e44117964a2d143bf860f073a204c0fb8517065a0ed408b41c98432078a0e0c61502162c9438a8d891b2a36ac6e0800b0c3629cc17e85711ab21c440f487c314de25c452188830c620c8427f8f55129e088c59287150e161c446c4897108fe290c72888831cb224f454285db143607a431d87c315762a420aacb250d162a04592868b157212c208bcb4300cd041e34189f1020e19244478b451252) (ReplayFast.packedGroup 6 0x1514299406796360c8457484ff087a251c0d2819f099e16e459889c1137a270c5e38ae515c62b9c02486090a662c9c28589f300ce0fc435c800105d601fc4a383210092069435c82c505ca0bac26a84050a6602cc2858b27053221ac113820b0a760ed42af845b0286262c4c980d506fa10dc20580cb019a05143de83591192247a03fc07f0432053c38581e3044e191404b407f8ca60ed4113406789fe270c4e08ae906422cc42dc843d033e2b9c4a389bd0c1214cc0248b27099e117458d84050a162f1c1fc8419083a075c03f84ff15d2133c26a853301662c6c21e8049053221cc42e8227041614ec46983b5166a0a940338b2f01ea021404f8149055501fe03f84d50a6602cc0a1407f965e07bc10a83bb0cba17cc10c855b0e6e07dc58b818f119217642e58351065a04fc03f80f283af2ba419084ff087a251c4e189b913822cc42dc819f15ce26f4304853300922c9c267845d163627cc20283f9083a106426a80b30a162f1c5728ae303920f9410c863509fe2ba426785330166012458d886b10ba1dfc113820b0a76234c04f83b5054a03d41308b2f03060bac0eb4635829e1c2c113820b0a76234c1da8b35051e1ef40428793165e230417586348ca7116c39b864393161c443b687b7032d050e2998227041614ec46983b5166a0a94147806785d60b141728067013e19240a182608c6b278c0f146099636067c5e38ae515c62b9c5748b1f111e19242cc877f044e0ed44c1818d079a263c42f85ef8e221db43dc81b08bc32b4c3e245cd90e62b4c18587c50b96063c3668383103116e627384ce81730f3c05c459f963213fc208819f0879167646088e68b370e0c1b84563964a183c1f285230a2e1c441da8525873a28340f443af957e0eba167cd9f163e0934085887310de32d46c482ef059d141658f8857103d0f8e58c866910e6063c1f144278c922c7a1f2cb250c1e167c2ce83e482870f0c0df814287db0ae4282835a87c72c644398a04875f2c9454188ca80c3128c03081e4848b1cf423c422f847a0914117424785762cd20a2c4a3028a234a115c4910456024c3734243848e090c24841ed83da07921cac26707290e6639e87c30fe9075e22d85bd0b72075c165439584d220ca14ec29d0c850d1e388891e8677262c1ce85d507d90cde59a88d3051e08b2024c04915ce2caa142cdbd08f236cc38b81f50f860a1219ac9290da10cce41f891e85e309bc15c42e1978e18d216ec6b9080a0fe2143cb2516722afc38a88c48507108c1de42638d0e1f2a0cbc14f0eda1fd40cb81950f720b2c1018b36838f1a0c0e3422388620e741cc41c78f8e223c31a41c38676158a0ccc1a7162901261878ae9009105d6437868481470a1c14181e4810f1ee41654049809210fc27f8b8f099d01261878087011213fc0248b1b00a2028c59d82bd05be0bcc15f89648147028c439856d010e24dc0448b250092332c08486150216002c58d8ae71efe1ad427f8423083e3b844e98677149612545748ae315ca253c69e828d1b2e2c9c0e1844502ea1a3c4098abf1b1236440cc81ef02a639445928b2709363cd47aa85711d6e3a84791805109fe39945998223070216546e482768333012427f8b1b083e021c49b8089075a0ec41708b33057905d604381c30a3e149422c84450146012458d841f15d23b84210808915ce3dfc0258417106213bc02d8ccb02121854085800b09fe253c69e828d1b2e186475b8b1b00a22ccc11181c706fe0e040cc8d9d05460e54091826302ea0d220e1c4ff00922c6c57480870112014426783330445028e27f8049163601440518b3b010e022415e8ae7164a3c8c2b682df05e62ba427f8b1b00a22cec66581090c2a042c0058b190f0632d416d81c31b2e18646e4804b1d6e3a840448f7f164e3cd415f849b06f20cdc1998f55129e394426784c91a7a0f6c27789470f36016c7708d93023636b426282a315f1028e57480a285ab1c2c3b340a380922c6c043808900a213fc051822396660d1c1f140a39632012458d841f1dc2332c08486150216002c3c18cb505b6070c6cb86191b9215c42b68eb7010e3a8449b80891e462b9c7bf80a306620cd419b82bd1ca2399416e83db0c660ebc21583ad0c76017443486091a7a1e6c6c98dad098a29cc3fb8e711d0e26c47618ed911463d5451f41c796362c7c03681230252128a0e1c28d0f1629ba043cae9010d02367aa8554810f0c3c0e184ff00922c6c0288087011a116416a8ee10ada3adc6658ae71efe2ccc0e38049199613fc4a78d3d1eaa2c6c5998e65038632cc0288087011a116416a8ee11252088c33b8873164a2c9c24d8f35088a3c8c5738f7f15a60bc41c1838106661654264850d1b92104421383371ca22b4c084861502160a346cb856d1d6e15c4005842311c207dc19681350f36364c13b8ea0884f25941e787c50f2e1b32178c3e3057e0bc416e82bc838f071c1f182bf05e20b7415e430b8cca01ac0f141c7963e0a8c105810909fe253c69e828d0c2a042c6cb87db001618647aa8cb3164a2c9c24d8f351e460cdc1c083331ca2128c264862d034e13bc6e4809d04c20f0c0e3832d1aa204d418589dd1d4110462e8853102a21faa0cccdab0e5a39942b883371ca218b43198dc914e60662173c68f093e188c42c41c38092332c08484ff010e2c9c58d808d08b2))) (q (q (ReplayFast.packedGroup 6 0x212472883911d4102be69e8ccb021224a417a896b1aa232d445689fd13a61eca003cb2512522b9c5958bc715d2012427f89f1061e2cc42dc87e1087a067c59389f30196089c1da8117050a0124574802d15ce2c944f88929061e1f8459380cb093627cc79a84ff087a067c6e485b9166215b475b8f551efe2cac5e38ae515c63b841cc8117027e39440a3820d10be218c0a2865d02a62ba4573852b0be602bc27f892913e20c3c26784e100921f8406589f3087a067c2dc8b31178e2b945718649081e10bc5a283cf05d62d0c4c5836d165e0ce419e837d016e021427a827d000e0a3c3de819682a708546a881c91d41051627f843d033e34f4126810b00162c9424d8dc91e4615b475b8f5507ca053c38a8d89028a365458f8d9f1d4218646d5847707b6370453987f70722070452182ef12fe32d453789fd03ad051e0168ae315ca2f1c4f88ae909fe24a4187843d033e2c9c4f98049022e04fc7288399164a126c79a8dc90b722cc4791856d1d6e3d545738f7f1dc2051c32e8bf1051200b457484ff061e10f40cf8d3d049a042c0058dc90ada3adc7aa8ae71efe3b844378d891b2a18641ed815310ba21ac574892913e20c3c3f084ff0b722b9c5958bc715ca2b8c0248649081e10bc5a282eb14722d0c518898f13160b2c5978a61103e0e0c0ff8aa10f7212141e6428985d2223c4498d5103923a820a3c02d15c62b945e389f115d213fc494830f087a067c59389f30092045c09f8e5107322b9c59287e1019634f4126810b0016126c79a8dc90b722cc4791856d1d6e3d547bf8ee107ca051c0168ae909fe24a44f8830f087a067c69e824d0216002c5928b2709363cd46e485b91e4615b475b8f5515ce3dfc5958bc71dc20124437885d1b12365430c83db028a054a0a3c2e9029e223c4498715163e367c6a88d8908ee35646ca861b14de3a841ed8146850b2c64439890107ca12943fa4261821a125210ac8ad0b8e14920ebcd511ab1072669e824d021635645378d970fb629cc3fb800b0c3218b46cf8b1f1e462c944ee839108f2290c17a897105de1c543d68cb482a70b3c750414589fe10f40d287e10c92041c2078b45079e0bac1b68b2f14c220c408a807c81972cac28582ed0a6629840658b1e827f2c9449489cf1192212424a8a0302a5045e0f7864506462cba065c2eb081d02e6146856d1d6e2c7c6ce85570c92369c6a88e650bda0bd47388e8713623b0c76c88a3105a0c54794885b1daa3afc7558a671cda396452182851341025e4c78b2511922c5c19d40678f421daa027ce6504ed00b60168ae7165500b61908ae909fe2b8c5728bc7138626e44e08067088a10fc22c8b27164a00b44a383f707461e240f5804f0b4a2b0c2ec860b163221cc17384870872148a016c067087e2c94593845908ae11147aa8ae71efe27044dc89bd13862f1c5728ae306422ba427f802d00ce10fc5928b2708b2115c4e089bd178e2b94571832115d2012427f86b9012e139c5e58789150629ec0cf850d0332287c16c82dd054217641af838306ce2c6c4f9813f163e085437e88d903ee1b340a1809f01e9025e033845908ae0c8457482a1138627040338445164e10fc5928ac3137a0c8457484ff163627cc0e48b1f0ac6025c3058ad90cf1025e03389c3087e2c9430584ef03de13fc1908ae9129e2c6c22c84570d7211145738f7f137a2f1c10c80f5022e027c460877f03c6217404b402d963221cc173894f005a139c5e58789150629ec6e481990a1a2c645938b2510e60b9c190804909fe2b0c1308051083e164405c80cb1632103c58f82a3013a05ec092809303ad032e0658b27028a2b4c37542618ada3adc65982ef0c2a042c0058d3d051a365c30c8e5107b62c644398b25082215c459382e71e462c6c66484fb0f7e1e6c6c98dad098a29cc3fb863104c20c2c2e5813e84c32c7c6cf855d1486396449e85db0c76052475089b11d863b6417b8a3f060e3b5475f8eab14ce15640ca89b3099900b621f8b25088a148c38884ff064210fc592894f164e116422b8445158600b458c8873120213ec0e48563163d00b658d8051083e164456880b9028a2c7c1518a970232132404e834b0059075e36e8858832b2c641448abf0c4e0b2c4584149963221cc44d835b07fe1fac1c186d90efa1b341658ab3158e0654101402d805a13ba0a2cb1910e601ac56985e10cf210443fa414396361dfc2178889059504fe58d888f0c921664217898f131606c4066c8f10edd025e385814e80cf0c845748ae715c62b945e389bd1372270427f85b900ce2cc458c8873087a067c3088b250b3e03345978947034a1f84267813f00a2107c568833906f20f3c530852b012e2c9a09fc1ef15d213fc5988bc7163221cc592859f087a067c2dc8b1b0c1213ec59383bb0ac6129439b40cd89fe0c84598843d033e2c644398611164a251c024800105d62c9c0668049064213fc21e8947164e0bac58c8873033e2cc448084fb081e2c7c299850b0c222c9432983b5044d033658d841f0b9a2c7c29980978a16089c1da88971052261c145864280cf0c845748bc7138626f44e084ff087a025c03340cb963e0a8c54b40b3844e284c07a40978642251c3cc8aec80ff263c19d406786422ba427f843d00ce2c9458d89470fc22b9c4de804900fe298454e407f86420bac593840f163e) (ReplayFast.packedGroup 6 0x3dfc2dc843d1d42013c0598b1f08ee067c69e824d0216002c6cf861b1dc23cd40658dc916622c9424d8f230ada3adc7aa83db01720bbc65a811b10c6222444986bd151e35441de8d59131e262c037840b14de07246cb87db0cba29cc29187f70e2a2a7a08dc02d09fe2ba47708ae71efe3adc4948b270b722cac21e8ea1009e02cc79a89f31b922c7c23b819f1a7a0934085800b1b3e186c1ed80b905de32d44db8ae315ca2f1c10580cb0546133c26a84e116623d54174811b076a120c250832d1032045420d842114c9046e6cf8b1f1a7a09340858b2509363c8c2b68eb70732046c4fe88ad0e6d046e6a88d59039229bc6cb87db14e61fdc1c88a4312e227340e24117999604241468d970fb629cc17e80af1ca2273c464833f012e125440c82870a16214420d842111de1d9a057cdc9087a067c69e824d0216332c084828d1b2e1f6c5398d9f163e3a84494856d1d6e3d544ee87f70f36070465a8715157e2a544e9814f015e091441440cb887a067c69e824d0216372459889291d6e3b8458d8cc913e604241468d970fb629cc17e80b91ca2273c09f8495113e24140cb40b99b9210f40cf8d3d049a042c1468d970fb629cc6cf8b1f16622c9424d8f230ada3d543fb81c10e2a2afc143832b029e1db446381e907ca1d6439e865d1aa2072204bcb251252025c4ce40b3809e2ba4016800715ce13fc21e8ea1033e34f46e484cf16623d547bf8bc70166108c4f8872b1636332c028836d011e0cfc5978e5100b615c408d805904e2032a059cb2715a6013c574802d15ce13fc21e8ea1033e34f46e484cf0b722cc47918b2512523d547bf8bc715ca2b8c0598e510ae2138426a8f35031a15c40168ae315ca2f1c494819f15a6045c0288d3d049a042c0058dc9093615b475b8f5515ce3dfc7708ae909fe192420781c7111e27cc73283bf079e2d0c6c482e90732215c4b2837d1b2a085421082811aa202e20c6cccb00b21c5455f828704c6053c46388e10dc2296c4ab80b681971f1c1744059849a042c0058109051a365c30c83db1e4615b475b8ee11b1236446d684c514e61fdc318842b0c7621a451f88a300b23b6205cc2771ab22bda059cb250cca24a442487d71082191c1de8951012d013e01684ff15d2372421e819f1a7a0934085886f1b1236544398cb505de0a346c88dad098a29cc0278b1f1b3e25c4521888315ce002c30c82fd1d423c8c2b68eb71eaa3dfc77085710c6210ac31d8869147e228c76c80599d863994556404f95d213fc4398299000e133c027842313e21cac58d805106da023c59780590195013e79a8b25164e2b4c0168ae909fe10f40cf8d3d049a042c4378d891b2a21cc65a82ef051a36446d684c5001618646e48a7305fa217c42e800715ce3a8424d8f230ada3adc7aa8f7f1dc215c40c680510f0602cc72887f70d6618c4521842b12aa18ec3cd8869199602e423b804e831b13fc574802d178e2b9c7bf8f55164a3c8c5938dc9000e10f4750819f1a7a0934085800b10ba217c4378d891b2a21cc65a82ef051a36442b88ad3093624a42b68eb71dc22c6c59e864900a639940c680b308ee394413b41a59092175c16a4197831e01fa08bcb1b0c921cd4447898303a21dfc2cc81e9131e17ba059c4ff15d2133c19f834f069a0dcc0478b2f00ba016459f4007861e2b8c08b8ae501662c645e38b27164a274c17384ff15d22cc421e819f082216e40038b1b12522b9c5958227076a054c58f85330a161ecc07f8711031e0f943b685cb14061ee43db862a82a700b44e98051164a24a427f806b016e108c4dd836d079e17340a3ca01158502de592892911c21254388818f021a1ab2059c117000e332c08486150216002c0168ae909fe10f40cf8d3d051a365c30c8dc90b722cc45928b2709362c6c0288f23125215b475b8f5515ce3dfc5958ae515c63b840248227076a3cd40a38f35005a2b9c574800716361e0c08b8ccb0212185408584ff087a067c69e828d1b2e37242678b31164a2c9c24d80511e463d5477086650166108c3958e6506da025419f80b71b22364c6c4879b050e098c3a4859d196902de66581090c2a042c005856d1d6e3dfc72885710702165413b8ea081672c9459386651e6a045c0168ae909fe10f40cf85b91662126c0038ccb16363c8c4948bc715ce01240598715157e0a1c3e38263029e1d9c35188c1100a078c4ab826081672cac11383b50f06042430a810b09fe10f40cf8d3d051a365c0d28dc900160144494856d1d6e3d547bf8ee11b12364405981090c2a042c69e828d1b2e36246c88dad098a002c30c8a7305fa24a400082eb0f8a261c4938399131a21240f18e510fee02dc521895508f21e6c17a8cb51aa2172c0a240b3965e20c40f780b310922d0c7508e511cca0e042b8837b0b2a09da0a3cb1f0fb614cc5c38aa1054629cc2858b2f05fa3a8405782eb02a6108c4f5811b013e25a44c7809700de051a0a9cb2509363c8c2b68eb7130e264404b8399028f394442641458eb21da208bcae9005a2b9c0038b1b10e62c6443784ff1b92332c0848615021610f40cf8d3d051a365c6c48d911b5a13145398cb50f061e6c4aa8a431106002c30c82fd1e4615b475b8f551efe3b847328e710c5e1e3c2ed863b10d228fc4518ed91d8626c475040cb86720cf407540b7925215b475b8ee1124e)) (q (ReplayFast.packedGroup 6 0x2cac21f8b27015e39443168b1b125227cc4f8820b164a115c7aa8f7f178e2b945718ee10092105c6e48a730fee02e42738a7b0f120b640cc837f06fa0e041c1837b0946026419681f70d9a050c04f806d0786156c15240b98ae218c4728856d1d6e33240848d3d051a2c6c5928f35164e111405c80cb10de1c5455f832b0165032e6648109051a3c8c4b88a431cb224f42ed863b10d228fc4518ed91d862a1450d40b99ca215b475b8b2509363c8c22283e5157e25c41f540b7963232cc3df879b0aba25143fb86311b92290c72c893d0bb618ec4348a3f11463b647618a851435026658f820b013201b42af855b166a0a94147829d027a06fc15d40b3819e053a057cb1b125227cc4f88b25178e2b9457188c9150604fc22f889f0c8a0e745a4877e80b30c3c0168ae71656001c21f8b2515d213fc0578789033e34f4126810b0016115c0cc81ef1b922a0c2b8850d1ca229ec5938ad3125215b475b866509363c8c79a8f551efe2b945718ee1016626ec73280b90c921904665839902120a3402c8d970ade1afc6a882f508f2364c13b8ea080b334f402c40b3805a2b9c5958007087e2c9457484ff015e1e2453d8b2715a62b9457180b3157e1f1c17088850596032c4f583b70e0202da065cae515c622141658ad3125212541de89c90766203405b40b3805a2b9c5958007087e2c9457484ff015e1e240cf8d3d049a042c0058dc9150615c47288a7b164e15b475b849b1e463cd47aa8f7f15ca2b8c7708d891b2a02cc4f889eb199639942b58109051a364413b8ea0816700b45738b2b000e10fc5928ae909fe1e240cf8d3d049a042c6c48d950016372454185711ca229ec494856d1d6e2c9c24d8f231e6a3d547bf8ae515c63b8424a89c913a615ac65a82ef051a364473280b281730ef41df898f13160b2c0f188f1078223aa05bc40b040502ce7508276815f13fc574894f15ce2cac0038b2715a624a421f8b25088a2f1c5728ae3016626ec4da80b909de07bc057886f0e2a2afc29184b114b6230406588e0815f00b45718ae5178e001c2228ae7165610fc593892909fe2ba44a780b3137626d405c84ef03de2c94332847f1ca234f42b88f551efe03845e38007088a2b9c595843f164e24a405989bb015e014427f8ae9129e2b4c592866508ae2b94571888f0c9227cc20781d1077e0f3c5a180b712ca0e041bd84ef14c20454210811103de19e40f1810d021e0f8c369841701ea0ac428e852301460882070cccb00b1033e25888c10cf1032e33c814e80b3372402c8ea0817302bc5698b250cca07ac02580b7163203840dd81bd10e6228422f87c505ce1fd440985d112a216da051c0a304f902ce27f8ae9129e24a45738b2b000e10fc5928b27088a2b0c059886f0e2a2afc13183410a4619e40a780b8816700b45738b2b000e10fc5928b270cca025c7288929088a2b0c27f8ae9129e34f42b88f551efe2f1c05980cb13a626bc58c80af0ee613bc6e481ef0cf2078c06789290c9227cc10c83bd12920f92067cccb00b23a82065c4ff15d200b45738b2b000e10fc5928b270cca025c7288929129e34f42b88f551efe12544f88ccb1b92016475040b9908e189437040b783d6012c1858b18816713fc0168ae9129e34f4126810b001636246ca8ae71656001c21f8b25164e199404b8e510ae215b475b849b1e463cd47aa8f7f1dc2012425d8dc90166274c3028b19196a0c641ad82ef06f60a342ca8d911d42399413b40b3805a2b9c5958007087e2c945938665012e394427f8ae9129e34f4126810b001636246ca8dc9125215c42b68eb709363c8c79a8f551efe3b8424a8e6513e21cac665838106f604242ca828d1b2209dc75040af9636223c0834097805a24a45738b2b000e2c9c21f8b25088a2b0c22b8ae909fe273c46484950e560cfc1c184c9122e06642e78952811f0f3c26f405b925227c44244007861e2ba427f800709b6133a027c9291566263c4ce4007861e2ba427f843d033e16e45988b27000e2c945e38ae515c6013c58c887313a610441738097084627c458d805112ca023c597805d00b604641518b1f15a6054a04bc02d15d213fc21e819f1a7a0934085800b009e32cc177828d1b2e18645718b1910e62b945e38b27164a274c1738b3108222b9c5958ea11b92133c2dc849b1e4624a42b68eb71eaa3dfc770809713a621cc4948ad300d602da04bcb1f0fb6082c4018a7305fa138426a80971632274c24a88731ca2214424381a4812f025c21e819f1a7a32cc177828d049a042c6cb87db001618646e48a7305fa2c6443989291d6e3dfc32f8f350171025e58d8ccb05463cd44ee879b07f601be2af84210011013e0168ae909fe10f40cf8d3d049a042c0058ae71b92133c2dc8b31164a2c9c24d8f231efe3b8402780b3163e367c23b861b00de27c43958b1b067e1e0c72883db1e6a02ba037c4ff15d200b42678ee115ce2b8c5728b270b722cac21e804f01662c7c6cf847704161354270819f1a7a0934085800b0c363a846e48b31164a126c79189291efe2f1c79a80cb0f06045c27f8ae9005a2b8c5728bc715ce3dfc59385b9165610f4750804f01662c7c23b819f1a7a0934085800b1b3e186c1058f35019601442678b3100de394404b89fb125227cc19f813f1686033a037c02d12522c9c4f984ff15d22b8c5728bc715ce) (ReplayFast.packedGroup 6 0x1a0c2cc40578ff6015c336441b895204b220bc8450509104622c83a281db16bc371809301d90ffe5538ed687e31d3433843ed93ca175c5418b0287d71bb40cc43e3911a11521e6c3b315a6113c58f43c38a6217f445d43bb800e2ca21daca9d16550ece56a8b26875f1d1c15a892512bd0eb645886b506a50e6e23b8717163d0e662eb88730d4d0e5e0f185e90d510b0e1618d630216093469e8b7f1ac906ae28681aa87272c8c49883ac83eb07d45914391861e0fb20a2c8fb118623f40a2438b95e62caa0f6c0db03d9025e186809687132c8c4f28afa8447088c5914385888e2caa19fc33f16310a16500828486f32c3c58c4373967a2c6a1b7c94f16510d7e5258b2286b31304591428b82020a2a1a8c99d16450d2e2168b2a84330864594414984e20522027c04f164508261048aa0864b0c9433d406b925e01aa195c92f06550cfe36c8aee867b00fc076433b8cde2c8a191c60f03d223542df430b965210f45bd84ce85d71d641b042e7951607fa172cb1910e621f2170c20d076a2a8c2f942dd95a61d5a129c71104a50b565598ab9166d0b3e1738b18808b2c640228116858b2c6c2f4867f0a210aae43987470fc50a963a388ac85472ca426d843f08850a8645381e0853b133c14bcae916410a36543848e85132ca427384c6850f1d54590408f9306023c4c04285917e2022140cb070e8625ea12fcb1f09460794248807704bd09fe4668371008e01340f282e503c109f64f883be80830b64020426b93a608fa131c26704d209fc1cb839b03c9098627280190036265a12ec38511a5096654185a0848b0cb4301402d8b2600b210cc4ff061e132a10ac6bf163d030633b80c10f2a2c62101c887112a0b2a0fac2cb130907b6391870283af0a4c251806102c612420e4cb2502ce13ca0e3c84f15ce14ca0e2cd910fb636b439641c19632189c4e983b8832b3d342aa8194837f1d1c3ad41bd8bae2a0c3b8419d833a2cda0ddc4d7099106966cf84b68333272c7a24111810a04420cbcb1b19961e0c1814195887602ac57482d6831b1954755864f1d7e27da0b9c36f17320dd2066c3dd0e8e03344788902819b1d1c1ee80cc82bf2c8c49a866680fb2c8c03e85a71632024c4e984c282a727c457f414f9ac635942c68b1d03ea07b20a4c09f0d7a04620a1ccb516322c6c665878302bd04fe2ea87ea82470ebc592411b963227942eb85b4822f0594030411589b215f414b854e8223059c3fe410d82c21242083c3930711020e0418468817b02f41d140e186e202541b640bd817a1692025c9f10095033e59288c712ed032e58c829314ed02ce215863a815f15e420b40a3964a1c2c50184b081332c7c105855b04d6097204bc40507462bb202cc37b0702028a025c77f07990126251838b11a500b633d81e0800f0c3c02c8b1f01320a8c02884771b3e00b45738b2b000e2c9c21f8b251e463cd47aa8f7f178e2b945718ee115d2012427f8eb70ada15c44a78d3d049a042c005861b012e39440258b19196621cc4e982ef051a365c3ed862d015e139c53d8789179614346e4841114e61fdc31880b3164a2c6443984111a7a32cc177828d13a60b9c72889291d6e126c79189f30292032a059cccb019e39947388e870bb618ec4348a3f11463b647618a1b150a396452189710aba0d04306879b03d2176409a80e0815f025c7288059163e11dc6cf84ff005a2ba44a78d3d049a042c005861b009632cc177828d1b2e1f6c3168b1913a62b9c5958007164e10fc59288730ada3adc24d8f35088a3d547bf8ee1016617442438dc9015e3a82059c02d15ce2cac003843f164a2b8c0258ae51632274c5e38b2710e60b9c22285230e2a02dc65982ef12523adc02c8b1f01320a8c028820b1b3e126c7aa8ae909fe0e7405983e50d9a2f941c1872b092a0ef43fa809f076a206403684ed083610841358265115103860fb8814819f264405940cb8ada3a840ca8a9e81672c644e98929163e082c27f81f30c4621640bb83bd08461cac4b2832d079e032a025c0971ca2016458f84771b3e13fc0168ae9129e34f4126810b0016186c494856d1d6e0264151805115ce2cac1058007164e10fc592849b1e6a116422b84451eaa3dfc7708049082e012c4188dc909de0f6c0f7809d010a17ec28f8ea109061284036832d04d60b6427384d5016e02cc18c8129081a033c09240b384b202bc00281e913e604640918421025902be7918d3d059e09340858d9f163e2c9405987c31a7a09341468a6f05de356465a80af1aa102ce6cb87db14e61fdc1c88a4312e21c5455f80b2819f1084469409789fe00b4574894f15ce2cac003843f164a2c9c2228bc715ca2b8c4e78a83012e00b44e784ff15d2253c4948059163e0264151805115ce2cac1058007087e2c945938bc715ca2b8c02584ef03de02142fd851f09061284196872b1686033c09f409796320c4443986230c3a0b9c09f852313761c2c04b40cf82e6264426140cb92d20ed425040b990de1c543b640b7964a1c4452d8522815f1d1c4fe409980b233240848615021613fc0168ae9129e34f41468d970fb615c458f84771b3e002c30d8b1b15ce2cac0038b27087e3c8c2228f551efe3b8475b856d015e394431680b700b233240848615021613fc0168ae9129e34f41468d970fb62c7c23b8d9f0016186c003844515ce))))) (q (q (q (ReplayFast.packedGroup 6 0x115622a8b208f0f1e1c2ed476f880a1dba3cac58d155e293a3c7c7430f0f399473647859636107c40b477b89b61dea359c37b0d651dee1bd82d306ad1dde58e88930e8e284231bcf350dc90d964ec863681932c6c064887e80c70d9403144f7950612a2131c26309ed1dc65658b2685df0bbc53789ad101e0bd23b7c0390cd91db651184150e021da623b86388ecf2c6c66487bf06051d96537878b02110146028848c88ab21cc22a475b931e1e9c57e4741963a1d4c3a0438f911a1c6a12ec98f0f4d0126024838f0945012612e80488b0b16143ac4757873a25a23a6c6e30fb5143e2c9850f03c11d2e17a8a4e8d9f19042d446399b3a293a2f0cb2909ca28822dcc711105d11ee4c582cb08f61edc2d443978e96353c0058b1d1b921afc31c874b163a21bc57486cf16562ca46a7874d164e2f1c1eb8e510c121c9430a8ccb199232d42bd867f064a1f3c3e6895908fe16e423f85d70e8e22fc3c283970cba17822dccb250dba068404b85b88c731bac31c474d9b9234f435f858d049a096c3a44109821229bc4d6880f155d1d2e1dd8b228e4b186c30445218a422c8a30bcd3d0b1a2c120f3c50914a616340f38d3c8a43232455f85210e4917f630b85fc8e931b6437186398c321f6c31c42db8c360b6a3a1ce8913611cb67448a1a8bb73a242ed472b9d0e286a2e3c8830b8d1c7e4418e728e331fdc2e347178fee39ca381cdbf12891c066df8a4285870b0c6ca46eb8586365a005c2c30015042e0858d948dc7042c6cb46d98216002a2a6c79b0a9914263cd8d9285df0bbc284461585de1852084c1090a1103be2738501099d015e02b80ee875f0ebc58e433981fe1b62199c33316490cc619c8b2881070cc4041444188822ca2204c40916451b864d18b208b2f165c1cb41ed81c607b233fc67f164106ee0dd8b288cbf0c3432f464f8342193a36ecb011651035e06d80d686df0dbc59544eb802213aa26fca0309bd051e4958146889b2634468844c898b1d1c3ac84c4850b23cc49c8284868b0d1421846d98eb21c3c3b846d18c4e0e62367cae7164117f630c85fc8c7329cc31c45fd8bfa18e230dc1090c290f5e6e483db07ae002c30d86191b2a3624594856116450f5e08582c3049a18546a88d4f1a7a04241778ccb196a0f5c10c8b2a8d8b2c7c6cf84770aed15be58f8d9d0ade15da35ec64915a62442359c2d305b1186e6cf8b1f001611dc30d447d93e614920d2c47d0349132658c89e507850ce627284c881070cb419c808282631fac09883608d5b082c0b2403f942e00fa355c87510d60b2c59146a7841e2002224c4490d89069658481a48d4714041f8469181fe039c4704111802a00345308110874b0e941db849489a304d409b84d10a8d1a362c488ae8887110c26786070a02052a235c92b08d51a2e35a88c9030d1a1e4f884948d0b1da40b484e708d119fe3418594807f00fc01e87668cf719244f8897c8cf32f1c17443ff9d4616241ff466f963617a444984b08ccf0b2c429839c83cf079c58e465392822caa2b0c653164114f629e8e650ac1197e2028aec8ca7001c35f8b1c89d72c9400a82cd09d5031e06388230b4d120e241876a8c9f11644eb44f9852613e2220c4410d95183658c86770c19190e5928a83016d044e04980850771043e089810f06c11906425826d163d0e2e7aa8b2916563dfc51f843f071518d64398b208c6339942b886328c5f1e347554195905a0652036c4a300d9091e4698246837713c40dd412582c610b2023c129008e04921c3c38704b911765918923155211722bdc8f50af518ae09388e288bb117425a4611807a139420283170acd132634984c88c1721cc5904609963a353c2c6825a8bfb071453945f1963219dc2cf43c792522c8a1b7c515174e0f1a10ccb2906de2e9c10c455193c215422f7c86d10f22cda2f6c05306e117964b38b288bc3235c2e245cd8b961faa2e3c62f1cca39c22e0c7210a090bd617782f48b7b16d42d845b9936e2c8a2dbc6b50b6116d635a88428b4b04d409b8a750a8d096e6ac8a6e81db2c8c22989d501d901b6036825a8b470ecc59387f50f3a0d822cfc9ef163116764628b248b2b2c8444984548afb2c8c49484528aef36ac6e04563826e292212acb1b113a09522aecd631aca1ebc3da8b3682e324d40b8436f965213fc187836e85632c6c30782b10bc9153e1ce8a3b03d1144647a87848a1b187423f44f3964e140427f85c1163a235434e857680972c6c447864900950b764f882dc89db1a4434684c289c32c7438e874089bf1c642d144d7907a2c72004c4fd0011105e0f1847f082d133638881bc8013157c00444cb95a61412262c7150ee1130644980e8896f183c2de44b18d9e2c6a156c3b3055a17d2254c5d70ecd0b261648a98894b0ecc56785f48943040407d810315a61492247c92d12620ed2043c3c1010d121e4528b2883132c7444983dd0ba5056e0ad8188890b140418541959e7a195c0ca448397ae1d920e4cb25059a0722204c17f08a6269c0f441798be205e4204447996520c5c1f8445f87662b344ad445d8d6a061a08dcb190d8622043138bc302350fc659484db0f810cce146833281af035c23f83f0888f2c742f387a106c10b9e49087b105cd10e63208991131110de295893f04f910b6105849084fb1924569827c88432c6c32489f1111e) (q (ReplayFast.packedGroup 6 0x15c43958ec31db20bdc7508eab1d7e3b54183882d0cb61b9442d82c71e8a3d1c770858714d612bc1f783e9144a04743cc897b0692151c6598424815b111c4f8873680af2c8c0d181a701222c9c1ff8029004a00ac008800d035234f41268609163a1afc6c48d910e4e2c844468b250a8a136c728843f1e4a1b8c6a7800b1b922ba45738ae315ca2f1c14e8f5508863dfc280871b0ba60f7c24c87a3015a3a840588d3d049a1b8c3da800b0c32372453982fd1ca21c645928ea108560b4c24c8f7f0d7e3624590888d1e4a1634106820b039611546ce8299196a0bd410a8a4f1cb21c7c02b86b50e4e1afc590888d0c0a24a4569839d07b2045c2048b1f1592076c2a5411782f203b42d88877022e0b0202bc057003618a4256897b1e6a15643a18a850c7a3aac7628a25032902c62fa83b507663adc49b8f3511c226f44f58e651dc206642b5857104ed02b659284db087e2c8458e888d15d2110c14e85010e361c9c2e98bc715c62b9c2a2835311be087c2388357015a029c058820d0416086c10e8455143a155c58d40b18a8a17d41da83b3016224dc1f4839311c20ec447482f914d212ca08bc429158903ce58f8d9f08ee11b2064c545022d024659383ff034e068c0148027004a00ac0d481eb164a3c945918ea105022c7469e824d0c12353c04880e7164603fc24c8ea11b9234f412686e30f6a29cc005861905fa18c42158e65139e2c845e38f2503d63adc49489910c7627cc6658aaf042a2bac3d78ec31db20bdc064892913e62c6c4c88eb701ce03fc24c89cf16422b9c7bf8f55178e2ba44468b1f050618040a1878d1d563afc76a8307105a0c54794814910b5032606484550c46180423a82830d55032658d8eb701ce2c845738f7f1eaa2ba47928b2502861e347558ebf1daa0c1c41683151e52216c77089bd083e0ef404f80c9025212b43c68eab1d7e3b547928f551efe0c1c41686e51e6902467508dc9163a34f412686090dc61ed45398d4f0016186417e8631085639945928f2516460a044e78b2115ce3dfc7aa8ae90b1a02441388893111a21746658b1f1d6e2abc46789290ada0854339863b15d61ebc7618ed905ee129c0a185d701e624a44498b1b15ce3dfc7aa8ae315d229f41018f350dca20b40a488a281e727f40c786810c4e0632048cb230ada24a47508dc9163a34f412686090dc61ed45398d4f0016186417e8631085639945928f2505022c847aa8bc715ca2b9c574843f0b1a1514048820b07923adc1d9863b01e621cc2eb8455089a15bc6658aaf042a2bac3d78437000627f429c84e702d21fa4115846f0a5e11a221bcec31db20bdc591856d1252273c75084350d02291c21b4091964a15142b689291b922c7469e824d0c121b8c3da8a731a9e002c30c82fd0c6210ac7328f2505022c845738f7f178e2ba421f858d163e36743d886bf15a62c6c6658d890f062abc10a8aeb0f5e18f40488ad30ada24a45908ae71efe2ba421f88730bae3adc7618ed905ee113431b8b1d029603bc4fe4637886a1fd431b89bd0de9024665a81430f1a19347558ec51db202447328ae71efe3d5457488571d6e3afc76a8307105a0c54794885b058e3b842c389bd0552201c1df409185d20a6404886731d6e1eda355c857163d1806311839885072c6c3788177050604720c6cd890319052677089bd083e05241de44a78f1a3aac3db441b8fca1f9c30040f38ada372458e8d3d049a182437187b514e6353c005861905fa18c42158eb70c7610fc1e483b30abe082c23b85450a6624a47328f7f0b1a2c8465a82f5042a2bac3d78ec31db20bdc0798ed51d7e3aac3c6814312f6111c2928717086a06fc5458d89149e10dc6cf82e90d56054a079cf35060e20b432d86e510b63d14253867310aa3b840458447022a0fa4079841b16351ede7928ebf1daa0c1c41686368deb20b477088a2889b0ad4077818e85032c845738f7f1eaa2f1c5728ae315d210fc58e8d3d049a182437187b51a9e002c30c8dc914e60bf42c68b1919660c44361887305ea188c6c48835042a1bb42a285c70856399457587af031a11540e583b5126e3adc2b6863b1d863b6417b8437163e36743d88857149e332c31b882d11460c1c7708ed5137a3afc2268eab05021e3221bceb70bea0ed47bf84771e6a1b9441688a3060e3b8476a83ef1d7e3aac3c6897b149e367c42b8437023106363d78f7f111a2c7c6cf8eb708ee293c2b68ec31e6a25ec76c878d0c9a0632376c6ed10aa1bd40cc47b58fb6071435f8d888f632b9c5748b1f0aae083421b88568f5f15c455541cd88ee073210ac58d14a608523d4ca8b0ba508562c68dc9042a1afc3d48d9f0f5b369c3cdc477082908566c4876c83db24a421841438b1a372469e81ed042a050a3cccb190bc620ec1a443ff96422b9c595413f950622b43ac813f03d106562c483ff1db60c1c17b819481232c6409380908c6f3d5431b464d9cb639943c68e6d1d561cb4762864d05ee15b476c4717856a15be223852488832ca4009800f0342110212bc56f1b120712127ce590e2d014602980508233093c12b811883db2c6458d8783196a332c6e4858d1a7a050c25586bf1b3d037e06f80db0cba07b2241c75903d2175424141bf90de06fa3cbce5b0ab11a3626e89a487ff1a341ff4287963627c4341888f116d06a60d482871639) (ReplayFast.packedGroup 6 0x2c8c313887101721fac1468a7b0bb2199c1d642558bd209521d6c3ad0b5d13362e586c089971e7c3d1858485b70b6c29c419f833e2c740d48abc882719d42e44179963e2b4c0bc850109fe052c209860f09e5112e390844a8337066c204434b96562b344ff8aa9125a0d2a22dc6270b3d07ee0fd8b2883a72c8c16584ca839f074c0e7845a899728b42d644c98c821cc2253cb1f0e4e15ec58f8285099512963ce87110e8e06f223ac79d0999103658d89f10d910f7e28084ff09ad0f461c48b2287872c64334887312010f061e082ca8737160421f8532872729b42d442fb863a03820a7cd891a7a0bbc6c8839305f610543e48d890eda10541cd814e806f2c9401b83c31656213c15143c395ce2c82151cb29061e0a8a01bc84f006d0d6e26d830f05a60dec1ad43a180a6162a183c8d70b7d07266c48cb30a7236446ce8da703922c7a125c685121508ae3ac810e81232c74393889d07a2179c250871b1422238435b84fa80bf0834105881e806f2c7401b8b2111262c643348b29164a1554595843f0e8e2c9c2a28b23061e21cc22381cb076a17d449b83b307e2140415a89f10e6d00de58c8b210cee21cc58e87471b923cd45938b29164a1554595843f0a8a3a845918f25061e136c02f8b29164a136c1878b19164219dc59189d310e62c743a38b270aaa2cac21f844f076600dc446872707c601ac14e87d5103a110c28082b50ba61d5c46a88d711ce0f0a01bcb230aaa15b475b8477196618546c4810b0a7207146e48a730bfa3cd47508f251b22367c6d384150b8e10ac2b183b912f6396c04886ff1eaa0c1c5948b25061e1554595843f1b122c8c7508ccb0ae211dc2a285331b3e158c243801f1b9232cc1dc897b1a7a113c10584db16322c8433b8873163a163458d841f07ee0e8c0b083c905a6092c1158241046e00dc25143079dc2228c4ca84a70c5e3afa02fcb1f1b3a223439381cb15c62b9414e83b5091e12947aa8487088614042b6805f056a174c1ef88e10f460c1c1db85510742175c264424b9e4a3adc2b68cb30c2a042c29c81c514e617f46c88da7082a171c215863b1cb6024437f82f71e6a353c728855914ce3aac75f8af1132a19647328f35164e3c946598b191ca228942c382c71e523cec3a2840d1e9211d47a28f47161a092a2b1cb250aaa2ca4595843f0a8a14cc187805f00ad07ee34984c483931c040fd83b880bf2c940b381b703921a4c02f8a928aab2b9c59045519b1232cc29c8d911b4e185408585fd038a29cc728871908563adc31d83b90e02045c37f82f70caa112416b80ab0aaa3d344ca8af11d7e290475543b99a9e0ee458e45499966152458c454d99661d9c58c454b93d207a20fdcd89196614e46c88d9d1b4e353c58e81fb1631152658d8cc90f7e15422a3cb130ed21c0a1dccd3d0b1a1d2a183cb19086a0c1c0cc862313be0ee229ec5cd03c507ee0fd8303082a0b042b14389873a0e2210ec1fb0b1a08720fdcd9d1b4e2c7c20a81fb0ed914e630a86088a5f1bac3ed44a78c7a21844348f290cb23cec7a784a68a13119428444b393e222da1e9c9f112520f4a20cc929044509f649c827c881b152425940d381a6106445a435d86fa10341ae44b3887612ca189c40506260fe2284c46105b113a659480071645021e0438a7d0595139e58d80bf0f09131657486ca894f112425344b381560b5a16dc1090f160b6a253c4a705ad12be35c85a6810f01fc38780871215129e2aa80aa8933196479a446d9e5211b2163ced5058d11d62ff8f4a85ff0bfc32b4471905a195a236c82d1e7d11a6761864a889b1b6430c400b80161862224cf7f0c2510ee7bf843a81573dfc055443795ce2caa214c5a31639109643784c48813262c3ad433982060ce2199c4db06650f8e1f18b2084ef09dc591440795ce2c821c3c68d164901261c3804887d719e459043c988922c921c9c3930a99083e107864e81af1a2406b43b183521a921c9c2ef0a110d3e0458233841615141194315869e178a16dc2db14dd047e215863c81bb037408f421f939e087a186cb1913a61832183c3eb0dde1bb217cccb5032d0bc6178832c829f1cf43e1814e8583338437b8cde81f3008c01080f8829f23940a742838bd2070a140c303016109de4e7857c843f24a4343421d94461e6a10dc53d1d55076e6ac87648163367c0588b1e834f0c341c0876e832b2c9455f88c11025063e7518aaa831b299c396414995d61eba08bce59012102c652987ac815b294c51140918e3e1e3a031c5711621015e594843f0ebd00ae01e85d90be100a658e87a10ac9007e0d181a7163a34f412686090dc61ed46a7800b0c32372453982fd0122394438c8b2509b60ffc21f8f25164200a40138025005615145918057163e02b4138889319962abc10a8e590e3e1e1c5748ae7053a071c7aa8f7f1d423adc3c7856d0c763b0c76c82f7003e0fa477088a30cb6216c76a84071d7d007e79a8eb71e4a2c9433680630036007c51e86e5105a0c1c2748ed4815b0ffc592843f1646015c58f820b0a8a024459381a31a7a00a40d38027004a00ac0d48f55164a2c7c49484771b3e2c7412686090dc61ed46a7800b0c32372453982fd1ca21c6426d8f250b1a2c845748ae7053a071c2fa8f7f0a020ecc75b8f35056a15b40568b1b19962abc10a8e590e3e1e1c520863b0ef6))) (q (q (ReplayFast.packedGroup 6 0x394407382130ce6195422482d7015615544ca8503149a399439f42a5895a195422482d7015615544ca8503149a399439f421b9dc2228c32b88611d7e193c526421381f6039c58d8127119e047413883a0807f2c7c152821b052e2c8c55f819512622c842748b1d11262ca421f84db080e1c544378747061e0fc45938501088e14d41ce803f0c4a15bc09886cd0766231c1c1845305b2275404484630fa6084a10dcdc9164213a46a78d3d049a2c742c6825b0a5e29cc7288ccb04ea093c0ca893f16520a9426d85eb080e3adc1cb8719061e15c479a8b230ada152c75082b3022e050c37f879704363afc28183090caa112416b80ab0aaa2a241638a250b0d0bfe39f86ff149a228c75f82fe854b0a5c59084e9163a169c4498f23080e3adc72883971b92353c69e824d0b1a096c2978a730e321d1c594830f032a2c8c498856d157e3a840598b2709360a942238f350c022c842748b1d0e8e224c223839d157e21bc4f88ae513e610bc571873702621aec56388c706c20f744e4857c8c03332413a81170dfe0bdc32a844905ae02ac2aa89951146180477045a79b922c842748d4f1a7a093458e858d04b614bc5398e51199609d41278f23080e3adc1cb87190ae22c8c2b6854b1d42045c37f82f7164e126c79a865508920b5c0558555132a140c5268e650e7d0ace38a8b2110de13a458e874716462afc31382ab007e0e741598a0b0d322852243cb29087e22cc243450395e23adc75f42ff90c20bfa1a5c65515e20d2a1a0cb2908b2140a0cacb2109d22c740ca86bf163d0bfe1848a8905fe0d022cbc655069726541a0c449068106560ca8b288683155405582d7852e0b5a195cb210d062c74449874710de1654223884f05c20a744f9832b0a49065631e884f03290cae28081030eed06560ca8b2b087e1514299414d96362c842748b1d06561a0c1f0840513860d540a385a70b2e0e0c33784e1029a1b32154ce650c6506565938b2316422c941a58abf12520c3c2b883971ca213a458e886f0e2a190458d868313e21654427865b007a139433384450682065431282a88cb72c7459087471636224c4278447164a2afc4948ea1054a1804770865a8ccf2c743a38893088e121417082b50e6d190614b8b2716462c84592834b0c9a3b8427485711d420e5c728865b064a190410484ee8c832c84592830f1e6a3adc2748b1d0e8e2b9c24d8f23125212143338ccb112627c432086290a6a0ecc39b46678ac215b42b88ea116420e5c72884e91a9e3724392852f14e61c6405988690caa112416b80ab0aaa265445186ff155639944b0465b9d6e1584791856d1a9e372469e824d0c1214bc5398719016621a46e48d4f1a7a0934304852f14e63adc5908ae70ada0e2c45186ff155639944b0464f9996372413a864e8caf11b424c844905ae02ac0468f350e65193e732873e8c9b160432f464b95ce2c82320cb2110de1a0c2ca884f15e918f65738b2080972b4c025463b933e17ee2b88a4c81d32c6c2f380e90bf612c2025cb1b0d06012a2fdc6e906f103762fd809d01b91806591839d13720e7c2be86250f7516be58e87a10719121e5948317090d11f644984470a6a11f2152cb2510de2c743a380ff02060a9429a8195088a03ba2b7cb1d0e8e224c2b7403f8b5e00fc1d6427b8c022ca2125c0930d2a092a139c4fd09e209ec13942238e2a2c8c54189cf1192019c11142839a7a1e520cacb1d0e8e224c22383e10c1e1d640ca828306c118e602684ee82632c740f48759026118de49489f28c532c743d0882084f31ad414d42759b3e2c7c309879a83db07b45914071825200e41c0807084e709cc13a82790de612ca311c6b50665106620c8b228abb102c173443196461cbc2ae8ab70861186655785ac8bab332c3928d4f163a065c2c6891c80b70cac02d40678baa019a0f6c9cf03d90cd655f89cf11920cd21a2c73707660d121b2c53906ca1c92023c241008d0d9665a83651995184e3928d4f163a34f42c68aaf123918362b689428c0310fc24342a993220eb208dcb1d0b1a353c58c87bf1cca32cc51282a902363622266cb1913a613322e8c555011a16f439945319632174443d85308bff052455585ad12c236240918e508be3215c1f145e38996130a2edc77d0225172e4ca85548b7b17ac792400b8586002a0edc1db0dd511ee388847a8b5b02b43cd86390e01166e280859a8b4f051c0e145a39646263445c458b9966185429c874d14e61d2438c86c31ca116165918abf107a0e7a266c6750999095612a8b1a8af71e5c10d433d8ada0cf22b5cb23073e0e742de45658aba26ac3d545639e6a1cca29ac535176e0ad216dcb1b113a19ac16d840d04a71d6412981e88ab31ccc046445b88b62c622a3c0ad0a8d112e42b844a829f36240f3814e87a703ec08183d283b71c9430d81da811b3d3c046443b9e9a10ea2aacf4d0119154672d871e88933d542244469961611a2215c42b08d1152e585863a872b2c2c31e433d8bb618f2125c33d163108763f5824a83cf079c10e435b86b60e521d6c7f1075913ee24888dc89670d6c419439b87362caa252c87309490f3656683cc85b712cc58d41e785b6079a266c4cd1631135e5918b1913a624a433b887d0f6511d62a58b228897112c0f1438996462afc49989be851b2c8c15588730e8e11d41c440b98a42) (ReplayFast.packedGroup 6 0x24a44e78495043e108c04d8cb50c4e1e040908b2109d200ec58e86d1099604bc1b08053026604741ce80bb056e164c14e41218676266c35a81b51085026e0af8b230076021c5928b2109d22c9c49481c7163a10fc2628bc709ba06d40f68b230ada00ec59080dd043e332c2748105010e057c5928b271d423b8458e89cf12522b94571849513d606641b281c70f8e37246a7819701622b9c14b84231d6e3c9430d87490a5e29cc31880b310d239940a486ff114611045e3898f13220f741b080531e6a265424c844905ae02ac2aa867310aa026c093869b02422564000883083db0cec35a88bd1186210c233895906b21fc42e487590fbe1f940f4871d0725071e59084e9020a2c745e3861e83331c1421840dd964213a4043815f164a2c9c26e843f164624a42c080bf0642107c0bb830b042e002427883fd038e258c14f832b01b9057e59084e9163a00ec0af81990ea61d4420b8b26833300ec0828b231252273c36387ed0ffe0faa0bbc3f3029900261538008810f00ec59084e9163a1d1c082886f07d61f343e7847f037e2c8c4e7892904462c9421f8ae502ee2c842748b1d00761d1c082886f07d62b9459181bf083e02fc5e38ae3137a021c45e86e1008600ec59189cf16421f343e7847f10de13a458e8747037e172433885cf083207b41ce8053156e1f9c08e83cb04a20334097890703f905de24a8bc715c605dc0f188bd010d05de59189cf0b92173c20c81ed0d6a142c55b88e90439021e5918929139e2c7419d8419010e0f143d085af0fba04cc2ef4145933e08aa082ceb7020a2c940a2843f164213a458e889304e22b9c571885d098a037477081051e4a2c8c2b68ea11b922c842748b1d111a353c4498ccb0e4a14bc539861b0e9200ec31880b310d22c9426e843f1252273c593858d037206d479a81770162065c65a86270bae1e041878199040a2f644c8820314fa298c19c82e703d1081619d85b507590666237827908cd05de5918e651dc215b475081490df62c8c4948895110e265424c844905ae02ac2aa8f451e8e297c5348203074a23fc19d40dd852e10fc0378321083e02fc2738205029a0c2c4678aed038e13c41fe80dd0a6e258c0fd812d05220b240f2826f03f10516591856d1d422c842748b1d111a224c665861b1b921c943a48d4f0a5e29cc13a85c701662c9c437863d020a3c944948895110e2f6401d8ae3010e0cec0a2803b164624a459084e9163a2254443886f17b22b8c0438bc70ada3a8444688931996186c6e487250e92353c2978a7304ea171c0598b270c7a04147928b25139e09c420f80bf09ce26f446783bd147a027c3f7812f1e6a1b4413941459dc221a473281490dfe228c1418929139e3d147a38a5f033229a41d283b711ee05141de817703f90a0e238844905ae02ac2aa89951e6909ce0a182731cca18ea139cebf03ea1bfc119ce65029107d617b834a820b2c8c494803b139e2c9c59084e9163a22544438bd907c20a14571804f02be0cd44648abf104e105c23f857d03ea17244c68409073a2a2c53c871d0bba0414212422b8ae2063210dc5710a95070e37f88a3132a155405582d708761954434857108d101be2bf84fd00dd06566a78283163905362c088b300ad039658d8b1d0bce26a4258403f9652178404486ae807700ec5908ae7165500ee59084e9163a1afc59084e9163a1d1c01f80e5164606544988b29087e00ec44984e5061e27c4427829d0a022c9c15a8629079a1cda072c2971b922c842748d4f01ca2c9401f8b2709362c842748b1d07c23cd4594830f06823c8c75b803b112615c40ca83971ca2353c6e483250c96025c49f8ee116463a844f9856d157e399431980b310d2195422482d7015615544ca88a30dfe2aac4b08a730a5e14e465a8389136e225c11581c281cb3324392852f14e62c7472883970ae200fc59282a90e8e2c9c01d849b1e6a3c8c75b8b2909ca00f41878195127e2b9c59189f30ada39944b0854b1d422aac37f82f70caa112416b80ab0aaa26544518ee107520e9c0a68501066100ee14b803b164a2c7c594830f007e2c6c1928341164615b47288b21072e37242748d4f19961c942978a730e323a8475b80b3012e3b8479288690dba13943598f350ae206d40d981b70c7a01c4732896115561bfc45189950932112416b80ab0aaa0d3c51e403b965200fc58d8325032a0c3c1a08b230ada394459083971b9213a46a78ccb0e4a14bc53987191d423adc05980971dc23cd4593893f09ca367c58f857109362b9c10d8f230d660fc41398e65042610542ea8cb513a60a4c0b3815500762c8c0ca893f164213a42ea8cb513a608cc0aa80e50d5d086e59084e916362ca401f8325061e0d045918b271b92353c66587250a5e29cc72885711d423adc2b680971dc23cd424d8ae7072e1c6405988690caa112416b80ab0aaa265445186ff155639944b04213822e0bfa01fc297164213a458e8213112600fc592874716520c3c0ca83f1164e14042238535164624c459489f1079a1cda109c84f164213a46e48ccb04ea00fc7928eb71ca20e5c6a78d3d049a2c742c6825b0a5e29cc38c8b1f0ae22c8c750856d0c7a045c05986ff05ee086c5928b2716520c3c591863d0ada3a8479a83f11e4a15c472884e7054a06541f783f7164213a458e863d0a023c9459287470ae2)) (q (ReplayFast.packedGroup 6 0x19dc01b83b3158e089c28b84570f6616440fb883d07be2a2c1988081013a05ec196807d012608fc4c586630bde0102099cb2312523c8c2b68ea11b9232cc30a802b1b12042c0e28a730bfa18c473285711e6a2c8401b8b27163234f4439858d0e8e0bd410a85ff15d60e5409981a501e6338466f8ad300d6199437889c30c1e051c09081e3088a173417688970eb1057e1e18b2082032c8c4948b1913a600ac01b80ff81fe040423a4139964e00ac01b860f16520c5c08285bf03ee20f41ef83cf090a233422b832d01020cc2099cb230ada3a847328b27005600dc24d863b0c1a07d475b8ebe825f2c84591856d1d422c6433b8dc9196618540158d890216071453985fd0c6239942b88037164e34f4439858d0b2a0bd42d689c30bfe2bac0a38527072a215c079813881bb3724659861500563624085809b0a72071453985fd0c6239946a78b1d16422c6458d8cc9026615343df814f01ba04bc5918ea11d6e15b40a4811f0dfe0552097c09b163a2c84097809b164602e409d4155964615b475b8ea107520e9c1d585711e6a2ca418b8b27005600dc24d8b19068205342f0833107463c8c222850107be07ac0fa839d1d7e293439f8e51119227941af85b10c1e18742008723082d04be5938b1f15a60f6458d8557163219a4099802b006e27c409782550c1e19741838856827700ac23b8dc9196618546c4810b0a7207145398b1916361efc58e8cc91a9e15340a78e651d4205242fe86310ada047c590866902663cd401b8b2713e204bc307813912f615246cf8ad300d61c9c32483d3084209543b883d50a0e21cc2ca8711101616a209ccf231d4215b47328b27005600dc24d863b0c1a07d475b8ebe81bb3724659861500563624085809b0a7207145398e6516322c6c3df8b1d1992353c2a6814f15d62c8409985fd0c623cd469e858d0e8e06940a2899f01ba0eac5918ea11d6e15b419e863b0dfe3afc593802b006e126c2b68b1d16520c5c0fa8f2309b610fc1e685690a6a27c439b40dd96322c84439809b163a2c6c449866900561d1c0e581351e4632cc3df8cc91b92353c2a6814f1cca16346c48d3d034a267c30a810b0a7207145398aeb028a17f43188f35164e00dc24d8b230ada0cf4750863b0c1a03740fa8589094e289209bc3b30a2d04d6594811b887e0ed206ec02b1cca32cc58c8b1b0f7e2c746648d4f0a9a053c30a8d89021614e40e28a7315d6163469e81a5028a18ec30685fd0c62267c19e856d164e00dc24d847701723c8c0fa8589144a046c5418d9f07a60b6a01acb29116600d205ccb29016315141cd409b96420eec59140839ca2084a015cb21163221c404d862103e62ca405884e501ba0c3c5e38b231322274c494830d005602e44cd85b1164a142c35a890d087e0d4c0418040825f2c6458d88930819026e58c8b230c4e2c84438809b16322f1c4e9887c81372c9c21a80b101ba08646e48cb30a72353c5908b19052e2ca418780b9164a015c0cf8b1f163a10fc24287471e4a21c479a8b230c4e15b47508ae7178e0704097813502061c1409b8ee11d6e026c58e88930d62062a04dcccb0b1602cc434865508920b5c0558555132a228c04d86fe825f02c406e821916422b945718bc7025e2c6a09bcb29052e121c2a2839a826b2c8c4948b1913a6189c59484e5036a15aa099cb19163619a426040b996462afc58c85210162037410c8b2110e22c743138b2909ca0c3c5938bc713a624a40e0899b15c62b9426b815510fa1de424f81d5131e1c7402087a707061c4c42981d31516161450481fe816332cc30a8d3d05de1b8c58c8881052e0374594830f164e2c846e48ae7178e2b8c5728b231d4215b431386e70ac2274c494845b03820eec7288b1f1b3e1f6c3a482e50bb2127458e8d4f14e6163417a87190162045c08f81330e8e2c8c49484cd1632274c31388810e2a0e2455f84c312b2201419784cb017104ce5928f2507e21dec27884fd026604d436a812e826b2ca4592843f164632cc58c8b1b199612ac66f8135026e169409c813b03ca26344b185b711bd04ce79a8e51164615b4750857b0c1a07d475b8ebe825f2c7458c88811646070449484cd13a6189c5908b270cfe0cfc36d895903a6168c545877682432c9c58c81050b7e1e7446b853c820b0c8c59340dd96422b9c595409b8a5e29cc594830f19662c6437381b91ca21dec08b85a5050102365928f230e76165a043c5630119016e59084e9163a016c35f8b1e80b72ca414b8105087e03741068b2312522c842748b1d0e8e00ec4e787cd010e2c6c341889313e2016c1878b27013605340df84470689026e59084e900762c740438b1b01ba1f443e68b230d06016c0828b27087e24a41cd8121041a117c01d8b210d061f3402d89f109d22c743a38ae515c6273c5ee8001117a0efc235841b0536027c4c5809b0126110425781fa8243010c4ac4105964213a401d808701ba2c8c5928abf1192273c57187cd0f9e2c6c3418b1d112624a45728867009e15f420d8b27082e167433785e914f206c41c640dd964213a40438b1d1636224c341861e8137242c1ee89a70995021e59084e9163a026c3aa815f164a10fc262808681372c84274803b020a2c745e3809b11ea23cc370409b964200ec082808702be2c945938297088210fc2628ae3178e2c8c06e8ae509ba) (ReplayFast.packedGroup 6 0xecc2f985f50112142c476811302f206d415a88d301ca08c4049839e81470a5c0908b211b922cac02d8d8915c62b945e3813300220054277830b0a021fcc27584e50c0e082c59189290ada399409c8d9f1a9e0b0c3628a73002e3adc750800b05fa18c40598155100611dc5938571163a131c0af871d0e46028c14b8121164237245718ae50022005459584ef0616016c27584fd0266082c591892910062c9c27880af01f6263446387f5135e130c2be80930a160bb419b80890225028e0f480e5012e3b840bc8089059a0bb479188690716228c37f8149155610544b086df1ca214e41b286630a1a32d2048cb27006e13943f98607163a13f427881010fe62c745908607098e00ac01b8b2716320c2c2808b2b0416200c591892913a6028c58c802b1656082c59189d30ada24a475b8ea1100611dc6e48d89196618540858539038a29cc2fe8d4f163a00d47708037164e1ad404482cd044e14ac1768f23076615042be8897131615947328631027602cc1fd88690716228c37f8149082a16b436f83031b3e024466540a3837206d443981b7059e051c59189290416024c30e8729045208c4285854104ca02a446483511506129440980a3073a197423f8412828f1b9c17284c30b3e0d5c1ce898b131e26342658763070607fc1d74101963e22343938ad312262354080814682f313f405784f1025a0a4c08981b3166a234c56e415f964e140448988d5028d055600b8011002a2cac277820b1d6e3a844018477061613c427e87f3163a139426380af052609c44498b1b1996025c09687251dc21b7c20a81490dfe228c184838b0112044c0d98246828f2c7428087590ba504e614b8121164237245718ae50022005459584ef0616140402d87f309d61394303813304162c9c58e8293111a1c9c56982250ba6244c02983cf11aa1d645698b23125207cc4c88691084626bc1ba84c314e20cb209bcb27163a1c9c4f98ad70ee104ce0088015165613bc185850100b636243f984eb09ca181c593849b1e6a353c1618b1d0526005c0008b1f1b3a0f64446872715a605e40a58e650ba6244c106885711aa2b5c41b8b231d422c6c6658577125215b404b872514e63b842fe86df0c6210540a4811f025e228c184865508920b5c0558555132a3c8c166872911da024c2f1412f8ada3adc37f412195ce2c82089c4e5007a0d72071cb1f01c61702088c98b13da0ef205bcb25016e0f7c3c440dd8c862c94541892901ba27cc10041098c1e1d640f4871d0d9d04161d483a3063a009c1b6410181ce040206ec043082d02e6728857107ae18ca052c109163a353c2c686188137362430d810b0e4a07146a78b1d1a7a1634557854680d715140884037805600da020c70d014a0e1a01ac03515ce2c8201ac04101360eac06e8b1d006a0414015809b00822c7406e803516422c6401b82ab075611dc05c806b1b3d041658f806b96322c84015803705562c8c0808b19164201ac5938ad3005600dc30788730e8e19944de81210fea19743ce85cc806b2ca418b8341006902e60208b230ada3a846e48cb30c2a00ac6c4810b013614e40e28a730bfa18c475b80b30756399458e8f3516422c9c01b849b16321b7c20a81490dfe05541dc88730e8e25ec31d85031d7e0c240fa86551e46112416b80ab0aaa2a241638587144a13dc040ca19051901f659189291632274c01580370202041409b87b28083026c58e8b2100822c7c4468b270e4e2b4c1ec8b23163200ac33b80dd006e01f4560802b16522c7458c8b21006e0aac2728b1f062e0ec458e888d164e1c9c58c88730a6101f658c8b1d163e2234593872715a60f640158b29062e19dc01b81010c1e01f42728081088a280435084850616174c3ce84f281032c9c01580370c1e107c59483170272163c3fc82110c72121203ecb27005600dc080860f164624a458c89d3163e223456983d910e61d1c33281cb0242111432e82ed0b9a1e743d94041964615b47508b190056026c59080dd1b9232cc30a8d89021614e40e28a730bfa18c473285711a9e2c7479a80370172010416082ab0e5e057c665830303ce2bac0a4839501022ca418b8b1d163200ac01b82ab068213941058b230cee2c9c569806b0e4e223422184570b222b045948b1d163200ac01b82ab09ca2c8c49489d3164e2b942808a8b07620cc443d809d02f601f4089898f131617ba040ccb306063c8c015856d1cca3724593803709363624079863b0c1a07d475b8ebe808302e4791802b0136037420f8b290012082c591856d1d42372465986151b12042c29c81c514e617f43188e651a9e2c7479a831716422c9c01b849b1632274c4948041164624a458c89d3017200ac105809b196614e46a78b1d1e6a2ca418b8b21006e2c9c0978081088a0bb4242889705161dda040cb29062e3cd404d8b1d1a9e32cc29c802b017204bc1a084e51642224c59189291632274c5938ae50cee037420f80370c6a198404083b3158e089c28b84570f66164441e83df15160cc40bd8ae30bb50206593802b006e183c58e8b29020a16fc41e871d079e0ec43ce890e8083332c09984e50806040402084450d420bb440184850616225c3d98eb709e21eac05983fb0606053c0a486ff03ea3afc31d838f01e50106080820b02722ca418b834109ca2c8c4948b1913a62c9c572802b0416)))) (q (q (ReplayFast.packedGroup 6 0xa4c2c083210002151421f8097041a1ca4004816702260a4c10680690fb200c40b28b1e8013053429540018b02012c58d8009064204c4063816f000207c41078459030600fc5518b27090a1d0448988d703c500fe021850b0226016c0008b230d1611640ae81a1018e0834149804b1636270400483210c9201e408980430002116410780130012031c0b7858100962c6c4e0832102622c74324863f177e2c7c11e822707d20fdc020803e80f32c7c118815712da09143c9404380021164089805b041e0574063820d0526012c58d80090d4e01a42488079006214b411784268063024c59189c10642044c122845c8003012c58d8009018e044c01880c3018a0fdc35c863f02de04c458e80010d3a160427782e111261a0c4e0832116462c9c24280e50a4a1c7427087708063031c10680310262012c0898b1b0012031c0b78293163a224c3418b23164e03a4021865d01b901061498b1b11261a0c28583510cc62c8c4a6824b164e2b94142869d0a2203f432e845114fe0ac42e1403180962c6c0048649163e2efc089805b052616040988b1d11261a0c4e08321030e18442728405007a02bc07486b504c20d541be837f1646032c285853b01da01041ce81f703ca050409e82d1166a014c20e80311451032e2518293024a0182063c131163a1d1c04b8131163a012c58d88930d062b9457189bd13720ba422b811308b21ae42228b27001218fc15880cb022627040048975018e130a065c5bf12e6044c4e084c3018f024c34b80ca812f16040988b1d00962c6c593811311261a0c4e0800906420c2c24287470a5226e44de86450c7e155c072820b16461a2c04b84e10cba0f7a04bc7f5073a0ecc4fc845280af10fc00881fa8097044c1908ae7165616041a08581064a025a020c113030e00f40208378801300245738b2a808309ac07b4009864204c40898009008206a40d188b3138226f45718ae5002204cc3498085009604e410480c713060f3c58e888d164e107c393890f064e066c591404b80820c84008869303de26f44e08057164a06a40048131163a2c6c1628b2704fa012c0f1885709bd015e020811300b60c8403580110d2501062c0832100ae044c2c08321008202fc202841f07f20c941d383a90822178202bc057164901060048131163a2c6c4f882c50082215c13e8b268083044c1908009163627c4341837300a600c40988b1d058a0a1c446858100ae2c9c13e8ad30d7a0604591860f12522384217819101be078c0f7867d09de0a2448c40098262044c58f820b0b020c8458e814707660f1c0208683112627c40048575058a014c0188151116603c4222843f09de2c9c59281ef159a10bc5f385151646252c285868b14b6170c4e187070b8905460988b1d00120104449868302262c7c105814707660f1c2c0832102a2044c190804113e204c458e88930d0600242ba805300620f1c2c0841116462c9c21789f3090a26343bb415181e2111421f8b27164a2b3421785151646252c285868b03260f7c2f240f18766089c5668b268063068c06280308013044c05f8041163e082c0a383c70b020c84098841f064a00240a8815516462b841f488b3074605dc0dd8289061607c41078b25164e140415681830d160a142858a330e82209407881e301fa0f9a020c147163e0c840898b1b064a05440aa88b30746044c58d805b064a2b8420f85810012139c10583c705260c840ae820f02ae1e4415681e50a1601043318093037608c4519823502bd0556089858106420554576415f84761fba0a8c113163e0c9457080bf04160a4c2c084e5080a00f404b815106aa18ac0ab832c82a30ecc2c088b3044e2b345934147828e044c0a88b1b07520e9c2c08321005a11642f04151828e2c8c08983a9074e22cc1f7893f163e082c0988b1d0d06224c4f8897d13060f3c4c9817b028e24fc09883a9074e0fbc1f481130b020c844f88b1d11261a0c0af877f0bce0544016820f08b2060c242857282bf2c8c4f8898312fa0f3c0e88735163a016c09d8293030a2c7c105805302e60db427e804912de057a0c2c513005a116459384850eed05ee1fa86d3005a1c24029845902ae0cb40b9414782622c7c58e814716361a0c44989f10efe16645738b23016224a44c181d102bf263c5938b1d030a07a438e81d515ca2c943078ae30f4e1ddc3888a8b033a16a20aac4050225051e32681128277138c14a413995a62c9a099c69f00222982098cae704322caa090cb2b010a0ea406180f5045a09041b74113964224ec01ac58100690406187831881f703841a440a3915a04c2048cad312520a5c4f881530cf627cc5088447011203bc39b81dd115902263938a11088e077c5458a2708f61cda041c0ff1646130c4c6839d04a62ce41ef8a09140e12d200bc9f10bce192436940159cca2baa008c011002a0a5c0908b2b09de2c845718ae5178e0c2c2808091052e04845908dc915c62b940088015165613bc185850100b636243f984e50c0e2f1c27e813304162c8c2b689291d6e3a844018b2709e2353c161800b098e02bc1498e650272367c3628a7305fa18c4059815501462cac02d820b002200542778b230ada24a400b8eb71d42200c23b84eb06162c9c24d8f350ae2139426387f31b1226444f98b1b1996025c0bc87251dc2022436f82ed082a0d4404140a38146) (q (ReplayFast.packedGroup 6 0x3a8475b80410052029c2c0803506d2013473c8e650e7e293475f81411e461514021811a808304740348349025628cc05a815900f622d406c80bc80630c842c0843d051200c4591850109fe01045918b1d16421d1c44982b5088e0e7459289f115ca24a431b81650e6e231c1d98ac701ee142c2be83e513a2272451a818880832c7459088930b021d1c1e6848f088e0ad44f985248063082c014cb2300522c74016c007164100a658f802915a62c9a014cb1f164e1c9c59180410b022c8401a8747005a19242a1802900be0c9c0188b1f164e1c9c59087470052012c23588d71402264425b404b963e1c9c59087470052192444685050bd21d741ce807e80632c9421f8545091e03b425084c9092205841d181eb0a0a27c41df402d964e2c7c3938f351d422c8c2b680411a9e3adc6ce801d1b9200d458d8ccb0e4a076c12b8a7300960ea41d38031088a116421f8123005a2c947918d891a7a126c4458195014a39940ab8a2b0292005410d897b00e900c658f804116462c9c5908b1b0642160420f89290e8e1c9c446800115ca26f43488031121e174c1e78501151603bc4c38479131a262c4c78b2511e2028a03fc929085d01d637f863b0339012e326803480832c8c0038b208047224c010c4470a9d00765908b23000e2c9c5908b1d0e8e01045918929000a007458f8ad3111a0c840108b1b083e03840298361137a00c2010cb1f15a62c741ec80db00a209f44ed401d80960fbc1d383a90046008401a805b04162c8458e832d062e1d1c0208b23000a16041b8837700a602840288b1b013201bc22c80dd087a133c415807300ea1354147826502560a7c216801d057614645e887a50e9e17da028cb1d0e8e224c31b82ea80970084020831716422c7401a858107e22c941808f230046000402d832d1b92362469e824d021618240e28a730bfa1d1c2c68d4f1d6e2c8c21980f9000a193479a8b1b1992224c31b8aaf014a39943188759002a0d840c0805301c22d0c0c880f3028a267c37f81411d7e3a8452640418a0213c427e801d9b92016c6c480011a7a0934085803516462c840038609038a29cc2fe8b1d0b1a353c59383211d6e10cc07c85811cca18c40cf8b1f02ee2bac0c0801d04e2224c58d8ccb034202fc557804d1d4203cc0a4863b0dfe3afc57883090262034c1d181150a8a03f4021824100fd007607c805b1b12000469e824d021637245918b21000e18242fe81c514e618c47328321164e067c0bb8aeb03022c743a3858d1a9e3adc2198005056a059458d81a100a63a842fc81490dfe0144593803500b62c8c0008b21000e2c743918d891b9234f4126860902ee2c7c2c68d4f1d6e24a400e8433000a00843ba87590f4218dc58d8ccb155e3a84079863b1d7e2bc4020830901a6012c4e7828501ae23244f341a180b62c7c1058d89000234f42c08dc9006a2c6c66580bf083e2abc75080f3029218ec37f8ebf15e20c240698115087e01a20cfcb21163a1d1c494800515a61c9c446848d0ba6014c3ac80310f8a108c1e7837b06e9067675f8140810f3c942368499010e02aa06ac3a301aa07820cdc56d1535066608b811e83033adc0c04197831a0cf20c9c08b010a0bec0f2411b8746046a0c8c423081d0446494863709422b4c32481e902a6044412e418f8ada047a0c5c34d062903ae30289d301d5061e58e8d4f0285061679188a305ee034e79a8b27164a3c8c24d80d2824710fc0918b2683071cfc5268ebf10c20c1454481390cb216f42ac80aa8303152c234856d031d05ee7518eb7085505de58f8d9f039905ce21189f1102d05be6e4841482cf274c155847482cb18dc50840c984160322022c299008903d627780110bc1034e32a80d281ab00d406180f481a7172c05540d181aa03440694133806e1a3c59340ab826602aa0afc7470895005e44e801681ff2b8401a40e789a62ca2071c0e701fd036e06d80e282bb14d458e402b80560722053c0a7006904ee2bc813a80df0a9c03740dd841603744014123824600ea01ac0351651055e2fe863082ab34f4052414f9a9e2c74181814e815702ac16b41518756194a0a6cf23028100ee01d802a828f2c9c24d80368157037405540ed81ba03b2090c0dd024101a606e80688083037402040b181ba02c2046c0dd011904d606e8134828303740fa413d81ba070a09cc0dd042504ce06e8448826303741c5412981ba0dba092c0dd0769046e06e8384822703744cc410d81ba14ca07ec0dd089d03ee06e88aa81ef037429640f181ba17d2048c3d3163a2c84447809081db046c595409780762c8459482cd080a0d6c02186b9012e082c1ff409782ca124404b8465003e078437e83a915ce2caa074c63f022103965268e650e7d023e31f8991011d037e75b856d148903765738b2081970c6c1ce40c784160e041bd80ca814f0ea41044099963620c413f850f06c6026202dc05b0055026607d811c812f1014259409595b6098a03fc099146d00260048b1a80f321cc254405580aa01fa034cb1b1006257202bcb23131a14fa025c4db080a0c5c2a2843f05a6159c16c8033012a029c2398161074608241504043840e0432020cb251e4a28f479a81f4807f2c744c684cb0f520b2a018c7a10f3a2382004c12910210006590800115ce2caa000c11300b60c840008b2500d6015a000c11300b6) (ReplayFast.packedGroup 6 0x34f4126810b001a2c840038609038a29cc2fe85c7016600647918169163a000c00981a91126111c00f86370c1e2f9421a8f35064208cc37f81411d7e006c22285a1150639442b880e4805b10b41348267004a15bc36683b3020e03dc25f827e801303fc00480f700e610b42518237008d009608187110211008e31b89f1163a2c84449892915a6054c16e84a10111006e000800d03522c742c6805b1b12372404880f30c5d00660148b23001a000c00f850b0642160401a843f01fa0454230802f099d004e02d80290006142c79a8dc91b12000469e824d021600345908b23000e18240e28a730bfa15b4750820b006a3adc00e8b1b1996139c05f80a7083e029425185c7085a02cc0398009003e009c24d811d0026000469e8d4f19962abc6e4805b1b12029401a8b1b017e00a45908b1d164624a4750820b003a04741a4812703ee006458d8035005202fc2c6805b1b12372408c80f31cca18ea00cc0f704be11143938ad31116399400c863a802708cc1a48ebf0dfe1ab40a640098b020e8c07d40039b92016c6c480011a7a0934085800d16422c8c0038609038a29cc2fe856d1d420c8475b81a9004639442b88719016600b47918003001214740098ccb014a045c37f82f71cca1cfc526850301a50026011802d164a126c7918b230ada3a8475b805b1b12000469e824d0216372459080070c1217f40e28a731ca21c6405985710b0200d432f8f351992002200cc167030d004e7918b251a7a09343048b2300b6362475b8dc9012205dc79a849b164615b4750805b1b1234f4126810b1b9218242fe81c514e61c6405981170dfe05040728ebe8013029408b80e50dfe0672001c023005a2c9402d8035015e101459189290052082c190800d003a160400c8013001e116403980fb01ba03dc21683f707de0ecc2af82690482128c1788009000604040b980390c6e1cdc35a83550c1e0d1a00cc029004600b401a800d04160c8400e8031004600b402d8035015e10140068b211646001c014820b00020c8400e85810abe156c01980290abe0ecc011802d164a016c01a80af164624a41058321001a0074013802f00321c44110804909462d0c001873909cd00660068025006a008c202803b0032006c0808623097900ee591805b006a008c057802f001a009c01280c50052156c2af83b3005a10144948b21000e082c190801d0b0200ec014855f07662c9401a80af080a2c7459189290416000400681a90b022c8428f83ef099e2ce426a833300d2073c44986370ade028c0fb8193167d00ee32f80d1163613d431b856f051e07dc0304033874606ac08680fb035e115c061812105c6034414782bd072100c607b812908ae12ec25f841107de009450f82bd05be0bcc15f8104805f00340138035018a00a42af83b312522c84003820b0352160428084f1097e04341f780690c6e05742b7402d80b600d405784050052082c190800d003a160421f854501fa02c4089835b034e136c2af80430192133c1d1828f012e00940544023801a2c845918007163a00a402d820b00020c840d4801d0b0200d400a854501fa0454058855f07520fdc1f780230d6a230c464801f0236010c1e480490482128c25c80090bda0142011c05b00522c8400681a900022c8c0038b1d002a02c41f783e907ee0ea42c080fd0abe00d408a8545079a273c494820b0642007413b882502fe26343ac8023051a011409f4023803e046c02180490482128c004889300a215bc15b85ec802b2c8c4e78ae512522c944648a83009e0d4402b817f0b3a262c09f871110ea21ac478855d073900365938b23005a2c7400a8b2316421d1c21f845708b211140148581016e00c400a8445164610fc2c080b716421d1c0178459006a115c35c800d0066142c0678773062624a458d8423004500ce014801508b200d422b86b906421114591843f0b0202dc590802f041604a41d9800d0ee628bc189892916360d9c1b5808f0add00c607f80d51636027c4498447073a01fa017c0290416005422c803508ae1ae421f8b25088a2c8c00e8581164205441d484110a3a0ca40178007164100be58e803316462c840038029003a005422c803508ae1ae420883a9065200bc2518b23087e2c9446481eb0a3a147c0a8820b088a2c84018805b03ae10b4110864315061674157852303b2019c55c848314aa07cc0f280770e9e010458d825f139e2b4c3e28497009500ce01d84050ee600cc0178b1b0946224c4f882210e8e02dc2238021073a231c46a8a590b760e0c48a83548097235c0af4041804203a44fa80cc80631d1c5904015938a0c842c0843d09fe37240188ccb00960054000805b1a7a36240524015802a016c6c440158642160421e84ff0062332c6a78b1b083e00d405f802909ce13f427884c7003a139469e8aaf009a0c842c0843d006a13f401884f100522c6c20f80bf093602bc0348e6500a609ec79180dd025a15c402d84ff163a2c8475b8ea1164615b42638d4f1996076c3928dc90bfa071453984e50e8e16342e380b312523cd4144801515561bfc02081411ca23afc4e7818b050a035c31d887313fa01e404180f308a20f8a026cb2509b202c407e8069009a0e8c0ad85ab03ca0924467404b841600a2020c0350052139c00e84a30b02037458d841f017e0c8421e84fd09e23cd42638b230ada))) (q (q (ReplayFast.packedGroup 6 0x1f402e811c8027125447c88f50052007c0018893052e111c00980190c6e1b3200fc00d00022c6418886770c3a21cc0de870b1091006e0068a830e8e2ca4003830f1192273c58f8029111a1c9c47a80d70b9e174c029859b122d00565938747001a2a0c00089cf12522f1c00d89c7120a0c6c47c8ae515c6013c00a87a30f421e7c1e084930d9a05f426140158002273c4948bc70036271c47a80290416008c3a380150a1624140068a830fd61dac4398169163200bc0ba401b8046016c6c48d3d049a042c59480071a9e163412d81c5089a3a844f88ccb01362abc17e86310036353c2c68d3d049a096c10a401b803e063c00d4023801a3a844948033164e004c79a800100b6362469e824d02162ca40038d4f0b1a096c6e48157038a29cc65a82f50b5a007c0c78ee1028604bc01185fb004d004e14b8b29079a001c1878012804f228c18480df004d00ce5418747010201e200dc0011dc23c8c00d402f801a2a0c3a38ae5009e23244e7892901261e4c3c084c31572262c265805510d623c42058a8b03fe0b9c48480ca803721a4069819b1145003e187805b015e00342a2843f0d5a039c19680950a1210b2001c003005a2c82001cb2916362c8401b80310002016c6c48ccb0c36042c00781c51b9229cc2fe86310ada0a4c1058ee11e462f1c00d8eb7006a02ec04e80331d422c9c05984f9045a21a406988a30336007c0bb82391cca019400e834916522c6c00180850035000e002802f0a16000402d8d891996186c0858b29001e2c6c6e48157038a29cc149820b1d421e0c79189290ada00347708229045a05a475b80b310d2034c01c8005001a016c6c4861b02162ca400781c514e608644c889510006007c0bb814f111a1c9c65a8747073221ec08440399146130c0cd803900b6082c017850b052608a40b4822d1b12332c30d810b1652003c0e28b1b1b9229cc10c800d050a3a843c18929111a066c00f814f196a038c30e86970d3a0ba424088570b92042201cc177003d00ce58d8209010a2ca45908037007a1394187850b0a76146c28e8033099e122c593802f02f20d0c060403784322c7201acb291636021400d402f8002016c6c48ccb0c36042c594800f1b92055c0e28a73001a0a144648ea11e4624a42b68ee1005e0d442ce87471d6e02cc43480030e221d8400f839d02ee1a6c2f8403380022ca402d8d891996186c085800f1b9217f40e28a730c623a847918ee11cca00740c7886901a6066c451403180de0c3c02d89d5139e274c301813b04c22c641bd837f018e016401e82930a7628cc07582b901160a7c0fc81e480070004770800301a500be000805b1b12332c30d810b1652003c6e485fd038a29cc3188ea11e4615b40068ee11cca3adc059886901a6228c37f8a83003900a658f83d9005100b6594805b087e01ac0124029801a199420b4027951219642e880aa804b2ca400881fa804739944cf401f9cca0522008c31f00210076728806280370c3c14b832501e90066321815d088a1212007c0070e4900365948b21061e2c9414b83f10a02000402d8b2500322c7c23b8d891646001c6a782c30d8a367c0058b1d0b1a136c21f8e65164e15b475b8ea11e4a3b841e6848b001a003c6658d3d0136184c0ca8aaf05fa18c42a980b3029221a40cd88a3010e037c31d8dc901e5006679a800100b6362459180071a9e0b0c0058b1d0e8e16341878b2509b600dc21f8e65164e15b475b8ea11e4a3b845698727111a004c58d8ccb0e4a071400d8b25061e136c21f80188037052c2e987a500e2292425682970916003c69e809b155e0bf431880ad016621a432a80ab0aaa265445186ff02de052200cc5010539004e006884f0d45003e01b8b2500b613ac0358692801b24a458e874708f900265908b2909b610fc2a28007061e2c743a38893052e0a74223812501e2140431b893f07660574292400180022ca2001c19b11450006593802900b6082c6c480011a7a0c8400681a91b922c8401a8b231d42001c58e8d4f0006142c0098893088e18dc0048cc9014a2abc00e801f004e003c591856d1d6e3a846e4805b1b12000469e824d0216003459080070c1207145398009199202946a78aaf163a000c285858d0026007400f82330dfe06a455c802301e6224c22386370c1e2f942fe85c7016610d479a832102d2006479181411d7e006c2bd844504b23942007c42d001e09a4133802501ee04a436684bf07de041c1b8401d800200340d48b1d1642224c22389f1125200a4105801d0766003c39b807303ee0e8c0d580b1035a05b40b5401d81ee1044094400f80b600d4014842d0ada3adc6e48d89000234f4126810b0c12071453985fd0b8e02cc31b800d03522c745908893088e10d44f88f350b1a24a41d982430e6e03cc0128e650aa2051479280748013000c285802900b6082c006801d006a02fc053841f0012107c014805b014e2c8c009863700020034590800703522c7444984470006142c69e824d0c1224a41058d890642372401a800f003e2ae40118177005a0064791816900b62c8c0068b21000e2c7400980010352224c223801f0c6e10d479a8dc91b1234f4126810b0c12071453985fd1a9e15b47508eb70b8e02cc01782f5196a21cc27b8e510ae2045c37f81411d7e2934732873e805f2c8c2b68ea11d6e372402d8d890002) (ReplayFast.packedGroup 5 0x1e7400c8447125227c43288b1f0c6e00842178429000a027c036401b964e2c7c2ab83d915a6215c32e88d70b7e10e43074015964e003424d8f35002e1a0c02d8d891a9e0b0c7328014803308341058556802b004405c85711b9200042b680031ca23b847508eb7016604e453980150d89005e6e480111ca2000c02d8d891a9e0b0c6658725038a29cc12785711cca1cfc0c683d70e32005c0068b2709363cd4000805b002239440018d891a9e0b0c39281c514e615c47328ee116463a842b68012802f0cf40bd40139d6e04e2001c01319962ca402d8d89164237240018155000e2c8a001c2190026332c3928d4f042a00645948b2300262c6c00b80311252016c1058b211b123724665872502ee22343a3800d0cee21cc071800315c62b9422a8cb3164e04cc40d880b029e14c46708cdf0df200fc27685b909a21ecc0b182670a1613ea00cc2f91631005e000805b1b12004c665861b021611340088e511b920f6c39281c514e61c645908b1b1dc200ac2198b231d42006c016811f03360612009cea10032005c0088e51003a1c640098f34803b004472883d6803315b4591401780b6362400b8dc914e61b1408582c3049a353c10c8d3c802f2ca402d8d89164237245398017003a005200bcd3d049a042c0e28609000e2c8a00ac00100b62c8444e8d8904322c8c6a782c3038a005465a80170c1626dc0b88b2715c62b9413e81110d3a043c42b82e880272ca4009801f1e46008c00c40139966051c00c8f23002634f430b85830546353c17a82148027372402d8b21196600746c4801502ee0a5c5938ad30e4e017c58c801704322ca4187843f0a8a0034242813515ae24fc13e8b23002604da011c00d09362c9a00fcb2916421d1c21f8023004e2ca400f8b21087e0092013cb231a7a09345938dc916422ca4006805b1b12001c304809102ed008e1878b28803f2ca402d8b210e8e01ac591830f1a7a09346e48b21165210fc006805b1b12001c5938609012205da00ec6831641006e732801c803300440008ee11cca007408f88690caa006200bc6d7002d00660008ee1015615544ca88a31d6e1bfa00ac5390432185a008c0111641004e1ec888d0e4e2b4c42b805b1082191c049883904da2972008cb2300220004006804f139e24a45938ae50f3a1e8c3d0879f073a0d442618ab905aa23a41d288f903fa05f43664011802a0004594830f139e24a400680070e8e2c9c009800d164e0a145728747002a013c594830f139e24a421189f10036000c58c83110cee2b8c30e84a50bae21cc0de85b30e1611fc20b86a907da07ac2e48053052e004423a83d10682246c50781e10912)) (q (ReplayFast.packedGroup 4 0x2c82000c00300023a82001c00500b63624664861b02161c940e28dc914e5000602d8d89000a332430d810b089a00447288725038a18b4591856d1636000c38c819900023c8c0058019001100060018b230ada0044728800100b636240028cc90c36042c2268725038a18b438c81991dc2045c0cd88a30e7e3adc0078003164615b40088e510002016c6c480051992186c085844d0e4a0714316871903323b8408b819b11460c24006849b08e202ac2aa846d01be15c4526400f9e6e15c40c1400b80023b8459180030022394408b819b114615b475b8f370ae2060a002cb29000a2c840038b22800b004472880050ae2000402d8d891a9e002c1618cb30a7207143168dc9055229cc79a814700063b845918ea10ada06647328012800b2c845918011002e2c9c2b88e5100063724000805b1b12353c16180151a7a093430481c514e6093c1eb871911261d1c2238f35125227c4594800d1dc20a5c00285e90d76399439f818d032e006c037842f0336264c1ce88a306121c24007808c800b000414b8b290022005c593830f0ae239440018dc900b636246a782c3002a34f41268609038a29cc12783d70e321d1c006849b1e6a15b44498ee106c21e940388e650e7e0634002850107e23c8c75b813c800b2c9c5728ae311261d1c1b0879f0812) (ReplayFast.packedGroup 0 0xb21086e2c8c5908001163a001c59440019cca00045918b29000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000400088040000000200000000000000000400050a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000400088040000000200000000000000000400050a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000400088040000000200000000000000000400050a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 84, 86, 102, 173, 206, 215, 219, 234, 251] 0x8000400088040000000200000000000000000400050a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
