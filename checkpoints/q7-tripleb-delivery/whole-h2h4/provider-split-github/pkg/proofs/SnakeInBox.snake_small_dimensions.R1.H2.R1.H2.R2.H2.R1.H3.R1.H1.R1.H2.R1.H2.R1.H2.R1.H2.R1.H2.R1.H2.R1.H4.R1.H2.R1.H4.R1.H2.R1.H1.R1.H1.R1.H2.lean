import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b859) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10613d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2c45682d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d4598a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x122814)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x14624c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e26c4b81f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc0d7a2f2)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee35c5b897)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xdd5b324a)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x20238440861)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x124818)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15626c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x112a23)) (.fork (leaf 0x1762b45588b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xe2dbe37a)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec3585b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11a804)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x123816)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1922a444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1341680d)) (.fork (leaf 0x1822c456891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc4581300)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xe05b924c)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422843) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12589a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744680d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xda19416825)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e891) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xcbd9031e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1288a0)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23a473869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c244)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x15224444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc2d7e23c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2d4568a5)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xdf5b724c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2e45b837) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa248)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1be36c678cb)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xe3dc037e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61cc3585b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb5d64234)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xd55a3246)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19623445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c456831) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1161ed)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc658523e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12781e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043c861) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17e2844f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0x10415f) (leaf 0x11d88a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba3544e895)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10d1a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdc5b124a)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62dc59893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e821) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xcdd94242)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1f63cc6d8d3)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x14785e))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xe6dc6250)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 15 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43a869) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63dc798b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xd0d9a244)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235464859)) (.fork (leaf 0x18628c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1322240c809)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11e80c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e2644b893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2ec4e89b)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x12681c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5b036)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb8d6a236)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1d239434865)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xd7da8248)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120810)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de39c678c7)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xe35bf37c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x5)) (.fork (leaf 0x1de2c45788f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1422744d895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb4d62234)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd45a1246)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c456891) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11f80e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622bc568ab)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc568ab) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xe0dba24c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3783f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e2844f897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbdd742e6)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb024a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x130830))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227448821) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x121892)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1be36c6b8d3)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xe65c5250)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d81b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb2d5e2ba)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd259d338)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15226444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc357f2fc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xdfdb824c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x73066)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d638c5586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2dc59897) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xd9dac248)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2344580d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1422741081d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844e899) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xcad8e240)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xe45c1380)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 14 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61cc2d83b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x4f01e)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb6d66234)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c728e3)) (.fork (leaf 0x16228448889) (leaf 0x132834))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2e45b837) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x10e1a5) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xd5da4346)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f636c6585b)) (.fork (leaf 0x15623c45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e1b1) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758723e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xe25bd24e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646b899)) (.fork (leaf 0x14622c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846))) (.fork (.fork (leaf 0x10915f) (leaf 0xbfd782ee)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc4f897)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xdcdb224a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15629c51883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c72869)) (.fork (leaf 0x1762744d88b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da3ac728e3)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622b45282d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x106a0b) (leaf 0xe75c7250)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 15 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b839) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1da2b45288d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1f63cc758e3)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1662ac51883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x122894)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0x18624c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1be27c4d88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc157b2f4)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22a453889) (leaf 0x143856))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xdd5b3364)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5a034)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb8569236)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc53837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141852))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x124898)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19626c45883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2d459893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc8589310)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1be35c678c7)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe35bf24e)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb4561234)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xa213c2684b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x123896)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6585b)) (.fork (leaf 0x11e23445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc4d82302)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144858))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xe05b9370)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3785f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbd5732e4)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdb5af24a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e891) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x121812)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c69897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1ea2d452895) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd1d9c336)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3746d85b)) (.fork (leaf 0x19224444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc357f23c)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722c454889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdf5b736c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43d875) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15a2744688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762d459893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844e899) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xca58d240)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x102159) (leaf 0x1de3ac678cb)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xe45c124e)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c63897)) (.fork (leaf 0xf61cc3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x87)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ba2844e895) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb6565234)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x13623c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x13a2540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc6d8623e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc5a8b3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12789e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x12622c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10615f) (leaf 0xbf57723a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3545a895)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1111a7) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10a16f) (leaf 0xdc5b1360)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c237c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x14e29451883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xce595242)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1478de))) (.fork (.fork (leaf 0x101177) (leaf 0xe6dc638a)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 0 (by decide)),(prev h 15 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d452895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xd159b244)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x13224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x105147) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10218428821) (leaf 0x11e88c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3a472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x17e2ec4f89b)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xdedb624c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x102a03) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x6604c)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d6394718c3)) (.fork (leaf 0x13625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4b837) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xd85a9248)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13a2444688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16e2d459833) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1822844f891) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120890)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xe3dc024e)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x85)) (.fork (leaf 0x1622bc4782f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb5563234)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846e8d9)) (.fork (leaf 0x14224446889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b452825) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xd4da2246)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15623445883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd219431845) (leaf 0x11f88e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac568ab)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xe0dba372)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c4578ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11d80a)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2d44e895)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdbdb035e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e821) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xcd593242)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1121ab) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xe65c5388)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 15 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb355f2bc)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12223c46889) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xda19426845)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xd2d9e33a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19226444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc3d802fe)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xdfdb836e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a83d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12581a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xcb58f240)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x128820)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61ac2d83b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5602c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a2544681d) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11b806)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc53897) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xd65a5348)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758730c)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc5d8b3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe24e)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f23646b859)) (.fork (leaf 0x18622c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4d897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc05792f0)) (leaf 0x37c3f8600bf1742d85703e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da39471865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be35c4f897)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xdcdb2362)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16629c51883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1de3ac738e3)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1622b44682d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xe75c738c)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 4 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 15 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcfe3f4867909f612ba19ec1cf0815022e04584d71449094e12c825303050cee0de866f0b16161219cc66f066f26c44cb43338c9619441774331944216ac313432d837a162c2ef8584864b1dec40e432183da2a140f34315904a2b9c411430f939e1f2440e430b916a22dc0c442ff883606b40a881e285fb1e844b187aa85f721d443f8a3885f30fdc4ef8a2485df20b417742f786360c0c17ac2c10586060a179ca2d13921dd448288e885e30b9c3ff82ef90620642176ca210c622b4431542eb8f8e1f2c0c442e9866a20b441342e78ff605743ff42e585720ad40c142bf84be091a15ec2bf057a060a171c2a7055a0632170cea51d6908f611e8d2a85bf08f469442dd847a349a16dc23d1a490b6611e8d2283ab075461e42d783aa30ea16ac1d518710b4e0ea8c3685a3075461a4205840a30ba163c20518590a961028c2a853f0814614429d840a309a104c20918210a6e1048c0e8533082460642978412302a145c20918110a260058c00843f087c5d54287843e2ea2142c21f174d09ce10f8ba483c307845c44217842e2de2138c21716ed086610c8b6a83bb08645b441d996b607640ee8b4c84bb07645a44251943616d2127ca170b3508fe11f8763145509364d884bf0d31092e51689cf04931df4473424786260c0a122c5a50c5d090e31a858f0c1d016602c81828483038c50e423d9a3e000469042399826165c60a417d82fa2882119ca250426085451085af0d7908b6039806c844f22e445d8188844b27ec49b4035944e09e401a82808447287c3078aaf0c1908865c08b83043713045114209980a06f460342059846309408cc1190b6228b208cca21023228942d98a2c83bf304c5398c1483b730fc620813f827e052c50f85db1441075661881c11865074e5f88bef14da2f12005cbaf0016087410f8beb03a62e6c5d58bbd0016087c0f08beb03a62fb45e88bd3178a2ee45d482211731074e5ed8bd91722297c5c9400b8446089410f8bad043a2e7c10d8b8f042e2dfc10481d503b6077c10281d300163acc7588b0e8017002c58e41d383a62caa102c2051669077e0ef8b4283b7076c5a941d583aa2d8a104c20916e108965e08bae8447087c10e81e117aa2f5c5e28baf177a2eac5ce822197122e0452d8b8283b3076459b8197167107660ec8b3a843f2e840df8ba2843b078410d8b8c83c3087410f81e103ba07645ae8b5f16ae2d2c5a68b471676029459c421f84322db210ec21716f5086e10d821904122dba10dc21716f908665b2800316cd085e5b9819b16e908260ea81e116c107560ed81d516a1076e0ef81db1681077e10281df1665081610282091d623abc586420980162c6a102c1d3165107860ea81dd169d07560ed81d5167d076e0ef81db1661077e0ef81e11d5e3ab458541e180162c620efc1d3164d07760ea81d9167907560ed81d5165d076e0ed81dd1d5a3aac58441dd80162c5a0edc1d3164907660ea8b2d03b2076c7548ea71609076e0058b1283b3074c59041d583aa07647558ea9160d07660058b1483ab2c8c0e9ca19163d002e50a8b1080130024556800a83a30024555800a839f0024554800a839b0024553800a83970024550800a800f0024545800a800b00145248006838300145238006837f00145228006800700145218006800300045208002837b000451f80028337000451e8002832f000451d80028323286c50b8a34831b286450a8a328313285c50d8a308307285450c8a2e8303278c005417f92f6002a0bdc899001505e63c9800682cb1e4400341618f1e001a0afc78d000d05763c5800682b71e2400341598f0e001a0abc785000d05563c18006829f1e04003412b8eaa000a094c7530005049e3a88002824b1d3c00141238e96002a090c7490015047e2e78006823b1734003411b8b96001a084c5c9000d04162e380068207171400341018b86001a07fc5c1000d03f62df800681f716f400340f98afe000a07bc57d000503d62bd800281d713ac00340df89d2001a06ec4e7000d036e271800681b3138400340d789be001a069c4dd000d034626d8006819f136400340cb895a000a064c4ab0005031625480028187129c00140c18942001a05fc49f000d02f624e80068177126c00340b98932001a05bc497000d02d624a80068167124c00340b18922001a057c48f000d02b623180028157117400140a988b6000a053c4550005029622980028147001c22880048143001c2278004813f001c2268004813b001c22580048137001c22480048133001c2238004812f000c2228000812b000c22180008127000c22080008123000c21f8000811f000c21e8000811b000c21d8000810710d4004407f8866002203ec42d001101e6202800880ef0f040044075877e0022038c3bd001101ae1a2800880d30d0c0044067849e0012032c2250001018e110800080c30874004405f8432002202ec1270009016e08f800480b3040c000405781fa000202ac0f70001014e049800480a301a4000404580b6001201ac059000900ae02a80048053014c002402780a20012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12be0cd84ae8aa7156450e454f8a9e28722a8c55714390a662a88a1c850b154c50e424f943e28ac08880fb01ea093a01ec03d144d086614c828517f2074c5f78bf117f615945ed8bdf179208645d74285850a17741428baf04322f2c5d982730a2a088413881dd0ab609745a28a4f168d17765e28bc9175e08622edc20d03dd174e51184bf1362165c347416d82da287a2e8c707097e14a22e7c65705dd0c3e3be830e8b9b31d431e8c76869b0d340c140e581ca2872122ca210c6a09122e5ca2105da03f431c81908b93210c4238a388ab7156c5ac4445888a39ea2e3c4451cf10a161428be4844308845c245158a2a2e522e2c25f04c625b449b45c3944612f42df45c18c5228822dfca230d9a1a4a2dece5712ce39622ddcd8f055e36422dbccc90da2332a2daca230d96163c34b45b39ba620cc6ea45b1824e1fea2d0c649033e06442cdc0050319161e68282111a05160e66b8cd91992332c65e8a871969160635d8a2484fb09f45134487944e0a04526827c809f013c2438a1c8aff10740f74185830a28822bec9ab134a28e22bdc307152a0c022bcc96d08c624da2b6c82f105628e2099c3b302660e2210ac5df0bca0622108c211042a289439c8a1c8ad707d40f24569835e06b40c14465944216bc22642898be217cc0c4421d94560d241c7835e8413065c23242058bda17a40c441e194461a5c566869283bf288c4d781d58b1a1a3a005c1df0ad207541028217184208240058baf03c22ee414481d31799002e14481d3043a2f445f4800b180515a60ed8c4a83bf317c62e8569189a077c6274569842e307416382d70537076c6244217853615a41428be9042e08745e9456997fe0a145f18bd917b62ff45f88a6f17dd0a1610b8bcf175e08660ec8bb4842f07640f08bba83b30a142b4856b042e08642ad81d88ad708845c345698a2a2e5a2adc55b143a2d542438b568ab72d540278b568a9b34440038d128a97352c0028d4c8a8f289c6ac82631ab514ee29d8a1d1bf20cd46fd453b9bf2223c6fd4539944e14ec29c8a2b1c9a2554727453b943e39341d38e4e8a7339341d18e4e850f3a540e88e96843f3a740048e9e843b07845df821f0a2a08745cd41e1850e14e411081e08a7314545cc45359a7a1dfc69f41b38366289228fca23135e146e2ca868e8a2b2e440458b928a1f06440df818c8a1b11bc30844f78b4a18b2275c7c1147113a63d587b508f6139c0c887bb1471139e3dc84dc89cb27b44a6893889c725744a3893c89c324fc575893889bf1a54511436b9c660dac71a44dd8f7e064226dc8a509b3252c49e44d7892212b226ac4f108d61192263c11901161ae40d944c5943a1234260c4ef09e20622198ca2112da0cc426087790961130623187aa89630cc40c444ad8f361e8418144ab944626c434844a582ae053c25244a9944603fc07d86908183288c06081910206046c34844a7944218ac07e80c1032112963fc8af31001128651588d515c2235a24fca1d01ae037c2a8449d8d1a288a07eca21089a03f4315449b85660ac40c644999992332c3708a2284a32884226862b023203f41284497932a2bcc4ce41bb8376289224ac8a711520622249c60b143d124618d8a26891f288407d81030c51123650e855308ba019e2af819080bb0cbc1824035944e0a0401a8a2b06ce0d7c033805c891726b444f899e80bb01740c64489883e0c1223bc77d104d11b60d08151083e08340f144638f321e7c0c4404f8912013c5104461911e287222fc7ff15c2200222eca1d0aa603442a7445b85c609ea22cc1e503de2a24380445791a228aa1a0c8270682207222ac5710ae628e2229c8fb11ee23d447c81910ad615b451c44519c6623f471a444f8c8a28e21d1c3a3144d11363138a2082e3084c097832082d718040b88a7902d5112e51283dd07a606ca224c5770af228e2223c9cf1459111673a8e771365110e3178ab10c59110647f8905147110fe45988b1031110f663d8c9087db15842b183ec8877273c3f084398ef610de4138abf1041039e0738a1c886b209c56088248867289439984cd0cf20e6a217c36d146d10b64758ae511dd03a650e821301d110ae2d588e6885339840e68e62884f2a0c0f24417943a0834074434181ae0d0220ac20b07050f0e3be89cf0785104e0748a1c8817220418a40e3943a2974071440993322b7c4cf4407860a2a7418044058bb224f2045c08b09aa2872201cdad1b7d100670181cb1c090fe674083f887ff287410980e287f71b1451243b5876a3a2a1fcc3b51d110fc647b88f514710fbe2e985ab06750fb64e589c514710fae399872d0e7a0e0c51243e791da28b21f1c5551562155a0d8ca250362288c36586c487ab287c30581030c110ee64e783b88797224c1e4c48507290e6e1cd8a24878f13bc25743c58b2206421e1c37510390f0631b862e877f24f4581893a877b18dc31d8a3887771ed455a87b287731df440e43b7907a28e21dace85039e3a1a1d6c5af11cd0e561ca8a1c874b19f433d8188873727442d786ba86eb1f8c1ba439993e6284a1cac54f158615421c5c6790cee0622064c0c903110e1e51688af04950e1643e8824870706940f143778bb2250a1bac7e10311061e0c38a2086b70374082819086b314945618522868f037c0c843458eee1eaa1a1c36315220d921a0c1790321)) (q (ReplayFast.packedGroup 6 0x29e40f4473f944a168c36586448e7b154c55f8284836306940d88a248e73133c25743a987520e2239bc55f06b51cae25f87130a491ca62ec85ef0ad6287a391c4790c5602f414241f383e6080c0f441b18b4606c238fca1d041a038206dc55701b6137a38ec55d097214a226ec4dd0db61b7c38e44dd8dae1b7c37086db09ba28e238ec7c103211c5e5138397007609e2386c5a70c8905be50f816f14e205d2385ca2112e2119209cc139030510b62168a2c8dfb1eac3d78155094d1bee06f80eb0c491bd613d8a8f04fd1bce25d855d0a511bbe2c981908ddb17dc0af84568dcf1c142f187008dcb23e447d8190869b0d2c1a646dd845e08a2362ca2700661b0a08bc117020d1b0e513823b074209e2360c9ad114a265a33cc031029a17ea33ac503095d196e136826f0305196645588ad031119563328a228ca722ac328c7770c3908fe11f8a268c9b0abc51346439b6a37222d0cd931b4d16766b58d7e8a9b35ac6c245478a9a151a2c3cccf19c5156e6518cb885670acc64841db83b631b22a5cc5318d914d60ed8c6685b3314c633429f84e2161c6ca427184e2152c6c042718a6a09c414f82d91a6914d629a8d6c84e3156c138865919f5156e287865519c9143e168865319a10b4615e865119750af615e864d19490af6159855b19250ace14e82d118f90a760ed829d18d108b60cd8013057a08b20edc28b03b63152016c00f001a065c0248253005901b60cd8073034601b2158c2b30f7a1f0c158850e8a73190c0ce85a0878f1f8c259819b0ce2133c1e343fd940e1b92170ca070b3902061fe808083b3076433c422183b22f7c110853917ed0a2e0ec828b05c22f82222c65b088910a621486748d7f196c33a46bd9c5e38fa35dce2f1c791ae670a8e228d67385471046b19bd60b72357cdcf1bc11aae6e88dde8d47373c6ef46979b5a370234acd8d1b3d1a4e6c68da0847b33bc11e469199e208f2346ccc719b51a2e6638cdc8d0b3264657400b8016322233fc00b190d19e65ef828a83b319e40ec8bb68cf32ecc5e5421f9d1e087a16bce8d043d0b1e7478e9285373a347494217842e31c212ec21718dd002e10b800b18e5086612e8c56842f19e414d82d7058e086410b8c1e8cf3097462d467784ba316210fce91043d0ed674183b4888b39cc22246759ce211122e3ce6f0b8d197673685c68853392c214465b9c9210a228ace470a2914ee722851485bf390c16f42dd9bee0b7216dcdf505b510066f984010a7637f2200c4011c0d161e6be854b8a6a35a216acd3b05a90b4e69c82d2854b34dc15245479a660a7a29ac2d90a8e152c69885351a81152e2a58d4e8a8f151c6ae423d9a0208f214bccff052d09ce67e82728a9b33e413842d98cb20b642a68cf70b0e341a2a6c54d1a2919666708655999a194e65b865199421936647855b98f20b46632829d83b63142145cbf50441076e29c81db05a20a7460b8bf30515076e0ed8c428a732f74170cbb3178d07765a381dc850f2d140ee421f85c2087c1438e9a843f087c75142e185c214e41438e988a73087c75044298852397c29c8e54885310a473445158a2a397429c8e528a2b10a473342df85be396c29c8e5085bf10a473242dd85ba14ec70042dd8802382a16dc2db0a7637fa16dc4011c110b5616a82db0a6a352216dc54b1aad0b562a38d6485a70b4c16a85351a8d0b562a58d5485a7151c6b142a5854a0b4c29a8d4485a7152c6a942a58a8e358214fc29f054a14d46a142a58a96354214fc5471abd08f611e829f0b0e343a14fc54d1a390a5e16f82970b0e343214bc54d1a3509ce16e82730b0e342a139c54d1a3109c616d82710b0e3422138c54d1a2d097612e82d50432306c152425d83b6311a110c22105a60a7c14b8c188443076c62241dd84e61454110827103ba09742ad45998b32288a275c8ad0b1a19bc2c244e98d921b3436786cb09d21dcc0c8847b0f5e139c275444f905e20ac22782ee87ef0fdc23b8a2c89ef04f42b54461944218d427b43358c9a0cd4230464d90960c1a286ca1f0c72143226ac19b011201b222ac19709a9114e47a88f708aa114a1ccc87d11160c22004c0090731149e0cd83c687970f2c50e433f83360cfa0d8c1a5036113b64a3895b1279090e1218a1e8467083411944318a4e2ae4296441183ca29ec0f4439394461a5c55d869483a30c640e88393082210c2073c4bd037e1b7442384ec81c7038c0734343868628aa1f7c8b707dd18ae3158a208c8b1b0c51246318d7e2892317c693144518b63488a228c531b0451246278d7a2892312c0070e99188e3168a208c3f18bc51046118c22287a30ec0010ead07360e6897c8c33234c515461791d228b230ac8f11459183e4758a2c839f073c4f5460d91ce28b2305c8ef145918260e884308c0f06fc2764229800208a2251c0030945072e0e5889a86bf0d7c5154107837a041a302c19b00d909e613c8a268bf7065c016427784ee289a1b3c36714550d761ae8a2a86c70d8c515436186c228aa1b2c365145505d60ba8a1e82df05bc50f417382e6287a2c2c1bd0b0906d60da8a24836f06dc51241b983722892140c281144d09fe13f8a2684f709ec51345f791ae28aa2fac60d143d179e3078a1e8bc3182450f45df91b228aa2eec1d1141d15660048a128aaf1a3c51140e181c228722aac5551439) (q (ReplayFast.packedGroup 6 0x326056812b019123b64e783751341199e6bd8d991ace1672282c5050e71069e33381a71449067e63a8c77033a067c0c640678aba019a142ca1d050a2af42a84235944e08d41404897890a0a122f0ca1f0b2a252c2f04555842208342aa46bf85ca1da2358c1c1032119de4d88864888b200c3fe4287850e11122a3c8970d610b7e14382de8803225c2004239847219da169c78d0a8d0a963c682a484bb1e341694219847209720eec2390431076e0ee823903b5085e11c821684e308e43c681dd04e10b4611c81dd05a10a7e0ee82390f1a0a7c6d3453583ba08e429a450f83ba08e42878ce2856708e40ee82b2853b08e40ee829c851708e40ee828a83a708e40ee81d2857b08e40ee82bd197d1a1600586848d730a1c35f4429850e10a228ac2870a2914ee143853a8b7b16f435c46b38b7a1aca16dc89705b50b7644b8ded05b923ae2de8e1091d316f470948e789f213f40c448e189f213f4113437986f20e8c1df48d38e0e234a46fc143028e060a46ec4f10bda082246dc15102a6060a46cc583193a329a46bc945129228e246aca1d013a11e424646db8dbe1b6c0c848d38e5a17ac38047d58faa1f5c0c444c3935a130a468cd8f0562364242ec86910b9233e24289710f55231e21289fd0821231612d82610305230e2658820918304dc2b548bf944a27442d78644915b2fc42b28bee9157107c15f48a9913e1b942fb46598cb206243ae88da9147082c0f5489b841a07a2155c1dd04720a7421e82b30b9a318a154c2a9055628da239c87d10c511a623984690411225601d83a102ed189e332866d144a069c10581ec8b03189c56d85808ccf199c511467f911621f4203400b847219fc44d8c6111322254005489b84ba002a44cc193189916f670688bd1c1d08e660985bd1826305444c8239144522660888a1e8b7b28ac2cc8c14850f16f451641dd9132077423882869133287c5138287007e077244bcdf110e637ba44ac219042d133628284cd095d1f9e10987e690f704ec43d48938b9a313a448c9d1115e2682447c189040a1426284847f041118b6316860a910f141428481888eb71d6c5104763944a28843af85af0ec608123aac9f70ea90cb60c4843f0b5a0cb23a2c745144921ee024802e90f327ec45289a0816725b43d5402f805e17ea053c0b3017a0a62052c0a7014a153a43ac5550162153a436c9d30f5121ae2b085631471219611f885d897e1fea401cab91005216e0b0815b0ff92166510896d090a081437e4527899a149a427c77d11e521362b0870f0a59167e4b684850f5516260c482050b3e1622422c71b0e26079c0978a1e820b155c082862e8fe300cc2fd47a7817e02ec291478981fe1702316c1590c190f7e1f083de8987227c4cc4085811201b2037c08500dd0366105878881af1e9c18383030e9e03643f8862d03ea287c445884501ae258c51640d7944626c410581e3144e096c012888b145a1d5c3be89cf05fa1ea43c2881d104e02d404580d709860642422ca210e5225b451682451089212e06980dd0531212631a8190908b1d5c3be89cf0f1e20fe40e8785104e035c0c847f393a61e4e269881c8c5b1e4c51189b08797098412d87e881d71d6430e40d98f4e1d3c18387f1082207a4510872901d608341e540cf81b2033c14c43cb944225b41e540eb944225b44458a2514421fcc4e980eb107d066663a819918ed08862e68c6305b10766511862d159218ba0e9c1d903a608821e5ca211116287424286fd09920f2a3f9ca2101fa121450e820d144a274c3f9479583ea1e5451148419ade360a327cc750c9e31da41ec58f049b1c4c1264839926624b44cb419398ea064c63b47938f4e1d3c18387f1144a274c3c9888b107228b43be8963107a1d5a41fc6fd0f0a11f40c8483d816a1eaa41dc765092520e651287828f2728943c9841114421ca44b687f281d703ac512483785de10dc18a87750992064240cc4cf031116261138588901b28842d2860b023a187a405c11b0bcd202641884c91045201e70d8e288f4f0c6c513475f8f4e28822fac75f0be91e8651084650b5e1e82402cc750c9231da3fbcc9f194d1fd64c48987126d1fce5108a250b46191408d861e8fe3289c18d87870606098412d87e9144628944e987a913611fa60d081a30305081e10381e68f5f1ebc57187b08fcf07d409781e68f27288c365879281d7132c41180eb0c511efe3be87b3904e035c40e47a993362c0c4cc47a78b5e259423287a18166187a367c6c90d9d1c3651286cb0e191e562ca8a1e8f27288c0fd81f509be163c50f40e181c228722c4c1890b121612070c21301c11b3e3678a388f23372c6ed406f80de18123c7c09d013202d4253478d9a5a08fc697478b84261e260a481e28f0f0c6c181826104b615a23c2c771104e05843da44c38ad210440fa8a1f144607ec2c784df0aae1b2c2618a250c0a10540a181828f071dac17788228f0308341c1476d80e228da3b5cac109961d0a3b4c31706051d9e2f080b90bcd1d964a3894d14711d8e26885808ebf2b24249475b92ca11923abc77d12c61ed23aac96b0ab11d4e0fa817083630694512873f158206c23a8c6cd03211d3e1838a9706051d366538cbc8e931d24571874b88fa25b43d8474988fa25b43d74747896e12ba3a2c6cd099618a23a1c2ef03221dc4413474183c6) (ReplayFast.packedGroup 6 0x16fe2d788f2875316fc1d44ab585ea0f34086835e8f1b12fc55642738f1a09ca169c78d05a50a5e3c682968d231e34348423d8f1a08f2138c78d04e10a7e3c6829e955f28b44e88a0e955b26c43fd4aab95ba267a554c2af05010e8e1d18a26954f18bc2ab852301620d6a514ca23097e28a2550ca27056e0c4c2564a9d8416078a54dc0470bf50be617c8248952f220c37e4a9588360362548c6ed023e0642546c1a70cda199406c8a249517134c444830e866f26c43e4899881c31f4419b404d943a01340704a898e0e1c02049c097012628842428a468fef335c2c185b70fed23de0f3842711ed27a6510847d13d12a1e36d8a22950b276c2688a588caf31d432b8c7695071dc4416843495032884242872d01f929f66c787c31b2129e666a8c9d0ab526ee3b389bb0bcd29de3ce8a7589061eaa539ca2d0c1a2bec30b48ef935a23ba538c35f022304445114a6f944612dc338855694db20243a14a6b88fa18e431542fb8c6e18ec17d4a69800a0642533c8490b2a088a02dca25041a06dc02d81b294cb0bbc4f084cb062924a649482f094c7194c2ab49f1905a27c2475c08711d529864d08a5f8cde19c40c4478f8f1e1d22379c66511210e9e3f2899487470e8c1d38a2b1296287a359c6b3155e1bca3c6ccf50ca633ca10bc78d042e29746354217842e320a52ecc7518ee318c5408c6094b7258c5164507944626bc2ab45038a06141c0c444af896a12ba52cc81d15de207a52ac88b0601294e4a08ad7126d28a651189b10e2619bc5144a4f989e152c50f8c7f1902064c63082d8949b07d4213c42703cd292e3ff831d863a289a524c9d10cca26bc43c43a9820a06421c6c38d07511c3651289d10cca1c343a88644948f2884102844c88cb28842428464942b1f841924835888a208c4458406876f20d41db4a0f945a16bc4b2860c93e31d8422249e185de06443ba882688ab024422a49b788c6175a06fc0df0a450c6618c8a3691d31f544a9446594421ccc23246b3897615742954455842a1152346c46b0a591a2e4db81ce8b7b1a343458cc91996330465a8a8719650b7616e85bc854b0b74359427384e60a9210cc21919051e3610b8c848b7b23a42de42d591d2387a12ec25d0f1a0b546bc49b384ba35d238dc25d1ae50b6e6f482da8ca71c6c5114125824a194a32cc9ad0cb1125624a8a0e92a702544d948d5812202343d2897c9173025c45c8463047e1872454c8a91455234e27988d2901b203451641b1834e06c2282c7c5096e141242dc09513e11e563e489e084930924516400992d600220fdc1f503f61e542f3484581362352401c70710891e1e54287868e5317ac39446758cd612dc33a467984ca19e2116c00d04590cb604b832c8def11fc4a946b18f7a126c3e186b082c3056c0b0880310b51bd637a8a268437069c09f86f703c501ee10d8a1500f5152e11c854a867f12d4268833e81cb287404380e4948b084410685818b022892521c20d144929063d287a3031128fe4e7899e947b222c43e8306947728245124a359362266a519c075146d28c63368996945f10ec0c44a298b16155a261c7c9139e130a50dc9cf1459147e51184bf0e26147a45dcde705b50ce645d8338943312142264a1793fa2442509c7cb099e0c52508c04b0bf5283e0c482050b5219842c24a0d914a26b44cf4a0b8422084c510896d040a120c37e4a098f9226c4332886c940f1f244e9882293c71f244f14a0188e209e24ffca1f08d617822c2c58d0b09237623f88dc93eb28b447c87750c1d27c604887c70ef626ca42cca2110b2167a4f5c8af12c6092a060c0c10c4521663bb885893d318e431145dd937a17724f3c7750ebe06424f2c2110e81278e11389e193622496332892493bf0cb40c4434f869e0d440c14979944625e42ab497b92f628aa4ebc32f0619271650e820d065e0392196c093011e198419645478a8e1aca4e1c29d056610f40c98c6091d728740728a55082510066eb88eb1bca10021ffca1d009a0ffa4e0c529155e14aa424c6391091173e63a8c770c9e173a4ddc11d032126d65f88bef01e222b450e49b3892a1d7430e49ab9b1e2a6c6c849a7809a28824a7ca210292253a4d2c5130a2210fa4c4c86910c518c63be82fc82eb287c0ba8a5102e518a63148acf0c61261e4e18a229307287410680e48493258c124496789f612cc331896692ff04dc09d818292fb2594102893692f716544a5845692f32b6c24e426384c6289a4bbccbd19a525d63188abd0c8925ce4d8885c92df089c3d1861c80131cec00445b594461c4c2da496992be25ac2b647dd8fb21f740c449678fba1344257495d945626bc454495582a60034132803112a9256e01882788b0733642c18cb31979256651189b1097a12721f1c3e31439255e4e7848a92ab060c2fd45d78906175c235820892a7175c22a442f9c6638d41b5842e8b2f332436d8cca822304442cb8a1e92a323a470e494f876605f2494c4bb0321249e045881c924b274c4d0490f921e28aa491ca2d0c2a2b44307491b8086038a488c66d13622682487c6191596177a482c66d1445116e513825708b523fe4d8855683731dec30e41b5944a06e452e81b491fb25c4125447790fa11da47bc2110c8916662cc8a2291e3273c51648ef913e273c4d045998cda147a088c1110b3228aa095c419057d)))) (q (q (ReplayFast.packedGroup 6 0x282c0c44107856209f203aca2d115e111c1bd837306fe0e041be8a5b00ea1f941e682b70e820794041805f144607dc0358a2d139e0f3455a810705e901d61be8447144612fc1c0837b06e60dfc03a87c906fa288c4d88741145a22bc1bf8a25125624943ca8a1d071a2172035ca2d139e289c019827900d61df443986150f1a0db44658366820f0434083836902322a94305438d93f62c5a03aca2703ca07dc329874100be020c2b5878107be2874034806b00ea00fc140887306b105ce513838d075e242c0b9492b951628921efc3f307bd24964958931124907ae0f8820303d5242605885229207240c4848a38946728b4590818894371ec455987b490bb28b41bf838106fa296c3be885d144a286c50e878b144228cc52ac87d14a9217620a820d14422bec50e45278cc6149a3dec75d10b90c363de819080d3289c18c8a37050201a418641d183ee0742103c1f1040d29d63be8a1a946728b454289db141e24ac53a843e8d4b1b3436586cf0f76064234fc6a50d3e183250dc889112b134c4ed8a5883a30f940e8465d8cba0fe20b9c319050101ae13c827d00d628ca03bc4bf144e01dc03a82810f3a21cc329889502e605dc238872a93870c6451b80690609242e1d782a891e30f841f28a3691db0dfc1b98707097e1e7433689b113fa0dec1be88ed10e607dc0f8830500fe01a43b688a511e22682476ca270e2e14941ad8923062609e2223c7c9144619b44d889fd15ea111c4d046d195ea1b422f8c9fd125a17cc2f888ed14591b4650d89a08c37186c5d789c28557186c5d782aa8b431b442d046978da21a5a201c6d10805076e5d781da85a32ebc30d82d08a6b2ebc29a450f975e186c28742b3975e186c159429d975e0a720e9cbaf03a510f630d843c857b186c5d782bc8d0b186c342400b8c36002c64c8cb0876b242c1da43f992160fe2593c6d11b512c9630d8c969647186c64a467d8da236aa245c8af139e267c245898706bd0a264fe867b0cfa118c14489428f3b0a044398a270e2e1e7413e44738f3611ca585c4bf0e0e2c2c05b85249617289c38385d1161610c2590c43f0b5a183258fc7a70f592c7644484810f5507860f08a7082b71e9c177819102b6200258dca2d13b6227458cc77d0c292c5e1978300962b0414178435b85ce0d6a589c32f06012c4651685a5023e2af2587ca2d0b4a23ec55e47518d961d42586c03300592c2e4918b0990e609e2583c10d020d2c164ed8a0e94e318bc1c9898714e12a9e31783a90d3e20843f687a70f6202bc55340ff80662a6a07dca2d01fe127408480fb15792c0e088855695f722242cf41138226041a3a5c2930f861d2a239c869140614042394af99406140438040ff81fe047c1f3476d86c61db403cc35f00f20d8a38bca2706361c5a14fc653084d09c630d86d1175e09c42d08993053d2bd64578a2c95e7121422e86fc95c32884242896d0c5505b650f803b02d90b8e54982768457289c0c682e3045609fa0b6ca1f021a0e840b64ad585c61bd2565c45d152d2b1e51383a104ed264e4d58d7a921728b473e89dd1cfd1b466d187cd1b49160e6618582838f1b440e38a2486b71a1c2e88525016e0d6a09ac5ef026a288246cc55706b618ba08bc10d022d1c7e3e288690ffd186e64581a7191910865128cb5198223620abc31b0605032e5168ad50842032c0ab861b031203e44b2862c8c371f1c22244f7883e13da22dc42102ae2b543e484448843289c51681551216032c3ba89650c5a03e40ab8ac7062610843f28ae9104e2084564888b01160c1438f825508b510864858313145a05543ba84210c3610941dd461b933e1f2222dc04f15c11086516842112ca18b407c87750196242c0aa8157144e263c15b89930626116c413825511160c221ddc57b06061d3c44582630775108656a81551216032c51687750c36055c56587e5056e209c4cf888b0842101a565c41f12160afc513461b945a098c5658971049603e40c483750c39116e2bc84630c361ec201cc03908b5032e0ab80cb14592b26212841d133d25ce4a88e2a92df248c13c495b8646256a485c90b144523e651588f90bbd0876515823b043904e60a0813881971dd406545878b0e0b4a485c7db15aa28b4338890b14be1dbc4b7492388e200fc50f490b93f628b404886710fb6055c56a80a1013a267c5798a270eea248c372890b14560d241c78ac912e60fa41b3479d807e14922ebc4ff0f3a175a579ca2d12fa259452080f90c59243e51588f9121d05560aa816512452b2625f8ac895e3107c06c41c5999207146654aed825e07d43134aeb838e32746658ca712ed05e6106874082af055c0bc8922920b04f410681a7083e24140f14ae9945a1dd44918179086d2b9e0a1814705e9221619783048eab22143aa481f90422bd440f4ae583121f7430e4ae188c61eba56dc2c506012b665d78a1d17b222b414e428b85162eba56bcca9197a29e256ac14f02be248a568c48511121eda566c71b1b0d2b2e134897104c6120c3d740cb81960314410466b8cd219ac0c44ac98ff22bc43fe428b8516074c4568bda958f28b451285af12ca18b243ac2ef101e205443a493f927e2bb449e4abd87ce2b9c3054973847e08ec4b9431986220c6224dcd8f0936364255dc27319a6339a55bcd8f0d623642555c3dd07ae0792479caab1329) (ReplayFast.packedGroup 6 0x13a403a897480ef0df41c0812506f60dcc1bf8a5b026601dc5108a2d07d616bc44889d1144618b449984bf0f421c3414f83a8825726b445289fd13a62682092c665144500fe02f8a25024a0df41c0803f025628743c08a2d098628aa095c12b024a0df41c08a25084e194c02f8a2b007e1a7c27784c109e2118c3bb88e882571f2402f8a25024a00fc1be838102b2017c5128125007e0df41c08427144612fc3298a2b0a0e0dcc1bd81e106fe2934142812b1459056650e8781145a130c515412b945626b445287370ec223e448e8949128a0fb44d0403f944a288c02f8a2b120a19bc3388a1d007e130427884630eee23a201fc12506fa069c3a08211070228942138a23151a28844828a1d0ce219bc25f8653149a017c51589ad114a0dcc1bf8a5b050a15742af812b024a28944828a1d06e60dfc1be8381149a109c3298a23097e0a142af8a8d1442017c51589ad114a296c3e48a270f3a0a342a78525007e09e418982e08257118c242824b03221d840ac86fd152e222c20383010a9e1f9417341258f9227f402f8a2b114a26b4092899f139e28b2092c05f14562294144812b09fa2b143e481250d3e17f2095c9fd00be28ac4d6837b06e60e041be86a102560b141ee85f1085a1162092c67b074a0494474412b86fa0dfc2ef86a100be28ac4d683730f9210b451387170256288c25f870716162c52350c66d1445116651184bf0e0e141c0f08459022223b2144ca5b0f92017c51589ad114a247c3cc828913fa1b4234fca23097e077a0eac4bf137e07522fec4fd0bfa239a328ca5b1456288c25f8651145a227452a89db0efa28b453a8a59143a1a7c0b8865303c11946516889d09fa13e44ed80830efa16b451984630bfb0bac2524083810628b22efc87310d20c0a2dcc77d1609167e26884ae88e714d4239455385de12ec22f454f90e621a418244a58eba1942247c0dd0321056649a89210bbe05940ac87b089171f244774473887a224c30d445d911a1562223c8f511f61df41f8856d10ee072c52c84cb09cd10b63e2847287fb027405081c8875f28ac04d809f0b2622a21c6ca2b0ec223e21b4c75d0ef21872170cb0f057f27c449440f98eba1fea062c1591435024e50e80c501f2024a142c369144d0946033884508f2093e55f855283a329044408862839328b43728615085a1dcc2d38190818b28744448a21090a153c06284630509058e6648cd2820f019c294408393b60922035c0b1017a18aa02fc05f00d6020c0d387c90f52273c51640c9837e0642041c9b1144501de3e481d11459017e035844706fa1d0451182bf0192111c1c0837d03ca07dc3a0805f01060844035807709de13d4278824f14b6111c1be874104220e040f28653144626c425f8a8d01922884242824b00ee13bc337846309e21f5452f84f500be020c1bd837306fe289c3bb8a1b0392043c0b18106849f289c1c0837d03ca194c51189b1097e155c088837b06e60dfc12787e50faa0c0c0ef8250849f044411389b106f60dcc1bf837d14b620e422e8997144224c4242844d01ea093c0c442bf943a08345048a2484a30c443b6424f8eee0722125c48f071a12720e4c59f12a6222c1b18079060a01c418c40778702111c1be81e50ca6288c4d884bf075e155c088810506e60dec0f080c903ee1d0402f80830ad601ac1bf8a5b144e01dc3ce83690ac2157c2ae88d9049607243f287d10fae01a418182bf00f221cc25281df0d6107261c0837d03ca288c4d881f70e82017c041821106fe296c41c87a9030211745108ae1090a17f422680f50d42289424582510b720ff417086e3049e072436089fb13851ac62318a1a891722bc3b989971262286a22ec37d01b228b41038a24875f0324223837d14461d04108866f151a19c43328463144a0834142438d82361e221b4c431124605ca142ca21090a222422e88588193111c1c0837d03ca288c25f89b10ca61d04108856b00d60dec1b9837f026628b43e48207144a083450e80c90222058c2ab849d0cde0a142608a2d115e28841b9837f14b610ec4e78b1105de267c13c8479126621cc17680b906b10a161c0844706fa07943298a23097e26c40648111093a155c0b1874100d60dec1bf8373145a1f241038a25041a28744578133144215ac52d8173145a273c588845b00cd05ce58485288193111c1be874100d60e040f28a23136228b43e48207144a083450e81f700be05cc1bd8373145a22bc511806b12620a1433783690192122a1b4c93107020df41bd837f06e628b422381e5144612fc329806b0cde19c4520879d051a0c043f2848a82e70da42788173139e1ea21b4c44706fa1d040358a23136228b43e48207144a083450e8369139e1ea20b9ca5f07020df41bd837f06e628b442d807902e50da61c0837d06f60dfc1b98a2d115e04cc510844703ca288c25f89b10ca61d04108856b00d6296c24589cf13f624cc406845b00ce14a43ce8873051a0c12142c9cf092d092e51381050f3a0ac400f86b0840f19940e8c9d10f5101d62d684a9098206240338481050901ae2238a2703a20dfc38b8a2d00ea069451289d1144612fc4d883cf07ba069c457837b06e60e041be8a5b12561f244928795143a27ec103830306020afc4398a4b111601fc197878d05ce20c4035856904961df400085af0b5a2a9c5428a211006)) (q (ReplayFast.packedGroup 6 0xe7c1f2831f03fa1822257c4af031112a651189b10952182c084811f0955198647b86530c5d1946108861e8ba716dc65a40c5945a1dcc062861489bb25fc0f2445999921374665412d88b2174c1984117825a045a31ac6ef0941172e65a8cd314f2172c2cb45f18f36067216ac2d51c550d8e27d84ff00ed0d761b18aa306b90c366c78d9114fa0c322e9c2050ef2233a2e5c8050879171e480886a8b870ea405bc0b70a49168659389ab0ccd03160b280c484d709ac43d459f99d60a5a2ccca27007601fa266cc7f1645067649d8afd126d05ae0ce816a846b0a9c11a44b7896e1332297cd97164d146e16c843c899b198c26644b1887a32a224ac72d14310fe621e855a85bf0b7c2e383f8891f11e4239ca21040a12c222cc7991442118c2d58a4688a7365c5938db688171b941f343ed935a2682139cce704e50e9621e8ca919790dc6513828114a209fa1b7c36f06e206321cdca6b14410e2e0238678822f06a408b43878b1e0e4a1c0c9b10de50dfe018802c86fb26f44dc8a3886f706241b9c4cf0ce90b3e45789fd139e2442146c59d0b41071e05786228303057c0a783e681c3198433181888153026417784c9081501fe513831b04f101f64fd80e080f326c45184071860a101c525406b88c62c72034ca23137e146a01fccc9038e332a003c06b007e287c1bd837306fe0df452d8a23145212fc38989b1015223844fe850109fa178c2cc84f90cda1f5414685d314e2114c18189110bbe0c0403c835f00e201f4167818100fe1ffc2318069105627344a180070ec9032e0d386651486078a054c37d144628b41c387c9115e26c401f8a1f0e260dec1b980a9139e2a34065878a815300fc50f8a210bb201ac1be83870f9228b44578a2313621c4c25f837b06e60e0452d89cf074a02a40f181a7019502f605e85228197147c2e980cb13310e1e51688af007e287c514806b06e60dfc52d8a1d09de13c426087d508c628b43bc861d144e288c4d88713097e10ec4e7888901f61fb4238846f08f60d643db87ab055e121a1a0ca21143a12145618889068213bc42c434189920a62054ca2d139e28844578211041a2894557875b0f4229943bd80a910360e2c1cd428d944626c438989fd0cda265c2e983cd06bd01ae51688af144626c401f8a1f0e2601ac434837306fe21cc1408ab906fa296c1a08a23007e287c389806b06fe0dcc1be8a2d115e21cc1408a5b0f920e1c146854e86832874244805d0f92222c4e7877d0c2a03ec1a083ed0f8628843ab8a8d12621b421c3ca2d139e0e1c3be8459020218521e7ca1f077a20ea164c20d03c50a1623780eb8abe10c206ec76f01d501ae01f8a1f00d61c4c511406b80d6069c3e4803f143e0dec1b98a230a3e174c4d8835f079e1ea44e78a2c81970f3c1af406b807e287c0358713144501ae06e87c9007e287c1bd837306fe0e041be8a5b144612fc4d8806b144626c425f87c9007e287c1b9837f06fa296c57a83b3145a273c3be80fb08e501ae51085d9145a0e9445789cf00d6032c16682c906be280408885d30a5e143424e845b091d03763e4803f143e0dcc1bf838106fa296c06e82851442125451184bf136228b41d288af139e01ac4cf89fb0ed2167c50085248b3f0c4c5134495807e287c1c0837d0ca61c240f24471911229b2142c7c9007e287c1b9837f07020df452d8af5076611c451689cf070e1df430a810108b228743c589fd1222288a06ec7c9007e287c1bd837306fe0e041be8a5b092a28842ec8a23097e1c4c4d88a2d074a22bc4e7806b019628ac1f4835f0222174c286849d08b6289c0c881bf01ba00d4191828489d3022c52c44c3848a28840c884790b9512563e4803f143e0dcc1bf838106fa296c57a83b3145a273c3be82490c2a04042388a2308e7116450e8a170f151166444880908b111c6329870903c911663be888913c211bc2af847b08621eb43e1848688a70d9c1b189871605111e445854e87fb02344db43ed943e1764092891f0e950f263ba843680d7287c2ec87ff05e220ac417846f024a14bc4a3894d0ae201ac51c82110e5e078a1d2ca1f0bb2288c121858f122e2c4424e40cb943e17645168a23097e252c2ca889d0bc227fc111849d0aae032c50084711092289c18d80dd02e50b8636b8a38853f287c31a858f0c210a2641888c2849719cc2cf41e1945a16944868abc8393280c393870082b31c8439a8764825716544bc4125943e18e4237849280ef288c24a8189144219842c68a6302e101d628084f50f02287202fcc6108e6288201fc7c9007e049402f8a2b135a21b402f8a2b007e01d40928077025628b4510837d07021e0451189ad114a0dec1b9837f14b622444e88a490b5e24c44f989ed109e114c0ac86530e1e2aac2ef844682b328842d7884f11ea288c25f85c312f207840ac88c90d921a6c2b6883482b328842d789db10b6213c3b186e48257288c25f805f145600fc03a837d024a01dc4d688a506f60dcc1bf8a5b0f16084c3f38a2d07ba200c4e885df0b86194429281c9016f02dc2944077935a22944fe89d3134101d61be8381007e049402f8a2b135a22941bd8373143a04ac03b8075144612fc50e84270ca6078434e86a90d4e266420a88890792288203aca1d1456296c4448a1d144612fc29389ad114a28b444889d1126227cc4f683fd06d2) (q (ReplayFast.packedGroup 6 0x1aa39ac95314551c0e4958a1e826b04f409a413384ae04ca17cc7cb05f11a4632f87348c8b028434842cf8f920b3a314c99d15ee265a305c62914490fee51283fb0c89092e3e5824a86e71f2c1b9433590e60cd2110c2210c151b1651383130d89007620c825f0ed1006600e80190329007e011801f032901962ec84d880b31584381402580ca009402c4793877a0732283ca230b2a297c38985068a37276c3c9405f80be146a1e2c94b0789209e4e7882681ef27f446940ab81ee02aa215c42b145924ee491827a8bc3287c38985e0926b107c1348b1280d7258c0354911915e24d2100c911127505f608c817c83ff252c50f803b144d02060ff8081040125562b4878a92a716544d785f6926b27ec4b1879b14a5146e6308a21143e31342e6851a885722cc4b2842a921f2274487492b8e260a7a493c97115a12496516897114e50af615e8272924321f421a491f94461c141a348ff924e104a1a3c8ff144500e605b83468037289c1cb8019003600e248dc04f0f55244657f8938826b04bc09a8a21121f259449f42538306094c486c8df14211fde653842119861fda341c1f50d05242e08c85af036504ae51187130255241625f88690a51196e43e879b0efa1eaa295c05106010af6145823918d6133465482bd0a56288a026ca1d065e01320dbccb5036d03ce0798e32833f222426488288333060c32d8a9a832b31d463b819f143e17345108199032919560d38a9d0caa2892481c7e9153923e63be88890f550e9e15b83a68afb08343f48740839f15f40e7413982720e5c1c448f790e60c0a447c2f5111d23be5158761121d1646515894b113a1642476c4030d4512d625a89c091430c6c17a89d68b2328ac2c888fb09410b5e45082d691d7276c14443c985de0f240c848e98eba25ea1c9ca230b1e179c08d83928f3b163c3ce43c594561b942fb838d078923664dd85f690ff26c443f4195832a0632465c94b08af229422b48c38cda28d21bdc7c912ad073e0e78a38829b0bac1bd4145829a051245cc899099922a626982ef0eea276c41448a788d610c2234c4690311228e4bb827282670e5c09942218a961334110875491270c2c0dc4891943a03b4475488f865e0c020a2c1450305220e0ea82ea90ff266c580899690f7287407680e490f3334c14b43e78c2a2b4c1f3426f9322263449b426d84de09b2436cd9b0cf921760fb860890b7161c2db8a228437084c10d45578ca612fc2ab483b835e1d02352c7b90d4920e618d8302845306bc0d68569118a08a2411c2110e81094612881908d2f0b9434b47358e4e17ac40d455990fe276439a8558858f199419b421f858e087a410c82315c6208240dc70715f109b6136881a8f631ec45114835944a1c9c32f864087170e2c17b481b8ad215aa3f3c77d1112233a3ebc09b04a10b6e6eb82da8e071c0c29447d394422874396888315951a2e4e4868a8f87000c17747b1897e1c1c0824641944a168c36586408c8f191c2e043fb95820fea360c4bb0d811e8651085af0f42187c31f81908f3b197c3a883928f1f03740c842d78eba06e214dca2d139e2c620b1c29b05ad001600281628c830fec560873e8c7f18fc3208a388c0f2b8c14444bd897a132c303478984aa275a0eaca230cd21c1c0ea44a5914e12923b9c78f14411dbe0e982d88edb366c3ad4769856e1a5e189830289bb0b0416184dc8b9726fc15f44e7825e228a0e5c4e7039515ce6e68dda86570cac51b41cb8ae6072a002ccb5144a172c0028a788d23027c04c8928849713e4125468392fe0c82227c9d310f10ed622784790c550d6e341835a801f0044007895484bb1a4412e423d847a0972163c3b5058d0a6e1da829a8cfb19f434b47638cfa36f23adc67d1b75086610c8b24842f085c592429799da0a5a3aacc81164517ce520888e8b13297c2c445d38be6174a065c66d01950da64508368894b1f1c25243fd811e0ff2397c95b144d115604684548a4f025445c41ff8ca607fa25bc7190e5d10363e984b6822f0d4408b41fd881a07f2259c4b30a4d1d2e39d87548e8f2af451646a782762c32169c6a705a5174e51084830e4e1d6a1aec35d145516b60d285d281df2874077891a8a1f0adc18b874e81e7240c71a4043808603cc12040ff84c203fa0d5ca2d0b5a020a0d4c1a90356231217cc4d10e8d06ee5168abd0c2a277426341b78a1e0b4a098c1b70376046417c40ff826203fa39bc56d06291cbe43885dc8b7316e4516452b8a562b5a128ca1d013a094238bc2b7048d15fe0d2820d0afd1c2643b84408e03222c18446f390fa1d5a035c77d00d51bbe27d84ff031102ae05581888dc70c5c172874e89d7132430344998c8e113a246c5ab09d5093e50e8067049e1232170ccc91996126417046d18e761172360c83110011ac612a805c8153027c05446a9841a06943a046a7993a143a350c9ed1352267a34eca5f066d19ee20e867a853311e414c467588c619d20e8c86909ea074234dc89d145519ee0d281788cf328b44ed877b1162283a267c4cf07c519d63be8afa8ce716ac2604667944a276c26987330b5e1602305ca4f1645176e6cc8b268ba725fc2ed416d943e07d409b816c839317ac0e4452b8ba6334a21eca2118c6064c138439f943e289c1d081f50b3205b4462431f80ce13042954005887a0014575819e83fb) (ReplayFast.packedGroup 6 0x1a4e4d986928e3726cc6c446878e361a4a14bccd5052d09ce66a8272843308646564217842e32aa2adc2171959002e10b800a85570aac2ad454b855632a2145c28b0a9508e6145823883a7074c2a54613813e184a0e4c65f03910d6e343835a8767095c1d9466984c2255a1fdc66907f509b654c826c916f22dc51848fd91622862406c7d1142d198e5088a208bb7176c516435184aa20321a2c41f068908d611a8a2683e30d440f8432b81460caa12cc8fd1459066612c8198880b0e3c20245a18122168222ec9f908b901ae047806a85af1f1c16b42f98cc60be2505c09b14151f4e3e98a1c8717097c20c838a8c2721242c78612935316f44d449b783ea26da11ec59f047926a64d4823c9497097c24444558f3e1152018c031028e098454d459783a608e222ac48108a9006601f80190cae165a524c6cd0975291e11b84868acb022c2b2892a9487197c4fe88d2946f1df441348d5915e23522abc55703c90b4651184bf068d06de16881b681a320c40688820946b222c4134a318b5623f250cc7990371275e3d68909815e24224cbc36f053524961678a2291ff265c177485b8636097c182483f816a20fa1cdca2112e20e6c12281908483090444588fe836f216c0db43d786120f5c18248e384be0bda2c6c09f013229922c2ca2b0b0a163447185f69127287410688908e231c44312446588ca2882110ca1d17b605e40e98c4d044110e63e384388b43025c1ba8892816b02d43d5452f844e01f2081c5a10a5d0116081811d094100a6014804501c51f7e3cd87df10d2218a123c013001a0b9412345db8b5e24922cec52f0bb6264c2ce480d8636275a391ca1d101a1c8c0c84253830600cc12944d9913a136250bc9fb0701133e2678a1c94230e6c56789e88847194c38281e8843f058c211821e941f2fc45f789b50ade2ada505c0a3150d281e3e488c293c3287c4a5822293bb13e42be49c3847e1fea442c31b04aa22124dbc13d084d26ae5108c610b9a1b624d4c7f70b3d269e54884a0822b28840978114934b04740808622833f20c40cf4495892a28824cec8730e9d0e16045838480bf017c2ad49958ef62b924c4c77d12e229da34accb519791a4e34986951326361a44bc8971439249e3be892688cb25c423242d985160b620a6c37308c60532002c00504e5223e3e289888db331ac26644b590d213ec25a46178836223a307c9cf0f9226821a2c13d0196288a0a6c889068a05322feca2d0c1e2bfc30b45f39456164c08f86d90da6235c2fb40a58122287439985f3110202922f8c96d0be116fe31c84a285c71c9439d8a388317195c2fe418592ca16fa08ac115031606120ffc1ff07460b8c513494f8b5e269c4a740b5816a1ed24a0c1910ea2132c363422b807608aa171c2e304f113ae4a08a2c897712ec2754279874607fc13c496192be251449f473d8b2a184a398c73d143911764ea873112c211724a0c965161d166e23189948b2f07142cd85968fa7288424287d29243289c191803b0d850ece1c783b3071105ce491817291b30e3c003838889d7157441884ea9107028404e80a313b60f22089c8af147d042e08581128dbf1e9410445398206046c34c426598ee31d46648ccb007e1b7c29c4003807e000a0a0c14104ca1fc2001c5b70b2e289400181c5031920a6515889d12f50bb651084790c720bb225ec75105de12f40c847958422084c3af462f899620c441441c98e0a26940e44199806206620c2ca21030a295c0c346298c5e085431487a5040118be45887a3128118a610a843f127d18261c78965080917f632780c90329178e2f185d9027e2a7451045f5860a222c44a43e787ce28b22d8c96308c624f227ec1f90c1110161d083a3080a287a1fdca250b521c9c3a883fa89f304ec52641d5914a075224bca1f0bb221242fa43b1944626c425f862e8757287c51585951296267410a88d883cf084439381e686570bbc3b887c5124107c60d68b0683ab26bc314407580ea28b208bc25f02ad01d603a825f144d01d624b879500ea06f408b88e71456129203ac49708361e5427e84f9087e13cc50e813d00ea07c4515832b060621cc0ea81f1145613f444141d583aa007451341d5944612fc0ea89bf0bfa16c4473432b85ea011c3f88a2683e3125c20d8795034a13cc50e813d00ea082c0f781f103ee0e441a4838907560ec419582f5008e1fc4513432b86020f7c1954795944a1bfc27e84f9144610fc3ca435586aa0bd224bc8af0df21bfc4e78496933b28ac2ca894b0dd9266e4a581fa932f28844b282448ad725fc2b5494391be105234dc3a30402250c1c7869a853728b44b1829a932b22bc4c8c963126d261e12a86309277289c3d587b704120abc49d4977820206424bac9cf147e2b744ca470b8422084c385494f823216bc4a7496f834e078a052c4d30149181e265883113a61f243038a0692b7274c1f644a58f3212921f6c7c9114a0fb2487c5d9121d255e02787f0924714b430dc923144d017e145805e85570aac30d8a1e92a7292c11f82789257287427a888107c52436513825712dd2286329870703c9086610c8c75042e07746278c4d14fe31da1adc68906b50af612a88a083a31f140e84199802224320a2c14503310ace15982bc87270e4c50f4893812a224a26eca9f09b9113e3ed844e81ef19b407b406b811a))))) (q (q (q (ReplayFast.packedGroup 6 0xbde20e81e283f3082c20e8393082a07e40a382f68727107410581f903510e2e4438468864302ec24b41f9828606b40f1419990ce1c542ee4031944e107435580310332287410981f9143a00c40cc81ad057907e60f18143057900c620e803081d31df443e862e806328b43558a1d04261d4c50f803105fe05243c583210706069c3298a25070e289c4ed877d07161f144b1879b13d100c6516877d0d5628743a98213143e258c0188a2d0d56051c0a18a1d04261d4c50f8911139e0bd45138787107207a407488c480630c841c181e30ca628940d389db065a0e4c1c381f90062289a1c3c6cb070d00c60d6878700620bd20fcc7c513d103a63be857b00a6222c274822c80a707e43be857b1072222c31888c514b2013c045860500a603a2208c4110f761b6a35ac6b50d6e20721b4c77d06d1076e44c86d883a7074c44c81da8787222440c83c2839f15b40e7475b9c4a1af2357ce1b0d5d1ae66b386868d5f2544716465d9b961aba2decdcb1bb9002e00585bc8c2739ac35c44299cd610a2280ce6b0cb9021e4488086851b22f41464413932a0622071c50101c5004e00986be875b028c30940c78f2e1d6a052c6650825016e02d8a2480a7031c029408f875a28b2046c08d011e029224dc49b1445113e15a844e86c30d84515479d916e28b20f8c13703e10cae04e832a833300340cc454b8516152a043c87b010e222c48d408585720212062c0b5018a0642355c2cf1459133625f89c283b7076c2664403845e07fa1c9c2630efa1244231839315090e6620186aa85070e84141439390fa0e6206dc76701b60e4c0c8475b90fa0ede3bb87b6830f0edc18a40418082061a14eca0f05391c1650782aa8d2b26c43d841418ece2572023c047028114d63ad85868a4b08e463587f30a6a1a542924635945626fc1c686e50c69195e3b087f88c9f283c16941958c9e195c0ca425b8bd625b40ce407f84b601fa24dc7050136028c3ce407f80760e84118807e820735c46c181028047332c5058cc88043008c010849a861b0284051830c90f3359c07746158cda18523f9c8b90515065653481948fbf289c01d8323047624845498ac68f1328b44b18b1a8e23273c19b46dd8b3a36da30ac9fd03a902c665a80b0820328b43be89630c2a040412446958a96226425845978b1e0bba1b3c34911b10ab64e7883e806f289c12a82ad006d03b65ec81d3143a22b456c85970fa603b40c98a1f189a152c1b343c5945622741e2464b8c961584369871081db12c40764525997a006200bc017002a231434b444f84b61b7220bc8390a490a5e51682ce81db32d465e80ed052d104e4d7844e80332aec00c841681df35bc209401f996a28946b38acd003e03bc32784171add149647b85248b6f258c2db45db83520bda058c4b10bb502be05880ae88271c6c0774367996a32f45128879052e0064076cc9d07f102be057852c80b7069402d4087943a021c0768412869f28ac1a7836681c721f43ef402b8742289a013c0270056038a32dc7c91341102e5118c9d0cca329c34a428d8692102c51541c5856e0c4c3c4403f851a071401f849a870b0bbc1c245db997a105a141c23b050515363bc80b48a37258c32d43b386920eca20cc41d09a90f4644487f284b306bc46d409588321de404a825914560d24513825f0f92149c0a488d886d3222428d42598eba1e642d041299ae2153204ac091012e09645108095025109661ba8779116a1e6430e4129944e00043bc88b512e210641b48129024e08fc12c43698252049c515836884b3273c12c83d10b4a097c46d883f058629521e8c25f11b10eb64e883ac812b025451083d1143a025c33a43d194421de41a48a2b0bb628941e883db116a10640008259124a08343c0890b0112236a2edca2d13a2176a24dc49b144d255e14589ab189d00de18d80368e5f08ec130872e8f7331844ab475b83160fe2077c76d0eb6264c6c1407b943a0cbc0774061944e0a9c523405380a6018403d427d944e0a9c11b827c810311bc1ac407b810201ea2bac191109211bc3d3857509451d56510872d0baa130a370c2110e5a078a1c4c41b06920e2203ec1a7034a01f4511421d8222165451583e9043916de2318a5285170a2c266875514ba0b621ccc88b07322a7c18244d58426078a20bcc9d14462aec13985b7196a0fe20d4ca2d0351104636d86d70dc21ee451c41a984aa098417a88c503520c6c4fc8417083a1354208441793f21074462826105ea09540d4831b082e288226ac20b083a258c0cd82630efa28f44e780b50c62013c52c808b0c0a031c074806b099210fc0dd860d018a25da20bc263147a1f9c3188a1d009e226c26a8089018e105a014c02904ed27e61678a2293d321f441f43f59012130a1f9c3f307ea0aa201bc0370de926ce50e8bd9115a14d24d4c37512e923461fc88990555228e4df87fc8b931724424481f85de207a3e9c55b08411a964448a5886cb27a4177433d8d4a1d42095ca23097e26fc09541c383860cf21b0c365151e0d8200fcd67144e1db43ad88d11b06007c0e28d6f0962228a059c79b0165142e50e850b0fa5074e0e984cd0eaa29743b749578b2e31ac3aa89ab189e1dba342c685135108f6005855b0b7a108411e45578aae288a391c7231441076e2cb81da8eb736743ad47639b3a1d8a33ecd9d0cf9) (ReplayFast.packedGroup 6 0x16762ce87628db316746dc45f993d628b2232c5f908c90e4632f83908a5710fc29540438086287228ac53d0a2908c6393882280bf08c402f41c5883a07121c3c387144515664fb855883331b645134009911a002203fc94d0331005e03f8a268023004400b46df84ba1ae2364c59f0d0a1ae21d5ca1f0d661c4c1d546bf8f821b3a2acc96b0ab1038643e8785144a27a40c8877701c21812320c1ad035e2314270433f8f8a2b6a168c33f13f6278c27f85ed08e907363e484bf144e0954197854f136219ec33286a70ad2208c32082f10ffe20ac322878d014a256c18c89ed13e604dc45082d10762056c05c88cd11921b243678969039903e64df80f888eb119c23a86de81b71e6c35f80db0fb90f6e4df87cf0f79031e389850d08fa1e9c05b858b018e1bba18cc6a705ea2c4a114c8a10f4d072e415887710de072a05ec31910b902e605c80bc82e31f2451189b1097e0b9c33b83db07ba1994513817101fe194c114810507521dfc0ad847d0f5915c646285de894715c425146f785d612be47384ae8d8b287c4a589bf06511a7e4d189c7133d01060208a208cab203c40887aa853b1994365883c803f2f14626828b04721f4c2cf8d67159a287c513876d053a007a2f3c5e50bc7129434e42718d8a1a5a01fcd7b05a600fc138453b878e118c37b45398e261952194c4bf04860494178424d8da60932188c25506220ca20b4ca270416012c4018741034e05a43f44253943e252c3e489ad13e212fc389859500d2178c2f085e70ece145c3c689290eba297c29c41698d3e14ea029c97f00a6094a0b3c4e7093a059c0b489a710621b6a37bcafb0eee1802376c6ef0cb51b6e4a987fc8db3098436246bf90d221f43cd86ef10c5036e43e80da8bcb287c38985e48c030f1c30041439296050a2dfc4790b7d07b61058255062604bc02586c30fd2059c0f646b783aa28aa355c7e50fb622aa32dc46b0e55172631b863b0b91074e0e982088cab18e4237873c8bcb17944ff4069834e01a2328c5a713b6193647d8963113a213a318c9cf135e12341ba87a8836f287c510819318c628744568bd9189e337c5e28c9d036d18be4fd81d485572f1450e8bd9115a0aaa1f3ca2d12c60f9a0c5c021061a062a2dfc55f0c9a16fa002ccb5178a0a2c5ec8ad90a960012220ca250cca22fc0c286c9088105765168965139e16940ae860c876f25b42428889076d12362f4848c83bf077c0c44625880216ca2e3c56d0b8d05761e3877b0b11053e0ae814f086d09962c3826505a5182e10988df03c50cce04c80a10665181651284cb0d9a182a300c6f70311177651688af02010e464ed85af0e4e25021c4c13d0722001c1c445c786fa1ffa002ccbd000909a627980d881e309a4078455385820b0c46f841881c7280c071452b8312118c06e44e391160cbc41f434b80ce241c2954231978a2f6427188d0812f025c2db41ab84620d2c46c40c5820206ac23180c48a57171c033418f8e0a161a026ca1d009a0cbc2954041831e01022a2c269083e101a025c12f04aa012c3f8453b8002130229ac285032114c626a8ae7162503963e48a3e80870394021818c8a3f13241f145158a860c94260432986520c12078c15102a6185a072ca1d01e2039202fcbc500bd138e5e289b288cb180432887408867154c0c8405f943a2f64456805e8207040c6db4395944225b42ec8662866728740c884c913ca0e52048ca2d14422894219846501220cca232ca2108ca28920aaca1d145a22bc3ce89cf02020554277867488cb1194219820489c310743b440bf817e14b21bbc94b06ed09c66b38270884328845798a1c82ab28742428a2d115e25b43ce89cf0efa222433a87ad099e05540334333945a1de4516830b145a25c40474219880216ca104c23912ad011610c8420806300c451688af008a2bb4388416d82da23120fdc9b10cca274432d414b945625ec3ae83aa828f1cbc5134143842a138206dc4ff111d00264e68008819b000c29a4045808a22bc5164045806228b44e780cd006228b43558045084a195438840cd91e61f22029c1a11539014611f823b145616544d788ca808b01440228a1f00a228ac0d3851e808b29ec50f8a2b129605240a588a509c210944d885950dda17dc3e488c7084607ec06d8767137601144c282ef12b2034c41040518062014427e8a2c80a301444578a2c80a301445138255063600c43e489b114f6052c0a48a1f145a1c444e7897512c61df40d386710cde2b244f9888508460c1450e82910d4a10dc37a803d08c61f2450f84e509c60de4243856d0a4e0ccc34e86110902082434085310a7e1892028c051115e28b2028c143144e28b40188711034e1f244e786a113622b244ba89f3118e19bc338846314f628245128a1f084605240a584e3028e145402989630efa0c6c080883f1116222418288c500a203344c140538efa258c4e7831b0f92287c0298a3d086e23e435285450a6620fc2b686d30666189228ac31b05ca1afc51e88c5061e01b6045806c89fb1f6c4fd88af12e903a63e280e887cb0f9427e419993de0662274c8810f8a22a2074c9db01d111a64a5890e81b7194c0fa80da83b7076c14543939c8214ea17bc79b132107e671c85148063289c01886ab145a29d4512820b034a0bdc3558031145a29d40978a2503f2069454a8911143d)) (q (ReplayFast.packedGroup 6 0x53c0d3866f02f20c7c437815e817b1abc3ad861302c602f4280415f945a25943be8485111211c42318437049e1edc41787c105c5041e1738106825b24bc24c84a681f327b44a484b681e722bc4f989cb133d00d601a8667145902f61c98e25100d00d620e8a2d017a13bc278843f006a273c08040358f9200d405e80e7006a12fc389835908de26c417840e7945a273c238887110de12fc38980e709ea13bc2ec8a2d024a14344a3858b098219d40008439133a20bc16182e312860bb2073c4f509e213bc2ec81a5145a25943638741025a082c12282ed05de03cc2fa80e681e728b436385d90e82082c1768965048a0bbc25384730bfe10e41ac89d5139221bc43883bc81cf150c29e40bd806a1c4c2ec81a5097e039c01a85d9034a28b44b280bd023a082c3a040bd806a19ec1428a2d01e61f2c3e389cf017a1dd421583fd031103ce01a867b050a28b407980bc81cf039c43487c500fe241407c85630ac2090c0c089470e96171a073c7130bb228b44b28a2701ce057c121811d0aa6273c2bd832f0fce2454080415f850a17645168a2705de03e418e86b100d61f9c3be8485111212b450982c50aa60cc42a4882481cf1c4c2ec8a2d01ce0a7c235815f0f96273c21f810082bf28b438985d90486057c4378181115e04020afc7130bb2090c4a3894d145a259425f89c10ac615842e389d50da2244c08040e7850a1c4c51680f910de21c407389cf02be1dd421583fd05d5039e1428a2d01e6039a0c0c947129a28b44ea89c905c6192c3b2415f80ce064421884c908d60f8c17588170855039e14282ef0e2617645168965097e019c0c88431099212ec073846b07c61b544468765077a088c344858b0d02111439c843f0312049c49e4121937e27c409040f9850a12fc51689c10d66057c4e780f882bf019c2b0856305de1c4c5168965097e0f24178815b100227544e489bd02be21ac3b28792823b1184558824481f31f2c5168965097e270432d806705d610fc2d5862c81e702844e783c8817b019c0c884c911120f8a01ac1a5145a259450f803509de13c421f86c70e82082c05e85a50e8e047424285c0817b1f245138a1f006a13d451681a509de13c409683110e82080c1078cdf189e19ec5ec86c7041603cc05e82551b8603e42a7888b030213c427785e11459060670c81bb139e20da07ccdc309de28b4278843f09ea2f644b284bf030228b44b284bf137e27c407c848f0865060670c81bb05de078440081810eb219ca0f0c2ef145a06442648889062906ee6308a270b76378c5e282390516156c456854b0016167c12e85b31c4a28b44b28db1100a11e415984730d2619e44768cb5037502f61d08e331c6a0dac217836d017903ce27884ef145a17845154035936200d44408a1f01e60a1c51681a50cf607844e7874b097e21a43e287ff105e20ac51685a5014618fc184834b0efa17f2184ca2d116222044b28905099e194c21f820509ce11fc311428793de223c48a84b681e728b43e28869015225940f080a30b4a2c443a38901021226c407941e18f8a21a433d81a513620c7a0ddc2d30a8e359c09486bb01de114c3c8828681e719ec0d28a2d12ca12fc3ff882b093a194c38c870f09ce171c4e7888d0e761c8c2f781e4806b287c5168965115e00243e489cf15d207844378871006a05742d285ed08fe1d1c4838901023a28e43928632806b287c5138cdf1b6206942d98c4f0cf6378c6e18a2d115e273c3e48ae903c221bc4388d6703760e8418e815504aa26c401a8a2d115e273c3e48ae900ce0f1c24686c70fae1cc4177847f145d00d670c8035178a08e4145855b115a2f642a5800b0b3e097434388ed0a8e289c0aa85bb0012389451688050fae1ccc3928cb5000a03cc07786bb0f2222ec4b986a30b7e38dc40384011b8e114c09482d30bf21884630403585de064441b8445037e222c11f830907b20f3401a41bb945a22bc4b28a2b161e019c0dd41e193621f2451688af0cf606944b284bf144e19dc15f8a2b07420c7c0f0815d0b4a2c441ae85ed08fe1d1c08889a50e0a127218fc4bf05e21f5c36342bf936228b445783c712ca12fc587848d01f20afc0c48467063d06ee3be84851112225c2a882110e761c941f881ba8beb1f34175899d0b560d642ff861e8a7b14f418a45e192ca12142528472894f1b1c3a0820b0c550ede18e85f484531b1c51689cf12ca12fc3be8485111211c40cf8a3708e61e641db85a1094e1fb42f78228825b22240964535949214d22abc9b1145a22bc1e389fb0c1e19bc0e8412d890a25943638741041604b2090ca1f0bb2287438985950aae178436289e10992157425d887110de145c090863b01ce1a541f147158b0e327415547058ca6139a05ec8f101790a1e6f188bb1b860a1a363c2110e5a1d0234ac88d1471155e50f894b0bb2299a142c71305090b7e20e8a2b074225fc1af81110aad053e416814e811b27ec04689e2829f053c222428792e6371c3518401050e201c0b18e3705bd168e3a881910b461b1a29ac713053a14d22dfc28705be058a274c46f0b7d082604e80a309d1004e511866d0d290036006801283b708e40ed8208872738ec1c944299c7210a2351ce39072519f66b8871a85bf390416f46139c82184a143ce41050d197633e865c8b0721b4351454b8a96160a258c4b10b05) (q (ReplayFast.packedGroup 6 0x1a8c16a84010c8610f44b1877d1112007c231845909021eda06dc7c9136228b445789cf1592030450f80051442289c06d8a1d145a29d43e489b1145a22bc4e78ac9000a288450f812f144a082c1c140db84aa04bc20c81ad063103060028a21143e0304063ca09083a28b43be8963025e12fc51389b10f9219940638a2d0f921df41e840c7943a084c41d84190046200c47581ad07ba2c54082815b118a29544eb40c1800a288450f8089945a1df44b1812f115e26c43e489cf1592022438881a70cde19c426a8463143a23e450d819f08f605842ee819081131f244d88a2d115e273c5648a25041604bc1c1401f894a297c0ef4005945a007c27e841d0009016e516832d10d21bbc32d89de800b007c3e28869145a13f4060871312ca00140d381a5144a0e1c19689db12ce18140dd80c6800b007c43480c1145a00141968967037628b41968967148221a438985d912ca12fc49f8a5310c21cac30189b112f10016060801f0112001402d40c7945a0cb452088690e2612fc52988610cb602dc3c789de816728b419689670f8a21a438985d912ca12fc07485d7018e14ac0c8858f136225e202dca1d144a08343e28869145a13f438985d912ca12fc3be80c700b602cc0c788b31162036c48989b10651063e50e832f144e09543cd8a2d08d228ac43485d912ca12fc17b840510c2270439580430c3609f2059ca2d0efa21f43cd87c5143a083438985d912ca02cc45988b101b6244c12182ac81671e6c516807f10d2176425f82f709da27dc43089c1145a1df443e879b0f8a21a425f80b30de6013c0bd85c70aee273c120405b90fa28943e281c1070a0bbc1fb805a8113001450e8a2d0182007c3e284fd0bb225943548741144a084410987950b5e276c4b3824508ca299442a8628803f16cc06085d9000a2f6c50e8db1145a289c0448a09115e26c41f787c9139e289438880f30d422b2410681a70ce21d04110813110de0c7435885e708c6386427682e11af6337c5e28239047a359c3e9859f0d0e289410681a70e82313465a8de3144e32742058abb003e21041cc85471b861e4445d80bd0802371c0c781028337289c5e281030c9e114a0c7c18f08a504c63e489b10e26176425f87ff0c8a0b9c194882b105e17243b281cb0322037c369849c811328b44578088824f222c2718a8508c502262dc87c9000a2874512867b083a1e040608a25041a069420e8a270e2617645168965115e0fbc093831d10e205c43be81cd13e6263c0da819b058602242318a3d077604c405a8411076106d6516877d10e20c7443789cf115e289c0f0882d105e06d438985d907622a1c36b846f079d06d6098808b061e222c19a83d707a6231402b81b483c328b451388271042222c19a808b07ae112c02b88c4839b26c4457860f0ce2166a093c9b10e2617645168965097e1e343ff82e70c8a0ca4424894d128e049c4f9898f0ada072c25f89b105ce1ffc17880df0499049e4d88a2d115e183c49b812714be02b432d41cb88de24243d384a2837722c4376843e81bf1c4c2c7860301be064201cc86909f600e425a4181899615643e28965100220b441588130f4217b42f4843f14822b92081cd7b0205030650f80c1000a28744d88a2d115e042421280e4821326c445787c9040e28940bc81a70e21030650f8005143a03040b88a1f01821f240028a1d0cee04220b8ca2710d20c7420e86b0821326c45168a27083a19ec12a8a25101a199458983dd05860b041e683d9039a0b7a060ca2d115e001450e8965097e19ec51285af13a2199442780350d9604242554035945a19ec512877d0c0e22bc0fd89ed13e619944e885af12ca00d443780230422084c45f844103221b3c23e8646806b19ec5128a2d101a181c45781fb13da27cc33289d10b5e10743e489b112ca12fc178847d039600d42f7892f0cc21afc3a440358f920b9c5168a270efa19ec51286070b5e1074385874107ba15ec44587ad02e20302011c41d144e20ec3a083dd035a15c2002c7c9145a00142ec8023006a1c4c4d888af030203940968919075a11ac0ae4181806a00143898023145a17641e389b101e60fbc45784bf06b21e343ff846b0312049c27284ed105e20ac2b682e30c9504b651683ef0c0206e43f6843a80471f2401a8a2d136222bc011842501c9008e01a89b1000a17643898a2d07de008c1038a25115e259409684c10a2e10ec3f680e5139e1c4417781b90a2a069c31c8919094e124a096c713136228b44578285139e0bbc0a7843b00ce229c34e410791d228aa011ca2d07de1c4c2ec89b1115e12fc1ac846f08d61f5407982e70f1a1ffc08381910982210c423812709ca13b42e48a3905c61bea002c035141200d451684fd006a26c451688af000a109407240059bc6337c5e28c4f051608e43e9859f047a289450f8a2d006a22bc4568db1144e04b401185a51b8616cc1e389cf0e22069c33781790cea00140c08d670b761a4c33e81290dba03bc2c18dc70ae6100416d82dd017a193470c4181996a313c66f8714825b00245128a1f006a26c451688af12ca060427881bb10e203943e489cf0e221a740d3866f087214543f682ef025a06e20ddc18109e213bc5128a1f006a26c451688af097e1f2438882e7034e1d04105822883031f245128a1f006a26c451688af078e28fc4e7871113da) (ReplayFast.packedGroup 6 0x98420282c902c60ae4172802500aa0d7c1664167800228945168a2112ca289c18980c700fa04a44e7842502c22874358877d00ee046c457823b0bb20c0c18282bb02ce1e643cf869c82cf10142718a010e05058e5138263145a2874358877d139e0fbc4578965147a0bf42418375020220fa03bc425056e26345508a3d0bba20fa032ca2d115e259403285e50f322a8403b4161818e28b403e8a2107de22bc0008a27025208ec18983c70a7609545168965144e1df42318ad1080a2aa2094c001144228b44b28a2b113a01941318a2b1296176429c8595145a10945138313139e257418183050576222c3df41278e260f1c260868d0311031e51688af145a288403e8001144e17644b289370b8a0fbc270879f1351030e2218a2080fb28b45128a1f00fa13f4061867b1439030e516807d09fa287c512867b00fa288450f84f51102031c4fd87db145a23544e788af144a13f40d2841d02ba2ba4363825080fb287c5108a25024e01f451684ef09e210fc061841d084a25d43e440c38002289c03e80c304aa0c4c50f8303060a0aec44584f109de28b451089650efa0a4424283b90a7e11cc2938370824f2874516867b115e000408d842512ea1f843f182050f3a15e208dc67b145a289c00881790afa069c0d083cb032e18c41388a2a818728b42778a210f3a19d203eca2d144201f420e8425115e25d43f087e312fa1e74231407d944200045138313144a287c03e80c30d6228741e38a2d04aa08ec1b882af02131e7423189268187288451380c3143a05e40d083cb04e1030e5168a270fce02b41318199037a1a5a03ec001144e0c4c06186b1143a22245108a1f0002289c18980c30d622874515825500f9031e50e855d0a3d01f61e38a2d091a22744b28a270efa12142318ad1055e0dc411f85a100fa08142d883a31275030e5158a1f144228940008a2d144e030c516877d0002287c5158a270626288451282b70cf628f450e88cf00d61e6403e40c3891a02b450e801102f215f40d381970c6102b651683c70ce901f624683c280ef297c318407184c20c0a034c1290db900160458324800300045168911000901365168a2b0b22172a00fc7a314c1002e25f89bf07b601da002c0051442287c000800b145a107427e400b945a203451288af00fa04bc54e4001944e002c12a801f000a288451688af13621f244e78ac9000228241968163143a2c4c1ee853080031f244d88a2d115e273c5648a270016095400f8713000a288425f8a250002289451689cf0f9226c4457801f0e26001425f83c70186042438880f30d4219bc0a7804d0ef61a7410a84c108d6196c218884d10de0d2c033858f07aa18444a3811b039d01366d885b319be2f140028c6303b608e411e87d30b3e007c6b386871b8623b451688af02121c4433781a70016289451080690186313416c83c7115a32d43e489b1139e2b2451382550b761c4c6f184bf086e173c41880b1018e03bc70c87910a8e22ec05e84011b8e114c09482d317b2258c22a86a508c6135410d869d0a8214dc1bc852702e5000650e804d065e2c4c03883ff0a9e20bc093871101e61a840d3821b0c16000434e846b0cb6148c056816082c70a7451689cf0f921c4c25f8883149214d41e484c108de1dec1db835882c313b42244127834a154a084c005003e002c51688af14421f244d889cf1592289c12a80c0818f0f1c516894b0b2a17941298659050a1b92060ca25041628b44e787c90e2612fc3be819f0d4a022c2ee85f90792046423780c08187288410587c9136228b44e78ac901861c440d38740818704bc20a4069878e28943e489b1145a22bc4e78a2b020e252c10a8735018612fc3898a2b00d216543e489b1145a273c5648a2704aa059c0b48284818702242f28831031210dc472833a811328ac4df8a2d113a1c4c0a583c509de0a12005c01f0b66378c5e28239000a318c0ed855b001628846d88cdf145a22bc4d887c9139e2b2406180c70111030e62682d90186179c5048e19144a32d43e9859f0dbe036c5ed8dc311da359c2a381090a4a02c45f88bef136a15bc0ca41099af621e44208791117602f42008dc708a6062c0cd40db945a22bc388866f0ce2118c3e489cf0efa258c25f806b11f21a742d086a5086e145429987ed1381030e3e489b1145a22bc4e78ac90efa289c06d8a1d01860cb414e81050af60f742a940c3944e1f244d88a2d115e273c564877d12c61c4c25f8a25034a154c2bd888b0f660c3c2ee8a2909c61d0c231826308de030c20b410592c6049a06dca2d139e1f243be8963078e01ac444819f020a0cb414e89df08c614ac06d41058f9228b43be89cf033e22244d888af1592258c38984bf144a082c352808b0bba17e41e4883f023211bc13180c081b715340c840c18896177c1ac401f944e00145108a1f018216ec6318bc5189e0b640ed82390ab6064c258800b19be167c12e812f0b66378c6d88a2d115e26c43e489cf1592036c5048711021202c43138a1d17b206dc34986530cfa1db41cc8d670252114c2b988bb05ba370c6e38401017a386471285b31b62318c5e282d903b608e42ad8a21032612c4005859f04ba282405886930cfa1db41cc8c9d115a28b445787110ce219bc65a87c9139e1a844d880f3097e11444f88d670252114c2b988bb05ba1aec30981630a02)))) (q (q (ReplayFast.packedGroup 6 0x17c342859f04e61a4c6b380ef0732151c0508713023a04b404040a1943a28845168d67059e337c5048cb51bc631844568bd90b6636c45e28a1f189e099471280690ae622ec4b986bd0f9226c451689cf0f52000420f8a271c4a04f433382cf034e07ac6f185b306221d040f2820f03ee10bc214821f0a0207e471b88070802370c6e340958f9228b404a8a1f1442259450e85d9023a039c04e80a1139e0f22073ca23143a02545108a2d01b628ac000841b143e289c035825712ca176408e806713621c4c5138001071e28b433384bf010203ac27980e681d702ec49180ea810302041784095944e036c515806b0002095c1c4823f145a28844b28a230f9222bc33b887110de288450e8a23136228b44e787c9029e12fc1e3800101da24c44c781b909521e7404a40ed943a288c4d88a2d139e1f240a783c70c1e19bc444877d090a177435288fd098a14fc0af40db9446036c51087c90241036e000806b1442036c50e8a23126228b444e8a270002095c4b28397161e28b416b89bf097e0f1c3e4848d0312237430d846701d70bbc36d40598bbe016206dca23143a28b45108965115e2c3c4df87c913e2122c33783c7139e03e415f886f143a129404ac4c102bd01ae5168a1d144200043f38931143a288c51689cf13621f24457860f11e601ac04a40cd800206ac513407790d201da010c10308a6008418680cc818f28b43e488af1331030600080c1144d03166e38218818308ec1a688d8817f00041a9841b144e011c4aa40bb88de02ea04ac001145a025452f40bb8abe14b205cc4c9030d00065118001052d02c61258a2d087e276c124406588ce03aa02cc0af15de28ac4df8a2d113a117425f87070ba202dc38e805900ca019c2b186350dca17cc34588d6815f28b4515889d08ba12fc38385d1016e1c7402c845f0ac618d441788d68157242405c8622814b026c4848574812f242458f4083815e1eb405d80be80cb26fc32b405b945a0b3a029c6790311010644e89bf161e0bc201fc77d0856118a000ca2d12c601940298a2d09fa00fc4ed8001144e01043ec88b10f461dec30685a7038a28b44ed89e88083014c01f89670082287c02d407d835e078a020ca2d115e00045138097145608ec0298a2d09fa0fa41d0807d00ca00fc4b381c5144204bc515821313b6146c3cd887d0efa040404186f3016a28cc1f381190156065c0b28041126e064450281bf10760dbc1a7409780a6029401f407d807e014c51684fd12ce01940008a27012e10fc0e2807c812f16e401f407d90fa262203bc4ff0cb5019601f8a1d145a29d2029c03f1412014c01f8a2d0002289c1898641056e107427081c5060e098c445875712c61df44c380b500ca28b43be841d13b619ec3a08211042628842d78483148a134421f818502ca1c32032ca1f00ca1c4c516896311161df405a875713b619944f9898d13da2604271833d0b1e137a029c03f1412000450e803f144e0c4c15b8a2d0efa107451e805280e31df44b1806b13b610fc062405389a628b44ed8a58807f28b401f891100a501965168963115e294a029ca2d007e13f420e8a1f145a00fc27e8a2500ca04bc20a403f945a01dc457803f084a25d43e4403f80e20004513803f04aa014c11d8313144a019410586b1048e01f415d82b503da237c04b80c10609025e50e8713144e095451689cf115e0c4c1f7809715d2019c0588191097213240938a151116101a058c5d9016101f6000803f00f903062fc82a3054205f2058c4e9024a0e8c14040978bb20574235870280fb289c189874e80e328b403b88af00e210944ba87c880e3289c01f805304aa00041898a25143e019411d8371055e04bc1058a2d0d6228741e38293052a17e4084817c807f28b403b88af007e10944ba87c8807f28b403b88af0002289c032803f143a004403882b911be032c3884071944e0004516877d12c6273c4578313147a12b403e87c8807f01dc06d805300ee00045138de31ace289450f8199016200fc5128a1f144e000402981990162287403b8a2d00d6273c45785e2807f38646e181551af6337c5e28c4f051632d40328a1f193a1d341558273108203b456682390ab61f4c3648193007e06dc6e3859d0b7a189432e88bb054a02f2029ca2d139e22bc51589af00a601c42128ac90fc6025a038ca2d00ee28ac45789cf0bce01945128001144e01c40298a2b00ee28b445789b1020e1f244a58a2d078e115410a818914be16143d44071943a03fc058405380ee014c5158425145a0dea029ca27143e0194512807700e2000412a824701820ad402940c18002289c189874e80e3287c51589af145a273c4578a250002258c3be8071057626640d3866f0ce205e42318a1d111201f2038ca25143e28ac51689cf115e0004513831300e202c450e806b0bc502c6008857c80ef00040638077144e01940e2841d143a289c12a80c080ef02c40008a2d12c61df44e78a27062601da063c41d144a0694032820b143e1d0204bc89d012e050a058ca27000228b44b180b1115e294c13184e08163107451281a500ca082c50f8740807f35ec5e28c6303b6337c62782d90162210465a8a25143a2f640db88ad007e1b6203ec101107d0196516807d122200045138a2500fa031c094823b084a0c4c5108a2d12ca22bc0b08a1d023601940b382630796) (q (ReplayFast.packedGroup 6 0x6e5158a2d12c6001c43e8a2d0efa004c3e2879b085a02d43c08a2513b619445324013800e28742ab8a2280170004513823b06cd001e0028a230002289c12f8247000e007400d4007800a289c000825f048e0c4c51184bf145a28740038713139e1f241e38a2900160e3c11d8a0106b21fbc21d843703121dfc0cb834d00260302005ca1d1446001c514800a8037004446d80388027113c46d400b945a26c4515889f11de12fc2c8810700ce049a003ca1d000a289c189800104be288c5168a1f072e04f400389cf13621f2445780e50e220b1c0d38a25001600cc515802d0c4e082c1348653002624c4011838d075e0b5c11a801b022a1a740c68065019100b60028a1f001600cc50e8a2d000e22bc0168a208067000409e8a2704be091c189823b11b20d3401982830bf60a3c2a2402d944e00041cb8023945600145138a23145a26c407287c9139e0c4c000825f002624c41d782d70d3a2374233890d106e0b2c380400b945a001c4e78a23000222bc1638a250e22069c3e489b1081203645168a1d000e288c45787110cde02b451040078002289c002825f0e2d00165118a2d000a26c43e48007084a044a003c005144628b427e8a270002001c12b80050f92288c4d8804b00ba002c4398039143e052409f871314420ca4009c001145a247408940079446012c00289b10f9200b40118713145a1df44e784bf0002289c12f8039029228844b8803511862b7c48f80130dfe0764003835b05de28d42a740358096001401a8a22807328b445780cb0e2100d64d887c9005a002c513800104be008c3898a2d0efa273c50487a9022603cc4b18a25034e24cc48e893113da2bc451081310486138c2a7402d883e0002011ca1f1362002e51689cf00020d1406340058096288c25f8001145a289c20d80050292084c0058a2513b6008c1d98171129e28ac4df812b143e04cc44e80bf13ea1c1c03a865f0b85008e0058a2500960014000841b144612fc516877d00461c4c4b1802d10d21f1443e80e90f361ed40ad849b070e069c3c5402d94460a5c0058a25004628b45118005025628ac513832d0002052420d825f019a0d2446c804b0efa276c10984bf083201f417f81a70ad205142da819704ea0bac082848880470014000841b1446012c513825f143e011c5168149004603342b482cf0f15008e516800b144a012c5118005143e000420d8213100612fc51589bf0f1225e446487c9059e008c556400b9446000420d8005009605243c082cf1459001e516877d016e111c04140059442001c50f8a23009600d4516800b00ee00b45118035000e287c3898a210bb2012c0b880010836289c12b832f067e002c2ab8a2d12ca12fc4e789b10e3e0b9c3228329122e001417780df16221272016ca2512ce0cb40294005943e01dc38984bf145a026c28680b7014a00e42c58857138a00140c4400b8002287c3898a210bb205c420d8a2704ae0cbc19f86c514560d245168965097e03c402e80cd11b209d411f8865005a200436089b90c2e15a4415882d1092002c4168a2700020d2412b841b11b208dc1978a210bb205c45168965041a1e040858755008614a429186f108de23fa005ca250b5e02ac30f82ef02b2090a003c035144e000402586a7027a05c412b8a210836288c25f8a2d065e0cfc0038001083628b416786a8800f28944ed85af000e259c02686791446259c1028691097e26fc005804106c611d2026ca2b0712033411f88650ad226f44dc823103021602003c0010836289c12b832f067e1a9c0b8893505860b041aa8139000e26c44324041945a259425f8040806b1f245108035143e288c02c805b000228b44b2842d0096106c3c0846d02a60bd4026405b8166289202cca270002097c51180351442287c2ec8713009628b43be896508360164000804b0836288401a8a23145a259402682c30582236c167878080b328944ed85af065a0e54144828d00b2054c0a882f506022954174810514b20e6c356838680b3289c0008a1f025628ac511841b11b208fc4d88a230e2612fc4bc859708890136513800104be288c50f8713145a1df425f85df14aa26c404b807105e100d60268a25000204f40258a21083600d45108a2d0b5e174c0584035945a16bc4ed877d144612fc4d888af019600d40c2811f0cc1013602580010836288c51682cf0d51012e511805f009600043e489b1145a273c50487a9059e107c51281a701b1012e511805f00b628b450e804b009a1f2c3e687c7145a00040a48a2708360ecc515889d137e0694134806b0002106c0d282690292289c1d9825f00b101ae50f83ab0fd620a2026ca751449012e511805f00b628b450e806b145a00040a48a2708360ecc515889d097e0694134804b143e1c4c4a580bb011201342ca84a11062132425d86d510e221bc1f8888d062901ae1b48a248097000420d81a504d2052451383b304be04cc025835306aa240c2ef80ae80b71f2450e805f144601ac51280010292106c02d841480e3288c50f858f0e26000407d849d125a245c405406b911228b452484b300e10166099804b06a6240c02c405f944628b404a84fd0002378c04a87c9144626c450e8a2d139e036c5158e1900d631845108bc50472327410b88ad17b2074c3fb85b3097e36c44b28a09059e22bc3d48113196a337c20589331262) (ReplayFast.packedGroup 6 0xc51281f5000a287444d82cf145900165138031144203dc0038a25000626dc27c81790062000c510872912da121436380fd000a0e8401d831b15c2222400d88c1144225b424287290d8e03f4006401b93621f2425f87a900321b6c2228263047e1ebc13b82b1077e043c0b5401985de20540534007945626bc4528a25000607d40188a210c2a28b424689cf000e19d450e889b034e1c42007ca2b144229342f78a27063625b424280fd134a1b1c2fb8619079608fc13c400d94421b1c444848512da0b9426b83330df90016510896d0cde19c404984630681000e0018a2d006228842d285f88007000c51689db000a00c45108a1f0bb2289c18d82551412006450f8005000628b45138031144217644b285af0042276c2ac87c500fe00340018a1f145a00c451085d9008100360078a09006228844b285d9006a28741a882c1058601fc3e2804d13b616bc46d80330036078c10887950c3e29940068190801f003c4a3856d08ed003e3e289db144216bc4b28a1f0bb2003c532809d0c7216340e38496803322143a78305143a0b144458733112a20244f3400f90a62154100400d85e60bea001ca25000628b44e780050f9222bc0188a21143e0fbc51389b1001a003c4fd87a5003d003e4428025143900365138255063606944e787c9115e00c451089650bb200640d282cf03e6289c12a831b139e1f240188a210bb2003c50e80271362289c12a831b034a273c457803114420fbc4b285d913f626841bb869b0ce228ac029800c804f055c1eb82c30582222c46d883707d60bb200cc93709da089427289f302ae22141eb83d3143a222c41b8809013a0bb402487250e6d003e007846d057900365138a21110202a401e883707e602741c580490649000e0188a1f189a07744d58c61008a28b400287c9115e25d44fe8cdf0b3e08f427e8de3139e32d46e18a210bb2289c6b3831b04aa22143438305143a2f644458019000600c450f8a2d000a13f45138885143a28841f780250019000e6d885b313620cdc404883711da03bc3c88007034e0bb431c88bb04221b8416e81e9084632744cd814b1c32000c48c8124800700c45108a1f0b9a318462684fd144e22145ec876f07f2027450e82551ace1f24457897513fa337c6f189651b8617641bc80610006161c0348dc7080202f448e805b124d00963cf87990785003651382550636287c02884fd02ae0ad400680310f9222bc4ba8885060a222c50e8a21144a00943048291090d00964fe89f313da22bc0188a2112ca287c2ec8a2b09b2252c2ca88db0e6a109c47a86531336050431b80b88023220400840138a0a14ba008c4f5111d00165168031144225b450f85d9000a00440d381a5035a06bc512866313b618140c88a27118a017a008ca1f145a00143be8031144225b42ec88af139e1f2400886630b5e0e043038783030a00844f689f30e120642008c7c9006228841f7896d0bb2289400882630f361e7c3cc849109ae0f0c1eb83d3143a222c106830f146e131c1b24011944a0b3c4e788af0efa00c4510896d0bb21f9c0088057143a222c1068087144e2894164820d0f920c6c525857b07ae136c1e683d907a606a4515805500860d8404589970f862082008c77d0f56120c1f789cf00b100165168031144200144b688af0efa023a002ca2d115e00140d38710800b00c450f8c4d03ba26ac6308045196a28b427e8de3139e22bc51083ef0efa370c4b685d9000a28b44578a1f144a289c14d803f00221c42002cdb1059e16cc4d887c919be001c11e859f0cea118c35c8bdb107e23b43b780130032327443c879111760b745138db1196a28946e1805d09b6359c70c8005017a0312008c031144213f45138051062e273c45783ef0efa25b42ec866d0ce219d423185b70b62287426d898b0746083404282c9002228ac41f84e3028e021c33f8183004a01541a1836f004e00a201fc9cf115e13f43be8031144225b402e86ab00ca20fc338803e80cb045c02e86ab074e24c441f405f86560c6c0ab8305058a222c541405d911621f442d405b81320c82011c9d30cca134c011405986ea20fa02bc7db13d100f6243827b047e00f428484128093288442484c301860844263400f8092003a029c327073a103c1f2404d8f8a280c51087270cbe1b9c28885130baa1d7c19681c90722277c52080dc805b288409b802c809706943548a1d007607d4191856b00e608b42b280d4808f2274191897f080604d2021c1e300ae06ca00cccb5144a318450f8c4d00261dbc00c40418f8a21f43be80e906561ad41cd403990761a0a01ac9db0f8a2884399888104120fd2019c56904b20dfa016c1f1021a04640bb863d0c3d00760f3801c8047028c04f809b0e66168a010ca210e420f0200ec1b103c9006e0188a210cce287451286cd09961814119896e80271ee46308a21143e31342e6876f0749002e3e8887e800f19c43f18998800b35ec00c884100410006000841f1446001400384fd145900160008a2d0016052451089650002002c09e813f029228840028a23144e287c10e87130a1a001c03b8a2d139e12fc4d88a6f14520d1c185849d0312116c588877b0322034c40f400b8002004c0028a2704be002a009ca230002004c09e8a1f000e01dc5158a1f144626fc25f8a2d113a041c28340138036004c51381c50009))) (q (ReplayFast.packedGroup 6 0x360e08007000607d400f8005034a004400b800d00de15aa008c031144228ac45284ea801f00140188a2106360d443a78a1d081a0232005c9fb1362287400589fb0cde19c40e8400b87da004442f885110ea1ffa004c50f03ea109c51387df009628ac00a80471459001e0058615145600240e08007000a00c451088351126000c006ca27063600ec12a8ad48017002c0028007143a000c13580090382224c03d857d04ce289c18d822a8017289450440078032001c131800300120014513831b0076002c18289b105220032003c031144200240118a25000e26c400184f9000a1f240fa8a27063600ec12a84bf078e004c182888b001e005c1d087e90b321b6c0f4823f0cee1474290851911ba15542c4822710261872007c9b10062000c0048a2b0b262294007401393f60042006c6f506e209ec515823f0746164c22b4007800607d4213813709f20b94003400980121f2400686151456006c50e8263000a000c51387df074222142cc885113621332006c009001a004c50e401b806203dc5104019806203dc5104013800a000c51388850f4a27ec3d18a5f03aa28ac00b89dd147500360098a27063600241318003000a00ec0058305111622143e480311442293427c81370dc626c425f800d002e0e843f485990db61b1c010400d944e00c4002800300120c6c005888509f2293409b86e3097e26c451085ef04c60c14445874f0f9228ac00680090cde19c4231400d8f52003427c8a2700760c6c36387e900c60a4413f400d95c20a4400c800d06e1004e5128a08801b08fc451400b8f4a1e8c52f80128013009c0188a21001600242f589fd004a1f9400680788013002c0028a2704aa000c01d831b0062288452684f9026e006c3f282e5136212fc00e8885060a222c0148a270006293409b84f900360b940188005003a221418d8255060a222c50e803b097e26c43f28a210bde26dc005802b13da25b45108009077e0e8c4a286db076a0bba015c8a5143a00240ce8a0d1272257c1d189490db615b417788150ace0a62014ca2b0742166401086da804f289450440258cda00c451085eb000a289c18d881b0e9d008611f82ef0ff61464422401d800607d44fd801d113627740d380170d6d00764fd80111439006e0028a2706360d443a78a1d13f60042003c031144200145138351143a0c6c00487c90e9e27ec0018a4d0bde26dc3ef8a2b114a001c34f893912c2069c0ff8949045e21ac2b5806d1255002e0028a270062288400d866d13fa1cb450e8885001628b200dc211000a289c001831b006228844db8a4d09f21d042f781a70fd2005c515800700c607fc4b683be800f18bc3a74005806228840038021106a00c45108007004228943938003000a007416082c312fe0b142f5896d03ea006c13184910f361e643cf8305144e222c01d805f097e00941ca847d089a18ac2d4864908c605d40b782f9022228ac37489bf12f1009651280311442197c3b583fb095d006e00d8003000a001c00e802100622894510896d0e4e17ac3b980e305820b0c4bf82b7058a289c18d8025137e28ac01383051116274c3c1402583ea289c01d84bf05de00c451087270bd625b4222823f004a197c0188a2104b61d8437583a8804b28ac1d0839f004a1662013c3a1007607d40b68025805a231200dca2700060014003801d004200c45128a2112da1c9c2f58773056e0bbc32f82c50076097c02e805f072e12fc3b5843507f6006c3bb8483095d00860018005003a0b04161897f0062288400385eb12da07d42d68029143a1e643cf8485092a19ac0a680f5097e26c446986eb0d1d00760188a21000e17ac002896d000607d400e8a81106a28742bf8137027610b4010401d944e00c4510896d09ae001c2f5800303ea001400e80250052289439387730636045c51e8026805328842f5896d034a15fc0f78a1d0422121424a888915f60dcc42c8421019e1ddc42586f90dd2140c07a89b10d3100965138031000e135c0128003027a28844b685eb0e4e1dcc002831b147a009e4e9826f0f050096001813b026e00740028a250bb6289a010c5db144d00760038031144217ac26b896d0a16001400181f5003a280c51085eb12da04f449b88af145900762bf86911449006e510896d0c561dcc3d782ef097a06440bf817b0db6048c06889d906f9001e00280311442006c0038a25000607d42f781e70bd217b400f84d70cca25b400e89d306ea035c07082d0803700c4510896d000a000c0fa801f09ae00843fa8007144a1994012873f04de006c3b9874503221dc402b84e30af6289a012c005000e28940188a21000608c4108803903ea007c0108025006228844fd85f1002e28aa012c787144d0086002800309ee06b409e826d000e28940fa80311442079c00f84d70cca25b400e89d30ee629543a281910dfa1dc40278a2700ae00bc471401f87ba137200dc031000e024450e4007800a000c0d288c109f20bd426b803114421aa450e86c70e5226dc4b6826f0fea288450e848511121bf4264849f1041001650480311442006c4b68007000600ac00281d7144a069c5138017063600ec1e587e90d8616640cb8669047e12fc4d889fd003e1f2450387990672111440a86f6803f26c43e48a070caa1b6a00dc003144a001c00281a3149a005c4bf400d93fa19b44708a88800b) (q (ReplayFast.packedGroup 3 0x10944d880e4800700145138031144200240018a25000e000c51280090062290c5104007943a1a444424003800607d4003800b05820b0c2d68a1d001200c407b8a2080170014005874f0636289a005c009001600c451085eb0cda206a005c0311442001c002800300121cb450e826b0e4e28940fa857f026e0af45134009800e000c0fa801f00120034512800f144d002600880311442000c0028007001226c40fa81a503d2083c10881f30d521f2400f8a27063600ec12a8157097e002c51581fd002e00dc37a83a1055215ac15383f30b321b6c1f083df00de06344198357038500465128007000607d400f800f144d) (ReplayFast.packedGroup 0 0xa230002000c20e8a2d115e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080000a09000000000002000000000000040084000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080000a09000000000002000000000000040084000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000a09000000000002000000000000040084000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 86, 91, 102, 157, 204, 207, 213, 215, 235, 243] 0x8080000a09000000000002000000000000040084000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
