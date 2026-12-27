import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d21a432849) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xba56d236)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd9dac248)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10d613266)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xca58d240)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x101dfc260)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe5dc4250)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17e2ec578ab)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x117e2826c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc357f23c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023f470881)) (.fork (leaf 0x19224444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xfb5ef3dc)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe05b924c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x111e1c436)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1cc31853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16625c49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10760740c)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12a824)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb255d2b8)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11fe38270)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846f8d9)) (.fork (leaf 0xda1ac3182b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbf57723a)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x12622c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf7de825a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf21d439855) (leaf 0x144e82286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdcdb2362)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021c436851) (leaf 0x140850))) (.fork (.fork (leaf 0x104147) (leaf 0xce595242)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x14620c11803)) (.fork (leaf 0x12223c46889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x131832)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e43b859) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe7dc838e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11be3026e)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da39471865)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x4f01e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfedf63ea)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe2dbe37a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ba3544e895)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x114e22442)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61cc31853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd5da4346)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10a60d418)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x104a07) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12b8a6)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xb6565234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13a844)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(filled h 14 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b85f)) (.fork (leaf 0xde1b435863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbd5732e4)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2022043c861) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdbdb035e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x20230440841)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10e615266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea394628a5)) (.fork (leaf 0xde19c2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x121812)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4888f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x102dfe3fa)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e634c59873)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0x14685c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1378be)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d2394718c5)) (.fork (leaf 0xe21b43584d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc4d82302)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5)) (.fork (leaf 0x11e23445883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xfcdf225c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x17a2b44e88d)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd45a1246)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x13a2540e815)) (.fork (leaf 0x1aa2644a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10960b414)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xeddd4254)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb4561234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x121e3c272)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc157b2f4)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x18624c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12e82c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a472869)) (.fork (leaf 0xea1cc32855) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdf5b724c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xda1ac32863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b3))) (.fork (.fork (leaf 0xd219431845) (leaf 0x110e1a432)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3a4738e3)) (.fork (leaf 0xee1d439853) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x122894)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15222414809)) (.fork (leaf 0x16228448889) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x105e04406)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e42c839) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x103153) (leaf 0xe9dcc252)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1da3a4728c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x103145) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x72064)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xffdf83ee)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe45c124e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da394568a5)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1368bc)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61ec39833) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd7da8248)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2644b893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1338b6)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021f42e83d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf1ddc256)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb8569236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x125643484)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x128649276))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbc5712e0)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2022043e879) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10de14266)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xcb58f240)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2444788b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1025fd3f8)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe65c5388)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x118e2a26c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc3d802fe)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c470881)) (.fork (leaf 0x19226444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xfbdf03de)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21d42a835) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f44087d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x11361f26a)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61d439853) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x123816)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x152874))) (.fork (.fork (leaf 0x10aa13) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xecdd2254)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb355f2bc)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1398c2)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61bc35863) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc05792f0)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x18622c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf8dea25a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d439865) (leaf 0x145683286))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12681c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b22644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110619430)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x10c147) (leaf 0xcf597242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12222408809)) (.fork (leaf 0x14224446889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x105603262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43a859) (leaf 0x14785e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1298a2)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c728e3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x138840)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340880d) (leaf 0x1ca38c628a5)) (.fork (leaf 0xe21bc35867) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x5b036)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xff5f73ec)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x2023c4768b1)) (.fork (leaf 0xf21dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe35bf37c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1be35c4f897)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x115623444)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf61cc29833) (leaf 0x13f677282))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x124818)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x154878))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ae0e41a)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021f43a86d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf0dda256)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0x11b806)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x124e42274)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 38, 70] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1b43582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x11d80a)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x20220438841) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12d8aa)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a473869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdc5b1360)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xda19426845)) (.fork (leaf 0x1422644b889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134838)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021c437869) (leaf 0x13866927e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xcd593242)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x11620c05803)) (.fork (leaf 0x13e23c4580f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1035ff3fc)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43b875) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe75c738c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba36c668cb)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11f88e)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x7)) (.fork (leaf 0x19623c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfe5f525e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe25bd24e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3345688d)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x114621440)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e61dc39863) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd55a3246)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x109e0c416)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x102a03) (leaf 0x149862))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeedd63aa)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb5563234)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x122e3e272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce39471863)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11e88c)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13224444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x109159) (leaf 0xfadee25c)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d239464869)) (.fork (leaf 0x1ea1d439865) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdfdb824c)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xee1cc33863)) (.fork (leaf 0x1ba2844e81d) (leaf 0x2b7))) (.fork (.fork (leaf 0xea19431845) (leaf 0x11161b434)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61d439853) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba1340e80d)) (.fork (leaf 0x12e25449883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x106e06262)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xeadce252)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb155b2b4)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde1ac3384f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x109145) (leaf 0x120890)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7506a)) (.fork (leaf 0x15a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x130830)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x128820)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1622bc568ab)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11762726c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61cc31833) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd8daa248)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10ce12266)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021fc3d877) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c828)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb956b236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x126645274)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbbd702de)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2022043f861) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf45e1258)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12589a)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10d613424)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcad8e240)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1025fd260)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfe1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11862926c)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639471863)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc357f2fc)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e470881)) (.fork (leaf 0x15226444809) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xfbdf025c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe05b9370)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e440879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219422825) (leaf 0x13583a)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de39c718c7)) (.fork (leaf 0x1e61d439863) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd2d9e33a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1a625c49883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1328b4)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12a8a4)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb2d5e2ba)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x139842)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846c8a1)) (.fork (leaf 0xf61b43582b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbfd782ee)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14622c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf85e925a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d439835) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdd5b324a)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422644a889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110619268)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021c434851) (leaf 0x1408d0))) (.fork (.fork (leaf 0x107147) (leaf 0xced96242)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x18620c21803)) (.fork (leaf 0x14224447889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x10815d) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e43a869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x129822)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be36c6b8d3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11c63126e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1da1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc758723e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x5602c)) (.fork (leaf 0x15a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xff5f725e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de39c5786f)) (.fork (leaf 0x108175) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe35bf24e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3545a895)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11562326a)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd65a5348)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10ae0e264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021f43d83d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf05d9256)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xb6d66234)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13a8c4)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xbdd742e6)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x20220438861) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d82a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdc5b124a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xba15426845)) (.fork (leaf 0x13225c4a889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615428)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea39452865)) (.fork (leaf 0x108a0f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x121892)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e27c4788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x108177) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe75c7250)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11a62d26e)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d2394718a5)) (.fork (leaf 0xfa1b435865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11f80e)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x85)) (.fork (leaf 0x19623445883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12f82e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3945686d)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12789e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba3344e88d)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11462126a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce38c638a7)) (.fork (leaf 0xee1cc31853) (leaf 0x13d673282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd4da2246)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0xea1541a815)) (.fork (leaf 0x16a2744a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x109e0c264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb4d62234)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12263d272)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x11e80c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023fc778bf)) (.fork (leaf 0x18628c41803) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x12e8ac)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23a472869)) (.fork (leaf 0xea1cc32835) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xea1cc32863)) (.fork (leaf 0x1ba2844e88d) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11161b268)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19222424809)) (.fork (leaf 0x340580a012223846010) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x106605262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xea5cd252)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb0d5a2b2)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e635270)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1bc35867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x107145) (leaf 0x120810)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x73066)) (.fork (leaf 0x19a2b44688b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1005f93f0)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xfe1dc39867) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de39c578a7)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x116e2626c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61cc31853) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd85a9248)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10c611266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf25dd256)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb8d6a236)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x125e44274)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b89f)) (.fork (leaf 0x102169) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbcd722e2)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2022043e861) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf55e3258)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdbdb024a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da39462865)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcbd9031e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2444788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x102dfe260)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e638c59873)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe6dc6250)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba354668c5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x13783e)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21b435865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc4581300)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x20238460881)) (.fork (leaf 0x1922a444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xfc5f13e0)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe0dba372)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc4087f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xf61dc39853) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xba1540e815)) (.fork (leaf 0x16a2644a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10960b264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11a804)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12163b272)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc0d7a2f2)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14624c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf95eb25a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1d439835) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdedb624c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x20238440861)) (.fork (leaf 0x1b22844c889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110e1a268)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xee1d439863) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x122814)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1322240c809)) (.fork (leaf 0x16224446889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x105e04262)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e434859) (leaf 0x1478de))) (.fork (.fork (leaf 0x101153) (leaf 0xe95cb252)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc728e3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1388c0)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3584f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x102145) (leaf 0xc7d8830e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6a054)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xffdf825e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x2023c4748b1)) (.fork (leaf 0xf21dc39837) (leaf 0x14585a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe3dc037e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee35c5b897)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13683c)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x142854))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x124898)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a815) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x133836)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021f43683d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf15db256)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb7d68236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x125643274)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf61b435863) (leaf 0x13c848))) (.fork (.fork (leaf 0x10210418821) (leaf 0x11d88a)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e47b8d9)) (.fork (leaf 0x20220430841) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf75e725a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21d439865) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdcdb224a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1942a845)) (.fork (leaf 0x1722644b889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1348b8)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021c437851) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x101147) (leaf 0xcdd94242)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4780f) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x103e003fe)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e43b869) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe7dc8250)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c6a8d3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11b62f26e)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da394718c5)) (.fork (leaf 0x1da1b435865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc658523e)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x87)) (.fork (leaf 0x1962ac45883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xfedf625e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe2dbe24e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x17e2bc4f88f)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x114e2226a)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61dc39853) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd5da4246)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2744c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10a60d264)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10317b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b826)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb5d64234)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12363f272)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc2d7e23c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15224444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfb5ef25c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239454869)) (.fork (leaf 0xea1cc2a835) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdfdb836e)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf61cc35863)) (.fork (leaf 0x1ba2744681d) (leaf 0x2b9))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13a2340e80d)) (.fork (leaf 0x16625449883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x107607262)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xeb5cf252)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb1d5c2b6)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11f637270)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3a472865)) (.fork (leaf 0xde1ac3382f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x10c145) (leaf 0xc9d8c240)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x79072)) (.fork (leaf 0x19a2b44888d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1308b0)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xee1cc33837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x17a2ec568ab)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11762744c)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61cc29833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd95ab248)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ce12422)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c8a8)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb9d6c236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x126e46274)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d0e7a18a7e9ef73d0c53e4f799e8629ea7bbcf4314f13d3e7a78a5e9e933d245274f759e9229327a5cf4b14813cfe7a58a3e9e7728c479d8f3f14453dce79d8a1e9ee324b41264f6f925208d27b6c92d02913dae494812c9ed324a401c4f6784661c5c49c4f65887a111449d8f638bee19827b0c6650bd618e27afc9390e22220c4294f5d8e22220c39b4f5b81d624c27accc010e46300a79acbe31e3e2f926e5c93101ce372c0764f378a8618ea6eac27b1baa0a0a7a2c9330c7226a431b4f4194ae296479ec577010e24da79ccad31e3a2b527a3caef15e23d363018605126a051c49d4f5395fa3c9457f4f57957e2af44b98a949eab2a0c7aa8f511e862ae47ab8a6f14fe2a3c7aa8f431e9e2ae47ab8abb15422a8c54a8a8b14fa3d4c5364f5795562aa4532896f14cd3d567aa8f571e862a047a88a731e9a298c7a48a551e8e3ce479e8f411e8a3cdc79a8da51b46279279acf3513e53cde79b8a009e8b3d145054f419e82286279ecf3d14513ce679c8a389e8f3d1c5234f5795062a4a7aacf431ea23d3c5528aa7152a2a0c5478a7f14e23d4e52f8a5712d2296279dcf3b141a3c645074f3b9e7628427a1ca751e4629da7a8cf4f1e9a29827a7cf4f1ea23d0c79f8f3b146628d45168a21144628745088e95141d3d467a58a429e9f3d245284f4d9e9a3d2c7a38a449e9b3d245294f4b94763c8451e4f4994923c6c5254f479e723d0c51b4f399e7a3ce45134f3d9e823cf450b4f419e8a3d045044f459e8a3d1c6d18da113c53d1e79a89f09e8b3cdc4ff4f439e723cfc5124f399e7a3ce450a4f3d9e823cf45034f419e823d0c6d08d9f13c13d0e79a89ee9e833cdc4fe4f3f9e723cec5094f399e7a3ce45024f3d9e7a3cfc6cf8d9d13bd3cfe79a89ec9e7b3cdc4fd4f3b9e72280c79d8f3d1b3636644ed4f3d9e6a27a279dcf3713ed3ce679c8f3b1b3a366c4ee4f3b9e6a27aa79cc9f91e6f24b44fa4f359252279a799c009134e002a798c009134a002a797c0091346002a796c0091342002a795c009132e002a794c0091312002a793c00512b6001a792c00512b2001a791c00512ae001a790c00512aa001a78fc00112a6000a78ec00112a2000a78dc001129e000a78cc001129a000a78bc92f1256251a78ac92d12522512789c92b125e250a788c929125a2502787c00b124e0022786c00b124a0022785c00b12460022784c00b12420022783c91d00153c1648d800a9e0724640054f019226002a77fc91100153bf6487800a9df722dc0054ef9916a002a77bc81300153bd6408800a9de71cd40034ef18e66001a777c731000d3bb639780069dd71cb40034ee98e56001a773c729000d3b9639380069dc71c940034ee18e02000a76fc6ff00053b7637e80029db71bec0014ed98df2002a76bc6f700153b5637a800a9da7185c0034ed18c2a001a767c613000d3b3630880069d97183c0034ec98c1a001a763c60b000d3b1630480069d87181c0034ec18bc2000a75fc5df00053af62ee80029d77165c0034eb98b2a001a75bc593000d3ad62c880069d67163c0034eb18b1a001a757c58b000d3ab62b180029d5715840014ea98abe000a753c55d00053a962ac80069d47155c0034ea18aaa001a74fc553000d3a762a880069d3714bc0014e998a5a000a74bc52b00053a5629480029d27001c29380049d23001c29280049d1f001c29180049d1b001c29080049d17001c28f80049d13001c28e80049d0f000c28d80009d0b000c28c80009d07000c28b80009d03000c28a80009cff000c28980009cfb000c28880009cf70024287800a9cf30024286800a9cef0024285800a9ceb0024284800a9ce70024283800a9ce30024282800a9cdf0024281800a9cdb13fc0044e6b89fa0022734c4f90011399e27b80089ccb13d40044e6389e60022730c4d90011397e26b80089cbb13540044e5b89a6002272cc4d10011395e26780089cab13340044e5388a60022728c4510011393e22780089c9b11340044e4b86e60022724c3710011391e1b780089c8b0db40044e4386d60022720c369001138fe1b380089c7b09a40024e3b84ce001271cc265000938de13180049c6b09840024e3384be0012718c25d000938be12d80049c5b09640024e2b84ae0012714c21d0001389e10d80009c4b08640004e23842e0002710c2150001387e10980009c3b083c0044e1b841a002270cc20b0011385e10480089c2b081c0044e1382ba0012708c15b0009383e0ac80049c1b055c0024e0b82aa0012704c1530009381e0a880049c0b053c0024e03823e0002700c11d000137fe08d80009bfb04640004dfb822e00026fcc0a3000937de05080049beb027c0024df3813a00126f8c09b000937be04c80049bdb025c0024deb812a00126f4c0930009379e03780009bcb01b40004de380d600026f0c0690001377e03380009bbb01940004ddb80c200126ecc05f0009375e02e80049bab016c0024dd380b200126e8c0570009373e02a80049b9b014c0024dcb80a200126e4c04f0009371e01580009b8b00a40004dc3804e00026e0c025000136fe0028023000d36f60028021000d36ee002801f000d36e6002801d000d36de002801b000d36d60028019000d36ce0008017000536c60008015000536be0008013000536b60008011000536ae000800f000536a6000800d0005) (ReplayFast.packedGroup 6 0x335c4048cd49e9f24cc7a789391a7622ac69e4f4f9a76430469e5025a04a359c8848d64a04b24e48128d6722323592812d025127d45366c38f311b113d466c78f331b213d0e7bd8a911e8645047a88a6e9ef73dec8a68f411e9d45368a08a6ca29724cc585862316193d666018c011eb2092c49d5149839e068c8a3c0810fd224da8a2c1bf1269450e49c83771fcd45065328ff114cd44fe55e8abf0bb6175478b513d8a6e168a89dcf231e2944e649f875b220544de3898790a26b14f431d51338bee197a898cf1f044a087a897cd1d07f6347a896cf4d1fe21a840df5129926e44a44e8878ea25724e442989c910a944a63c389369d871964761865ca24f24d409e90d4a24b24d40e281bf1c0e3db2891c93f119627444685121839224d288fcde91bda068288ecdf91bea068288dc93d087a108a88cc49d222f442449c5115890e24fa889c93122231ba42db510f9f423c540208ff8a21b18d4499510b808e0a5a884c8e3094224fa883c5c31e2d43be0e581cd03a23c5415d90ef129144160c381891e2144061418dd512720ee41d88e3b2201440e46f881711a544067078f14a1ff1b4449950fd9c5a3c5287dc4290862252287cc94903f2072c0e250f78d9a24ca87acfb71e2a00cc06b50f3894a07440d150f1828606fa877c429057a0a0a876c18900e143ae0e681870246069a874c0ab1261439e1f183e51e2943961cb83951e21438e14d829f12c2203c49850e1926e1c543f2875b11be436286fc9370f1a27243c750dd926216e475885b6a1b73e8413e50d98f1224da86bc84f127141de3d390770f3943560e681c6a1a706fc0e28e0721a3073c78a50cf8bae17644a550cd910a220443f88831e2e17442e9894aa19734744438d1ea1933e8414e50c7926e3c5c2b48fc30f1d43163e287c30f923c5c337894aa18706844b281a4a18310bc49e50bf883a24f27d7cfaf083942f62b685a2a17719e433b894a9ff71dcc7fd50b98c3e1a3c35c50578d9a415a85bc6cd0c361bb435d50b58d0e1a14859c7391e2542c63b887390fa942a636690a8a04b35946b3902511ce24da7ffc6cd1ffd42be37286890d7942b636686b8a1571f043dd8f16a153186c37486baa14f12ac17f50a59112223c4a550a3a02e232a841c80b210542865a18b56a13f2e340e98b8ea13b1c7c84dc7a7136a1e8284cc0ef1261425e30d86c0a12b24f41c4843d20f9424e3c88936a12322cc83f508f9d523af4789500186fa4002846c93d071210fc83e508b8f4e26dc3d2508987fe2522843c61f210b179c2f150838de6247a83fd07f127942067579030a0ff106c4cc841e9ecb110c7b2507d883624f283dcd4f1e5a354283cceaf1d6e16fa83bceb5200d41d668e8d1f112a225c78b5073926207f4078507181e224c2837cf170e1e1e42836c8071fb141ae498896d01d53fc67f88587126141a663a8c88a0cf33847958ce2a0ab35c482a50658e2a24e2831cfc30f4141861c48480a0bf264c244505d86fa120a82dc44b04a541662218298a0af186c7fe5021a04235ea82ad0211af1414e440887f1295414647d88f51295413e1bc9034a09b122c4c18480a09721dc49d5047a08e16ea824c6cd0b49411e4d785bca08b23ec377891e9d9324cc31a8ec90c65410e49d887313b221da820c43d053540fe2f68f16a07b110c14d503b893e062c24350398cfa178a81bc49f090d40d649f84bf2001406e484901aa067112c0a6503191fe3f647f28eb91e2d40be49986650bca18ea816c61b0dbe199c330502b8cce19ac4a550299a3a0f9c68f50279266190c3258634a04b35942568d66a0471ef44a550219aea3cbc6bb501f8d221a3c789501d9faa232a80dc6010d45405e3b69016a0331b342d14fff8c363ffa80bc76b1e25405632c89bd0cb53dc67b890138e4624ea808c43d04960a6a807cebb1e2d40364998633137a18c2805c8f711fa252a804c3b5131e0eda800c93f03164002803cef31e2d40160a2843f02f13fae3668feaa0071c5446f884e9f8b3f1449b5001893612227ffc6890d7d3ff637486ba9ff71dc47894ff9853a264414c4ff78d1224fa7facf2f09b53fce09585f312713fc6048858912693fbe242893e9fdb3cbc18b84da9fd71fbc2d14fe986ee10827f3c93907620ee470783e31e293f963ce8ee70f453f8e49a89030d453f860a283d09fbf24d409c81c89fbb19cc33b8fc29fb71c7c3ce4fd98f4a272c3d14fd791fe1d4c3ce4fd5904a209c7894fd391fe24fa7e8c3891f9f12fc2404fcd8ffe20144a54fcb8982243449a4fc38f5a3f0a7e4c7e70fbe252a7e3c2cd059e3c427e2cfad0f1a3f0e3d88f169f8324d425f8fbf811e06fa7dec5fd104e178a7ddc663137619727dcc935127e12046f181be9f6f03d407b8f149f6b23cc47284889f671d443aa8f129f6324d40e4897b03893ebe1c1882312713eb649b87891dda1e327d5c2c705863c427d4c2cb05923c427d3c44508453e961ae83631f471d3c3ec4fa185460aa478a4f9f9b2e369a79acf3517dd3e7679a8bec9f373cd45f54f999e6a2fa27cbcf3517cd3d4e7a98b089f2b3d4c5834f939ea62c127c8cf5316053e3e7a98b009e8f3d1c57d4f8d9e8e2be27c5cf4715ed3e267a38af49f0f3d1c5794f399e722b7a7c2cf3915b93e0e79c8ada9f033ce456c4f7f9e722b5a7becf55159d)) (q (ReplayFast.packedGroup 6 0x454e8a98bd8a5272e94948cb91251f2dec946cb6525172d54944cb411eff2cb47c3d14b16393e3e5619140a2973d3c8a58f8f1f0e2b945608f7ea297452c5874f4f955a45365428a969eef28747bb4f5194363dda7cfcf9f1ea245346c64f519ea236527cfcf9f1e9e45346c54f4f9ea2364a83dd07b1a9a3d3c6a1507ba0f6355a8aad1551a963d3c6a05155a0f635527b9cf731a923d3c69f4f73a0f6354a79fcf3f229e337a79fd06719d53dd67ba914f19b93dd68338ce89e833d048a78cd89e83419c6724f819f023d047ac8c0c9e83454460d4f81983a309a7c4cf891f023d646054f81a2a230627c4cc1d18493e2e7c58f891eb230227c4d151182d3e2e60e8c229f273e4c7c58f59180d3e2e8a88c149f2730746104f359e6a3e4c8c48bd29f27454c5f04f9d9f3a3e4c8c48bd09f27454c5ef4f9b9f363e4c8c48bce9f27454c5ee4f999f323e4c8c48bcc9f27454c5ed4f919f223e4c7c18ae91f153e468a58b12a28345047c88f891f022b9a8a0d14b16213dde7bb91411e823dd479f8f7322a94a1e1c7893b0706207449c52859a8a11146a35283999633249418cc9069a332a941c7eb126d4a064078363126143be0e790eea1fb3c7c1418dd521fa087a862c7c72189458e24d84af0956458a869d0d3126943b678d808f21d949fe78e8161027e048293ecf1b0ad21592899c665226549ee78d807700e149e637486b6a26b24cc3349134a4ef3c6c053808f00e1421678e9084a19b3c6c8765103a20624fa86ac93502724352867c87f1102433c86650839e3e08941bd821e9e673ccc84152759e361592939c8ff1276240c4828fe11269411679990449ec33d844994f5d9e4e3d727decf1d1f793f467e8893ea4e3106c49e526f88823ccc1ad84e70a0149b62d289b10b5549ae49f8489132a1212835d06b213140268048938a4d33c8c0525267891224fa932c481127d498e245893ea4c30f4449d525f8d5624d292ec6a71269496e3548934a4b31a9449a52578c7624ca92ac2ff126d494e78f8702a4a33cb445c524f90a224e2926c8731275492e43d893aa49321d449d52479e5e2452922cf270e6d490e438893aa48321e449d523f9e6213ea91ecf230b3148ee3c78936a4731e2c49b4f6d9e9a3db291bcf1f043d48d63c68936a4673c842ad52319e562052917c3b1127148b678e8120a4570bf449b5229860224da913c303126d48961838936a4473cac1ba5221860a24da90fcf250c31487678d8070a4373c6401652199e4e09aa90bc3b9127148561d78938a4270ed449c5211876624e2907c3b7127148361e9893aa4170f6c49d520987b224ea903c3d712754816792815ea4073cb422a52019e42018a8ffc41d127947f6210893ca3f7107c49e51f9838624d28fbc1c5126947d60e089349e533ca410851f3838e24d28f8c423127947be4298938a3db215449c51eb8c6e24ca8f4c6311265479e31c8932a3cb18cc49951e390ae24e28f0cf31122d477e799891ea3bb232c49f51db909a24e28ecc8d3127d475e467893ea3ab233449f51d381d224c28e8c0e71261473e241893ea39b16ec49851cb9e3615928e4c5b71261471e2de8930a38b16e449851c39e6614028e0c3e907de25228acc9330cd6228c31b4f49927222a488490d69f073e0c7a48ac71eae2af455f8ac90b922aac5578a99150645627a4cf4923823d24541915915362a147bb91411e823dd479f91551ee6286c4af8a1ca3832a5454c8a8322b146fe5dc90ff176d46f665090ab194546ee35c89c10d7946e636690b8a36f24fc4808689224546d612482471fae24ea8d9c0b301623c428d8c6cb0aea169a8d7c7d3139a1f628d6cb3d0cda2cfa8d5c42d1279400e8018938a3530e0478850059bb6373c80251a781da24c27b1c6651ec53b0e7dd8ec30cd23c5a8d2c421127945568aa8a2ea04b40946b551a3a04a35a27a4cf4915693d067a08a5aa283450453451a1839e073478a822b21de0a0a8cfc1a312ee069a8cecc510556314a8cdcb8d0d5a2e3a8cccca10f66328a8cbc6ed101216d40745195811e464e4038930a3231fbc85887d50e763c4a8c7c7d51dba43628c6c27b1c6609f28c5cf271e2946265e486ed178d461e5cd8b9d171a2e3c5c0898716f146163518934a3071fac3f2827aa3031ba435b517f8d921ae28bec14507b145ee141895d04fd45e611782fea2ef3f1c2465175927a0e348b9c43f083545c60a186e3126945be1ae910ea2db3f243ec516b927208bc25583b0a2d31ebc3d5894a9f9f3f3c49f5167927208ac1f183b4a2cb24e411784990761458e46791618ea624da8afc9350396071a8aec5850b6d4136826893ea2b7180432c4f559fe6430a7bec3130f6624da7bdc54f05353d0e49c837d085a0ec279cc3d512753d1e78c85309fe73fcc4994f538eba1d647894f3b98a20ae46295157a2ae3cec7a98f471f0a2bb479c8f4315063dec5458f7d1eae2a727a1cf7d1eae3d0c5508ab71eaa2b4279dd14b162d455e58c8b289e97452c58a4f859f0a3d2c7a48ab722ae3d0c5514f4b959a3d245598aa915562b2c55f897515793d268ab8a9f150645667bc8a86a2af3de47bd8a8c9ef33de48ab91591e923d2c8aa8f3aa2b33d0452e5157a28229aa8aad155126228b42a78a2aa2ab28ac0268a2ca2a72f547948bd6a2a3303c7938c10a29f) (q (ReplayFast.packedGroup 6 0x3e4495453f18a964d3a9f7d1ad16354fb621e9260a7d700fc017921aa7d330f462253e7913e227478b4ee99dd249029f2c33f066d4f8e7768ee30f4d47368e68e9f23914f862e285c712954f7e2ba90d8a7bb26c484952758afe49d29edc933115217c480650c1a18224e29ecc22727af091c91b53d5869a1fec49b4ee99dd2490a9e9c48f09194f462e685cb12954f3e47f93b4a79b0ac478a53cb897225229e4c4bf09194e5e0459396a78f01e493b53c5884e25229e1c6651e2d4f0648185850f394efe68b92d5271645066928d272052342c6884f57a35a2d1a7fac4a31fe93e167c28f5722814ef662d93bb986231129dccd1d113e347a9dacfc321363f6438e93b4a76f3f0c84d53b58af63c5a79cc93b1e72264490453b38f6215ec3d153b199fe34429d7c71d1e2d4eb67f8927aa7573e547c153a996c62daa762c49b0919496e92d8ec523094e9e8498eb921b14e969c7879ca747023493453a19276343481492cf1a2a34949c5539f91fe131449d538987c24e2275ac7a71d6a1e729cec18324054e6e3118932a7333264657539780e648729caccaf19814e4e5f8936f17e54e4621e91f0a71f092491b4e4d9c9a2522751d1e51d46479a9c6cd151a493df67be8f14a7174b5c8a7902125463e5482a8f82a7130f7c4a4538796d62e02993d3271279403e49885850f463f9480791cca70b15cc3c953838a6a3d1a837c9371f8a3f0c2b9906ea70324c42e0857b23994dfe24f91cea6fb15d436b85a2a6f7110c83e53658d9a4d9288bc4af222d4de67a69242a6ef17042b785a6a6eb24e449985f1115647b29b9c6c9212d4dc605680af1e214dbe7b38231126d4db63f187f120a54dae8fc897923ed4da6789935b1e8d4d9e36493658c361b0a884c49922114d8e3489351269e407a9b0c1150226252288cc8df127e44640c59114a6bf1adc4df86bca6bb14e47a3535b8c4e189478953598c5247fa9abd0cf265e4d5629e926ca6a724e44a59053114247ba9a8c6210c3e3c4a9a7c53b1e8d4d360a0922ca69709f44c68280a69337549a3c8ab12654d1630f9084a68724dc38a9304a6831fa42b885c10d9a169a99fc5ef1e2d4cf68f68eef21ad4cee3f087ed20a54ce640c881b1e254cde3859252a66b24cc36486230d814cce2169326a6633c44882927ea65f220c4428f16a65b24cc31190aca6574a1c1bb8389127223848ea5109a2124752994c0af26214c9e8ff897d23e146a61bf91a8a64b07dc0ff8948a6471b8436286baa643088c91b531f926e127c03d9254a07740ec49f531d8dca24d298dc19503263c4298cc13f24594c5e1c983911e214c560419254a213442425689389f5f205c7d79313885a24e2988c031261f058c90d530d810624da985c81f10423c4a984c7eb069a24da983cedf1dc2490a982c9370fca4362981c61b0d921afa980c6270d6d4bfe216893d06ee446a97ec42d23f94bee67e8d12a5f333f46874f4199e233347a052f7994e32e297ad297192d4bce63e8c96a5e331f464852ef98ae31b28c4d18918814a2e6168c40a2a330b46235153a2a64542949cb93174d3e665c98bac9f2f4a245be4f9396ce2df2948cb6717053dfe7bf8b56a52b2c7c59a514ba2962cba94ccb1f165d4a7e94e929f19754a7694d929d19514a6e94b929b19254a5e94b929918fd4a5e7ac929718dd3d667ac929518b13d668c48f59188546268c492911f263e5c5fc5189a31230ba948d2911f324a4c5df5291a51e4a445d4528fa51a4a3c5ca528da5124a345bf5289a5124a2c5b452899efe4a245ac50f99306125c49a849321f13dfe7c38f7f16893e1e8a58f871661452e7c7914b16414bb60b2917f12654bae78c804700594ba631386e90d6d40e6312881b1e3a17f42f49038a10f3c74410868f210d3cc636c8f310fea22b44778916a5cf081409952e5840a02da971c36506394b861b2823ca5bf0d9401d52dd889608ea96dc44b02614b662788250a04b13c40a5514d89da101a7a7c4ed046d3de6276812e9f0b3e147bc51419f0a2abc8a08f4f15893e3e7c28f8f229a2ac283dd07b20494a869509024a54b41ec95252d7a5424a9296acd1b1a554b4e68c8d2aa5a3346c69452cf9a3234a2966ccf71a114b2e67b8d06a593331479f52c7993e32d2962cc9d19694b0e64f8cb2a583327465952bf98ea322a95ecc4d18c54aee6278c62a573313c63252b79f0230e279acbb31e694ad65da8f34a5672e2c5cf52b197122e7a957cb8b17414ab65af8b72a5572d845ba5157a2ae2d3a7bccaaf1f1d3e167c28f7915113e165428a9a9f3f35fc7cf4f839afa3e7a7c6cd7f1b053e566be8d82a5534aa459c4f4ba5522cda8abd2a922ae2cea7c8cf9116454aa69548f4b1f2a3e347c18f8515d54aa67c88b26a54f3e445924f9f9b023e7a810cd73204140966b19024a54b358481251a39abe468a951cd5d234541ee69c907aa54334dc83d51559a6a45528a7cd3322a93dce6988f729e7f334c79f4f7599a23dd2833cccf20ce453c66d5067a0ce339a94fcca5253b323c94dcc7b253331ac94bcc55252b30fc7acd18918553e065ff8f809f132ff47c44f8b97f63e2a8a8cbf71f2546267cb918922a22fd47ac8c04a2a345446095189983a307a79acbc51e693e765e18f9c9f372f047cd5153977a3e627cbd2931f2e454c5dd91891795) (ReplayFast.packedGroup 6 0x24ec916916503423d340d59241232e4db43ec54a38d9a46eaa59cf1d2966528c34891baa9471d948c882a9294552a6a5494b3237552e649c822f220152de38f9252a9531a0434494a9126a3c54188830b086e252470a81cb1bf60682a5ac9491e56414aa59c6cd1265529e724947d09d21374271845f08e611a423c94a6a9631b240938fe2a66f207c99b54958e3e5252a57cf410d7e1a24a56c93523e625b48fc54aba0b63dc2971c04b126152a6091922d1c0e0682a53d4a7126552263f787d4a943049c91753378e724cdaa4ac72124c145fe1a59472a94f5294a53868122fd529ea5386d1033e37f48fe54a7a3fa46ec34489350c361aec37688c50eca38046fe8e151e8245140cf8e61039a3fc4a5394951b723c8430d8e7729420adca4454a1a94252a48b281f10a8607d4a2592e30cca42ac18d54a98582528aa4ad4951292391c71f8e4104fa372414c54a79e2a38bc71c831321c61e8aa52c62323f9528e13e82e904fd394634086c923753f8e0f7819ea9430b041a5803304f93926a3e84e909ba138c22f847308d211e4209840b1c9248b40918933294248b449986cd12663f8c7238e51129239847a0861b0d753f8ea448ff31fc5528670a935f0dda1b8c8af4e158d021a2449a915f039638540d1549f9c8e39444a4549d8dda07f4a4dd43926bd3f8e499842d127222ac8dd861b201a231c46086bb0a86435c7a0936f1cc20a0472090fa9c9324cc6fd8e491fc610b449c4e498342067c7308e0721fe385ca4b893121f6392471f830b1e2a46ec30d86890d7624d437681ab0082474aa4cc8c91ff6188435c54978c363ff2a44c765235e4a044038299291224c4a47c041291d52564a48e471c7e0c2c3b28f15235e201c14c80411261524e0198f149db73c4c7ea871f0e72494aa48c135260624d27f1cdfb1e9a238434087652902235440b893b22e2050c7f189350b064c04985547da8fa104c49986cd085a24e445591bb1e7a24cc36689390106231c34488c5118224d4a488f4d028624ec30d86bb0dd61b7ca4591e3248249243228edb291a512aa48c689126a232446088c70d2213a4366847308d211e49168ff3032e435c8fc91f30dda25b435d893126a23b7440387d2a91f38bc78a548d8a6e407aa45d36d0b4e47848675489a1c646baa3ecf3d28fa24cc04194878a823faaa42c6e32601520648188ff2901520e40b88ff11a94c0e3719302a90324eca2c8934a8fb117c239846908f20bac17782831baa38e478a947fa8fe1a0434489350246073409a81a5245a18a47a0947ca8ff24cc36691baa8fb43fc35d4deb9eb637ac8e8547b91fe405c46a5479927e4e7c3b291d6a8ef24048ee5475a54e4aa45a68b4b27de4a52883c5c1220d51ce117842d04f551c60cf8e0d034551be1148282a8db03e407d8948a8d7048c09b922ca8d324cc21689390be222ac8f25467915647ea82ec93f09324172a32c939085a45aa80ec93f120240727a0c6ed0dc647ca9dfc49f24a94a169859336a7bb24dc9ee9238a7174e2c94293bea71724e49428d1725aa50949c553a1a50a4e82964d28527154a8694292a0a5074a0c96453f7a7ee4a0c7a04f73a50a3dca833d28320cd4a9e7a892a6a2a74e4c8a94f8ba7263e2a947cf511eee4a3c5d64f89a7263e2295bd393256d3d2e7a88f4a9f233d447c852a99ea24aa294bcf7727263d4494b8c90a3133ddc7a8939323113e5e7a88f771f2d4a367a88f7725194a6e7bb93931ea24a6a7accf771ea24e4c7ac8c6ca2973ddc7a8914aa8c73ddc7a8928f174d3dfe7a88f771efd3e1e7a88f771f0d3e3e7a88f771f1d3e167a88f771f094a267a88f7725122e0a956d3f325594aae9f992aaa5eb3d449c98f7725e94b5e94292d6a0f74a1483d52a5a50a4a928aad28522a9453e942914ea59b4fdc96652cba7ee4b2a7bad2831ee93cfe9418cc71e7d51869fb8cf2a8bf4fdc67a545d8ffa4782a2dc4c308760d7c10084e7238551660a1922ca8af24eca2ac14523e5514e84f8b9aa89324cc89a853d0cd25122a28d41524462522a27c7f923c1513691c89c72469512e4999257289326e48865447927a110c0b1907ca7bf1fa49ef54458dda1b8c49a818b1f61510e5c681e9171d510612587a6a87f0aa40198280a87b24dc04184ab245550ee49f868912064772a1cc689126950de2be87a0a86b2afc2e48abca8673fcc2f881a6a863043c08690faa15f1a2485786e5137e1adaa17c6e90cc550b640b932f23d950ae78b871920ed455e98591571e2550a63d894279d621e8aa12cd251a4e432c6868d10a8471c4c78b5421926614dc36b91e4a83f34749f38d1ea83b347468f889911363f32a0dcf771ea23e1c8d690a0a8331fa43ea541784fa505615282a71291504e0e781cd221e50467d08243053d503e7b382fb1e7a4362a06c083010a4362a05c73b28131f943ea54078a8a14cc7a35405a73e131aa01d19d18bd50069fb928319f624e461e8c33188a31846398c85193232bc6608f7519ea340c9fe8cff19e6419c65e8cab192a320463893ffa33a316a9fed2851a2e450496a92a5229e4fee81093f9a54641549fa50c5910e0fdc49d4efb9df643128abc93911be1c3486b53f39ea22c649f99156a7ef24f4676928719dd3d465708ff315c54a16942893c9eef24cc7bb85431ea14fd66c28f9ea7e7)))) (q (q (ReplayFast.packedGroup 6 0x3c74a768ffb294e117c23b94eb2922049c49c94c50e2a3e84a704f67926639448618f672922468491691711e9a24eca3dd48128f6492438f901ea343380420990ef12ba3e8413f4f679e3a3fec70389331ca21f94858901f11aa52042098623245e1ae438a940d1fc5381e49b922512ce48a2877d22d082610641418dd521de3c5449a8e2d29824982a48c45f08e611a423c94d52922235470386c902461ae4311922ca9633c74a768ffb1c82117c239846908f252c4a6a88d51ece381aa58c93309d23c74a768ffb1c8246bc9b787d926125314216822b1e2a00cc86d4f679ca224ca703cf37024624d486189011c0e384c904841924595356340868929a9390678e84e929da3feca5384dd09c6117c23c8477118253347208f6725021fa43ec4f67926653347b38f1d1ff652c447288df1272049c0418fe3237552c647288df1272049c86188d911ba4d7c8dd861b23021b8c37586df296224c449a8f3d1e6e07440e591a10fb244a477a894b1e5a51b44a494d10692488a720c45f08ee529ca6688df1272049c7a154d19c660acc78a51a18396074498487e51f923cb4216894923420afca6854eda9da23047408e7d215a24caa66c9370696020c91350ada6a242b2a76d4ed0d02533449954ed9d0239f4a7694a709d21374271845f08e611e423b8689118a232449a8e412966020c7308932a9671a2449a8f37126e502c7d094e1218652cc0a19459087a104c499948f0fb24c2413e828329a200cc7b394d71f423c541219207053e38dc19682830fd61f62720c9331d0239f49a886cd0a6e1aec72087e924da1f642d18eb70b623cf449892810d9a36cca778127033e068470b81f103a2537ca0a81f30832537482d94131ee20914a6154ef92725314a2587131d4a199478b4e41926e5394912936f1c8153b649993510d9a1ae2a75c93706964892a66ce811cfa5332a74c6e52309539e0259058a9cb24dc1a6898b0b46021c91454e3a6121f52730c34b0612489c7b38e41845e5316a628938a91f4a044039413126152ce49d94c30e4653743f487d8a9bb537c20c90e2a98724ec92589bb2491529e27494a7126e1d6ca6194dd203e502c4608689118e52cc26e84e308e611a423c94191d36523c6fe8dfb024e3fcc0918e151272493c8f68fa10d763d9c9a386ed050647f48f9915f1c8210dc730548f89d2529c49b875b0fd21f6494094dd0d1224d446288c7296611cc23c94df1c02106449990a9298e24c47d0948f21c553860938ff31272493c8f68f67268e45eaa6fd22d28b23d3409a893b248249247d088b30e46438aa6ec9330d9a46eaa6dc9330d9a46eaa6cc04120d5535e49c88df102e5312a6acf37126939867308948a97b3e8413f4e158d9a24caa59d4a7126e1d6c22f847308f252cc45f88c71c2a049c49c94bd294e1fa449b54bd905252f270ac9370eb624cc70a84130c461ae472886d1033e3cf43d992352472513498488291ece440270ac933126e1d6c91691711276275449c842d126e48bc9078e351ece382444b88951e2a3c8478b87c927b9534e36585750b4552ce49994a7126e1fa423c847309d252cc6fd8e0122e224ec7a694c3294e24dc3ad845f0fb24a04a6986910d1223149a88935026a3e84a678e150d9a1aeaa69c6cd23753cae79e92349df74f9ca64cf211e2953469a58033234152466fd8e072922430a70ac8c10d661ba436f893100823c5471a8f4310fe220470a883923c23f32a67c93b05320a7422287232485523ea478298a967529c49b875b09ba138c22f847308d211e4a5994cf245a104c47f94d1294e1fa449b54d1a9a213a4a5389370eb61f6494087d508e611e491681610c46106420994c30d12230480f94c728163a647d094c9053238bc78a8dc9008209fc4988f670dd2525c40590931f761b3c3328efaa9a323549af88df11ba1bb43718f411272483ca68915f1cc20fec7958948a9a323549af88df11b21bac36f920f111a252aa67d4b3298613a4a5388ff126e1d6c0938ff312721ecc46f88d50d22407c9a887e90faa424c74b88390d9a4792a66c6c926a21ae2a64d0e30fb1532e34088e511a952ce22f847308d211e449d94b31276529c49b875b08e611a423c94cb1ece1c54a64922d0826106493092091c5e0fdc78a8f211baa4f9c98487c90ae2437aa65c93711be1d6ca5e87e9126d52ce49c83e72412106420581272965532649d84e9294e24dc3ad847308d2048c21e92611c5e1fa43ec9281221e464aa5ec9370f66424aa61d4a7298652f2a63c93508d211e40e690b723e5531692789b923c5530e49b870d1c2b24dc46f875b1c295306344890111a9385649b87b327b9526e21e92fd23fa4d1c49990d71fe645c6916945922e2526aa5ed4a7126e117ca5e8939024e3852a5fc03321b552f6a5389370eb624cc36691bb0fd223043d990929c2b3d9c7a14f3782460734861509980824262a5dc61b1265528e093819ea96748b41de920e9c933c8478b54a9926e1c3446f9092a8fb38d471c917aa94f529c20c947d09ba138c22f847308d211e4a5494a708321114724947d09d21374271845f08e611a423c87652966374401a8dc912661b34a5188c70d021a244628935086e10f449d861b216e42a435d89310dd61b7ca5d8dfb024e3fcc79b8e1523e624e48f2863f1cc2229ca5a9240a977) (ReplayFast.packedGroup 6 0x451c98487e924560c646fc81a30dba41b42c28def29f554666e18f10a9f747e41e594a52a0d509649c8cf919fe345c96a92d720424fd482a92a3284a453a88fc47508ba447c499893529f6186ca8a511f9266117423a911f1b7a36d423390d1034a1b7430d9506aa2f23b48f05515a1fe544e35d89c50d714e5664c93951ee9544681490751275543e99c870724a5543662982b518a1542e97b93f6aa13186c37186bea7f3340468b93fd25aa33e496b92fb2042349c8a793f8aa0f1aec35c86ed138a47daa82d48921671cec859550399f633faa80ce39223a3c52a7fc93b07ca04f479c54fd9c723c52a7dc19f1be60692a7cc93516ee466ca7bcb81172d53d6692914ea9e7517c7ba8cc1195e3264642940318e54f7e9ef8936a7473edc9d150d1839a4342a4cd415293153c693481cf1269537e162849f091938c69308e312411513e49c85ed21ad522e33285f50cc1486649f84bf031649aa808cd6f1f9635b280dd01b126941de3b187671e2553be164822327ad3986018827aa38303e407d91c11f6d52d67008dc502cd4f1621593c4a30f2e748c38b77170142c63f2875b281642c478954b19276205c9979240a9371d9440391aea08f411c4984ef591fe440aa76d2810eca46baa04c75b2811538630e8f478a6e3d1aa09c7ef0a821692a66c75b29271fa43ea508983de3ff2897cd1d1a3e44bc84450138496404a9bcc27f131609f2986cf3d290e1f949865347885a436a8bcd3090fd245e449b4f1d814e02a47884e4987ce100449d8f15112a3922a53d3090fb1536ea2f8d029c2b42c43ea873b203d51fea3f8e1509d2536ca538f1d09ba138c22f847308f21a4446386810d12231446088c929aa4644861893503a2072c7d0934726f2526449989310d9a525a9bccfa10506436c9bc9492a8ff46ec3668932a68f0354068819ea93310a487d946d06920d649114e15a9b6529c78e845f08ee38544999499085a24e47f9934728fe533434888c721ae4dbc703941322ad533670a91baa933536ca53845f08ee5264a6688df29c1526678e8e15293253b422f84731dea38548dd84e91e3a3854a4c94db29da117c23c8691118e1a24a6a91911f42526c9b7917aa937049c7f98e151bf637f486b88a7293551fe46f94cca9c3049c49c54dba9da529c274845f08e611dca6d94e10d1223044648ef528fe37f46fd8e151fe624cca5888391156229ca4d54b19266049c70a90d7282652c2a3fc47308be13a4a76847708f211a4a5394e1118223243408f1d0d22464477a8689126a2314a6d947f296a11dc23c846908e613a4a53845f29da536ca7088c5118223249bc8689126a3bd478a8f211cc23a3ca778f3d26de3ae42b894b327b953bea7794590286106449986cd292e42dc49891f3291e41dc7d08041202153be344893526f23c547908e61127621fc44094ef243218a449986cd0d761bac36f936d29161f644538fcca4333c743489191245a47f47a68fa11d1e4de478a8f2126de102c90c87e91f861e4a90cc937131648643668932a433436c01a8dc90b56533c7588ebb25021e8aa5acfa1296a3e8479e9229033e1fa42b890ff0fb253449408f211e2a43bc90c824312762014a2786292891513e9168f4d299e0a4c8fe9347289e4d5c49954b5a96a104c499828304fe1b34a6f54b59e3a1a448c88fa10d1224d491694591e9a24ec44394ef050609fc98487d92502533c6e48f1524320a4c8fe549b926a1374271847308d211e4a4d91fd127610dc85b861b23e6457c35d81d10dd61b7ca5a54138c42537629b91e4a9bf150c98485a2a9df4d1c49986cd0c361aec37586df29154de69b78e2b045238cc49b93dd0fd21f648718445083210f43ca9379245939869f3932f127651640a18419241152ce4c59226a9a34f9c997893b02863ce277ac939024e10b47a19465241e4dbc115893727ba0f9c2018f150fd23bcc49d8f2121b2225c894c5711e2d5386a7091baa343110c97e54e18d9a24caa48c93b087e4982a3dc93b087e4822877c3f5110e24eaa76d4ed29b7231ca6d4f67a3a225c48e954e59fe21e729a6c161269953ae98487e5244d45c67f887a0a9033fcc8ed54c79f4a0a72720c445087a24ec47f924aa9db529c274845f08e611e423b94ed1c824dbca6394b1290139067208f1d29da3feca53845f08e611a423c847722e224cc70a8dfb29d623049af86b90dda049c49c88df11b6235c7f991ef114218aca7292271e7a065c2d185ab23e61f8c76c86e7129553ae09394c4a2e324cc3669497126245c470084190c46536ca578689118a407c85b8935228a3fc4a4a94eb0f3945c636691711ece24ec9168f4d24921c7c80f91baa963385478e8ffb26de049c49c94b10e1a43baa58d22526121f5476e90efa03e46eaa40d481126648b47a686cd22e224ec924871f203e46eaa63cf1d09d253b47fd84dd09c611cc23484791c0237f420c94db12661a4434488c51182407c85b94c7232224d48f990ef26121f64a4a948f29853d9e46291ba9c8339047b394b126de24cc09394c4a9633d9ca588e4129da24cc22f847308d211e4a3d8e010832188c72890c329221a24462901f29d624d2a48c6cd0d7151ee78e922d22e23d34a3d893aa9d75254a4794c29ecf390478e84e929da3feca5384dd09c6117c239846908f211dc7b389331c82)) (q (ReplayFast.packedGroup 6 0x24e2aefd4c111be10b449c55dd92764234344932cabb73e8481e55d983a2072c4a455d79e4a3e82aeac08d2a41432649a81fd219154966d98dad2a494326025936b21aa4322ae9c57924f9574649a81cd2b9f04f4a5655cb926a01f497b95cb0d0243faae6c29f12c20a6aae5c935011a073ca2286b6ab9336cc6d68f852a4a2aaaae3c44900960a5aae1d5c3127557168688f54ab8711247f055c18ba2175c83a55bf92620d74023921b01923d6a954cbb92ac22eda966d2cd255256f459952a9a5522d2aadecb3d167e25fc59555bb9a3a392468f55b9927217c438a95b7a3b656d64ea90d6ab6715d436585a2ab6315c47e255af9d4a3c5aad6d11711be489aad5c61b211156a6ab2907c9c2f067c70b81a0a8b3061c1c69458ab4f26040ce55a5888a10f492055a3866e0d1419d8948ab4318a484a559f8dc618a435b559d9c5638bc910559b9c7a38dc91054eb8fca4c24a758e3524a9418633d86810d0624d449f84bf058a13a48305599885a089413d4fe1927612fc7f055978e764e0aacac93f1f524dfa9c8c38927214006800893eab27012c1ae8296ab2315b48e5558f8f3a273c3cf558d9e2a4344040951f9be2411ca8f9268ab170cf41178dd4ab1332146928c991a2a32bca9d94daab0f24dc3f59234a9273d4ca4955858ed63f6aac1d51b2b03466465550238f6a408aabfc9330cca17b48f3557d8a9e0134498557b8e264f72abccfc31e2e1c743d35577a65e17e492455758a9a0a62ab9c3411291508e49c88df265e50b4a6b85ed284555c66909154aadf24dc910896b24494abe37286b6a5674acc9578b8d171e2e145bc898716ed55b63f2875b0fb93e2e2d28eb70b453bfe86b8eff23dd517e88b88df2431505e87d9416a5074a0ca2f4f3f9e7e517a965cf3f25953e6e7cd8f8a9e973d2c5a552cda5522d32a2fd45f259955aea2f8d049f03419c6538cbea53f4fdc9c98f771ea24a7a7c4cf8927263e0461d55699f1230daa30cf891869419e83394609eeb330c7ba55678a8618eaab2c4451279558e48684c51269558636e8932a99f3fe4a67555f927621e443a88b30e460a5a98bcdb1262d54967e39524aa1f1c6ca8753a39b7a4e8a942ce85250950b6a168938a80b50142645157a2ae24e29ecc2c327b1532e3ad94caa343468449e5315926e12ac98a54b582e252d2a3cc4bf28f1515e481893511fe4e7ca2b53f18c3a4fc29bac42d26e9557697e893ca6674ccc49e517d927612fc8be555ba22e12c2a77c39129dd4cde3b893369c93100c724534d871a4d32a26d44d126d4bfe97f893c9edf4dbc7b75295a54e4a52aacc7e90fb1555e498808d234d555647f91d8a67b24e446f933caaa723948eb55519206475a727ce4f1291553e1c5954d871a3c42aa5c68123a9552649f90e5239d551e8729236aa8b237c49f55438dc61a249b25541927a54fe21691feaa7b0e2c9eb553b99823dd2a9cc4c523b14c5e98b93d6aa6f15042a1827aaa6b1d4c49f55339276220c38e9248aa635054141552f870a0e1c788552d86ba0cda7d1c7e91f4554ae94192caa28f451c4995529a19624ea9fcd3f9233224daa93c8070fb154963b48fa9126e201ca91c7e90fb1548649891a712c241c2a8fcde91bda068a8a3c47508ce186c8a386cd27e95476655951ba8c232f483353f59b7a36d435d86b90dda2714869808d126951d63669512a28f26543b4861b163224c48a389310dca1b3435d514796f22e8c40387d9228e51d449b50ff9bea43fa7abd1bf0d6d51d63f487d8a6d736f46da893521a202349b554439132347aa4fc1030b9224c2731d36b1269411e6fa8df9034553ee7128f109be337c46fb81a2a9e7169c4d485a8a78719a49e151939b7a36d48689269011a464a8dfc6870d0a3c4a8a3cd2f08ea11744ca9147237e53cca7d87e9152a4fe43b491af18524c2465b84771ab6119c8238a95132a1da48d791472612117423a8df9062a0b6c0d18e6303d6034c140827b127a138ca4f5047a45608bc3f4914718f216742d08dbd1b6a35b45a8904719f232345b192ad28864ac48df8f35256e3e445418c6928ea1b9430d86baa8eb2aac7c29475252a3d5c5ae8b5b16de2dac5c2918717022ebc5cb8f9d17563e247cd8c351f1630c462592b920d24b0494192cb27e9411e49a90d125ee49a47f89046a1ff37e46f781a321fe541a768ced11e2d53ee54a8df7019a068a9faccf9187a500c8ce8c4518e6316c6428c71193232046578c95198232ac7ba8cbd28be419c681946128494bde6de8dbb1b6a4bdaa79d11f27f253cc3f48c78a5ef43449d154f19fe21614a7853f999420c64651511f957e2af40819435126153ce64689950ed246bc6148f911506510c5b18c6908ea2d4465b8f8f28ea4a547ab8b5d16b62dbc5b58b85230e2e045d78b971f3a2eac7c48f9b186a3e2c6188c4b29e630f44ca8cb70ed246bc23a911f08ce11dc6ad845d08e24674614944316c62d447c88a831f1e4a547ab8b5b16d62e045cb8bab1f363e2c6188c45191a31a4a3a8b5d16de2e148c38baf1f3a3e2461a92ad25623cd495b8c4b257241a49609283259a35b462d8c71190232546558cbd20ce518468293f927ee4bdc97892ef2516454c9498f9328362aaca12822f27fa33fc67d83a70756347496892d720424fd482a92a3229e349468a8d0b1a1a) (q (ReplayFast.packedGroup 6 0xb243b495dd126e1fa4a5888df2af655947da90c92afa24f4232847f08ee38a4ad88445116222bc8f88433085a24dc46f8fbb1e8a17b47f995e52892558476a86db033e45a479555b185921da449b88df2af61fa4abe95dd226656c416489371b6636b47e387691e3e237c92586cd26b2506296fc93b272210cc7a285ed22521b34a245129a25224daab2c6652b6324dc33495b127854d6674b944aa96352c4864957d2bba24f423284771b6636b47e38769059224dc7108e291e3e24e47a1842d25fe3fcc49991f126b224ecab2913325be236446e88c12bc63ef493e847726b224cc3669134a4fb56ac7dd865f0dda180449a8fc311fe1fa4237847f0ed244b43d0871d1e2e1b347c5927d2b954b7e71484772bba24f449c842d26b2388449990c92afa4bfc49d91f12aca44cc14884651e863fcc6d99541059224dc6d68fc729621fa43b48f1f02ce42a4366816d126253348dd92df0082568480f827f1d2e3da2ad5c6670cd63f32ae5c5371e253ed616489370fd24324abe95dd127a11bc232847f08ee1da47108e291f6a572c16489370ed238a423b846f08fe3ed43f48575246a1ec47d695ab127a4e4484a84331266188c95555ab927623fc40b94caab9724e47a1842d25fe47c49ac893b2aca24cc7f989370aea1b5c89991351f894aae9e185f11e8952c64998e51187a4674864957d2962343423b893b25fe38a4712846f127a4fb47a69391086610f490590951266188c95595f32bba119423f8db31b5a3f1c3b482c92b9624dc49c88df100e1ba4a1795ab0fb2199c334866b20163cf483c87811d16067aae5c9312b9a3e84acf95ca9d174f9ca404efba1de3bea805c9371f86201c46f8fc524721f9c3ef871320164ecc78b52ababba24cc8d682c9126e24e446f8b1919f24ee42f6957f113e19948ed86630e2a30a495586c912654aae5b186e3255552c6864957d2bba24f423b82c9126e38a4a588e8b1d1e54948f893592aca44cc49954b1a19224f423284771b6636b47e38769059224dc7108e291266186ca5888df11b2237449c8f43085a3fcc8f8829122f646bc40287ff28121d043a191eb22b2199c4a554b1859236cc6d68fc70ed224cc30d8e212962432423b8e2923e20a448bd89370fca24f4232847f272255948708f431fe65684a045525886610b4a118932ab4324cc49b87410e7e1d0c84991eb0cd23f0aa58c93d085a24e4865881719f210cca588b631266186c8d68b192b4223fc8ce8c3d08ca11fc3b482c9126e3894a92866928463c8c7d095df2aca10f468590e11852530495555dfab9a438caef5525902e24cc30d95a111fe4324abe95dd1b6636b47e38769059224dc7108f1f1f76492c46a952528161acc7d0944b006e3a5ca718280a5574aa4aee8b2b1e9611fc5a88b5d25563e445998b4716b62dc49598b6b170e461c95a8d2f08ee36cc6d68fc70ed231a480882c9126e46646468c77196e24d45bc909f17022e5c5d88f9d1f124af483492c12a564b3ca308c4918be31cc6428c99195e54eca6d8d151a4a453c83d9021275641548d18f731a42344467f951b195632546408c7118b631146188f9b1f323e4c8508a832b924a62a58c9330c364324aee846f08ca11fc23b87690592388471494b1126624dc7da88ff2afa24f48f8939122b65594148917b0fca43848378f430cd2066432f8f4d2bd552c649b88ff127a10b449c88172995456eabe91f126b25594371915aab4324f4237846508fe1da416489371c4238a4af4881711be3c9447f94cb298224d40e690c31c0a57aaafac9330cd214cca2550c9a192577449e846f08ca11fc3b482c91c4238947148f1f2bea4a0414e82970556559421e95a112761ffc40289370fd224f4a588933126e1fa4792893d086610b449c88df2bca48cc92554b1a962579c7a155f5859224dc6d98dad1f8e1fa43b487d8abe724ec9f6843d1c12482aaf8c0c9019609eaaf7c43d07b957b67e195790afa3f62af5d1f3295a47e437689311fe2201c8e693b4abd324e47a1842d2bcf383c90b54b1926624ec47f8f25126e237c40b94b11276558436b86db0daa51c48298f3d2bce530aa58d4492b6252c2af3c79521bd579649b893911be56c4a1155a18c3624ca919c6690a7a3a3479285472466197c8838f4d0c0224c4a5681cd1269432671290c91f42568414e55e38fd21f62ad0d2811b6636b47e38769059224dc3f487d8a1c324cc49b87e5127623fc46f88171152438438a8f3d21261ec47e195a10a7e47ac88685f11fe63f8aaf0c4770ed20b2449b8e291e3e550449c88df2495577e9da8930a497407ca4153af926e3f142b89578a25344a47e250c9a19224e423b8e29127a10b49ac95251265567e344959ea1ff43fc97bc07d25ed55ee49b87ad2af552c6a58932f0bee4ebc92555a18cd24f0c997871d24954fb69f6893aa1933c7c864901f0c4e549449950c99b6636b47e3876908ee0b2449b88df219224d449e846508fe3894a41893b087a568414b893325021f64aef95610d71577e7289148aa4b11bc23f95250d9a4fd449850c98d12520c49d959f2129577623b82c9126e38a4aee893d08ee38a49938e251b6636b47e382c9126e1da423f846f085a24e446f95c3102e53047d19281100e432449855dd926a577449a8477264e24f43b495df08ee4c9c49e8817085a) (ReplayFast.packedGroup 6 0x5a967e1857121bd5a8e8638f12ad433aa47895571a9b655c2b4fd15527f55a7686891f8a75741ec8d193aa9f6b1d4c7da53ff987a30cc62293fead3720348ef569983964482ab8cd1519fe3494688957127f549d62b69274ac7f24e4389963ead2f55ec8945695aac24fd2b49d39f097e476294ec54b1e2559765c6965d171d3d4604691209eef201c3ee537f927e0b149bf567f827a4812b2fd26d2c5e597cb3f85a6a7a712dc9e95687805e5a1a9c9d18925dd3eb688b8faca7ef2234449894aa0cf176c78b53df8e1a4f7aafbcabd223e57dc78a53aba04241549d54e4f8b0a2424ac74e299276342c6888e28a5474a8c82a4e4384f609fc7218e4eacb724fc24784b724cd572e247849512914e863a788072ab14e2e88b88df245d599eb33956b27164e84ae55665acca596c5419066a53f5994541965b253d4aa6b328a832cb64aa49fb93931eee3d4494e8cb89e6b5994b338f34a84b599ca1253fdacce4ff2a00d6672cca5002a0dd65b1506506a964d66725914bbeb3292eea51f2a0cb2d928ea57f599495f5069acca41a294bd6651506596c9549296a3132a0cb2d91889f2f2a0cb2d8f96a51b2a0cb2d928ca5375994b2d8a8325524a6a8a5ca832295518e541965b28c53dfe541965b1efd3e1e5418f869f0b2a0c7c250a1acb64282944d65b15064a22956d65b25594fceb2d93f316be2dd297ad6652cb62a0c95492f4a043599c8105055acce4152b48d66518e15a3eb2d8b5cad1b596c5ad568bacca31cab44c2831baa38ec8685687807a486a931c93f24c626148e75685927617dc442904aaa6355cca985683acae46eab40c08d23a559fe9ea827aacfb07e407f95569c9b04d49165213a4263934b3dd22f1cb6484a7acd65b2cca2a0c61e8f58a7f7599c95293faacf3427c5bb5677a1de3c8c9f34ebd9d7a3b0486b5373ac0e4dcab3acb9916c63e4a955d2ab2ce7237c04189369f333e647cd5671927e2384aa5566f824e402ab36ce3d1c263c52b35c7152c0159a62a58662accf599c49d8d6d121635bab33cd6d2ac635bab32cc670ed231a2b31cb87230d598649890e71bd60d5c1af9388a213126449f9117221227648eb565f8b4e26ac2d5565d83d2079478a5235926e1d3c3f49234acb72d44b2b8b52a8a724d45bc8b8528a5596649f8499058a473ab2bc68b031a24d2b2ac93f09d20b1482e5609927e58249325653a42e25dc9095651a1a2467ab27cdd71e2956266559588ac9b10dcaec564b8dd21aeab24c6e91261591eab086ba9dd318fc3228ee8ac8b3f8c35d56438fa21f348495623a9b63452b19ceef1dce58cc49b874f27b958ce49e9633127e24ecb11871d2985588e7488e8d265e225449c842d2c455906b17827a9cc30d2c730563f9272220c8f1563d8696589ab1dc939045e3d0ab19c93b2c6624e4441871d298558ceb19842d127958e63f48792ac6f4a4c8a956359dce24ec38e94c30f4e1ffc8525633927658cc38e94c2a68f3c540199346ac671d948ec893b1d223a3499788952c6658b41be893cac671d947738eef27b958c60179378ac5b24e4117962cac5f150c499562d8932485ab15d415129210dc14f5629845e0a0ab13c03305095896978950a9de324e444194c49dcb3b9477894c2ac471264117837d242d58865c681db171d3bce5b1909f16d653da773cee71de6530ab0fc7a113a61e7ab0ec93d06fa13a499952539e2641dc929561b88860a5ab0cc7a11fe24742b0bc12724fd58562218296ac2743448904f8f95063e3aad0cb6d17025682777cee31dde530ab08d4611891583e24c837d20ba2614931560da8da41aa7d3c4331f4d582e37588b123bd58264cd9114ac0f19f433f8f12ac0b3e840f09414ac0704a40d04f8f9f1e3e14a1a8aaaac0324dc3f29092a38b1b3435d53f18e764fc29b0d46d26c24712825d04b13964902affc16102c63f1aafec5ed225557ee49f8389243157e608282bf244557de6e88dd904fd459e49c822b22ce25dc90b5573867255ca919c6cb237557ae34091baa0df3e6c5cb8baaab13546c67f4f9d8fd23e726fad2551bea48927cec5750f25419e95490671ea24e4c7bb929d197d3e6e9548f9aa53f4aa494f4f35a5524acc5c38f3517364adc5d792bd1f3a41a4a3092c1189254ac62f92cf18e656249645153a552454a8add2a91f394ad695492b4ab934aa479a5189a55246227acd2a91eb140463f787dca9c7445c8ec55dfa35210b421250e18166011490d5409927a0e248fe50b58e7642d26f2cde11bca4512a92c7f70a82168a83fc44320fd3a2e6259402a0f324fc3b291dc9cab24e409483e5241d4ea65cd918723364ea272bce571caa483a805c4ab033d4aae88b88e1033d43be87790c51e294a1e943893c9ed33f2c25f924c9e5710cc216912aa497492c4ea8f2aab43427c5cb55cb99f233fa93ec61b12653ef6219842d23b53bee8628efa9da33a8c76891e6abc7125c91f524b8efa1dec8ed4f2b8efa1dec86b4ed59276490c4ea924ca60719ec98155e59a160efc68655b18f623abc3d14e299a42348c8658cfb25f1432669095bb9a3a347c44b95ba9e7731446298f3b27993ed646f9482abbb495c96fc9ad23cd559636286cf12955786aec8f54a96324cc23b94b10c46187484a95e1127552c61648769126e1fa4a5888df2af6559449e847725be))))) (q (q (q (ReplayFast.packedGroup 6 0x43947e39790a4ef065493b53858f624e12bd9c4972f6540de47f8fcb206d5f3e8d9952caf8f325465797c6aecb15c4bb2574191be5d02be6c5710f621e4a72ece471cb95f2e38694b6af8f4b2c65597c69f07445c46f91ce9f2b3e547c157c98d021b2c8dd57c79eea5bd2a7cd4f92e0d5f16acb8fc2af874dfc4ce9036af8326748e757bf9f0a4a62bdecc492f77317cb4757b9991a4bc2bdbcfc71f9d40de1629036accf32bc64a92cb19563dd47c09666af6b127c04181a2af67124ca3656dd896a5b72b7bcc9b25e65bdaba2ccab2e8a3492bd8cd011a22349c8a7907b20423e7cb8a8f731a42348c8148cf925f15ebe2b69504ab074bccac15741902e5302900c04124014a465b18b6b25225d02bd6cc9b195d4fa69f4972ca4330de424d9218a8c72d8c94696372cf2518abd5c1952f315ea624f9218ac031f94b0089b324755e9e0468f66af4b55f47ad57a38f621e92bd0d5d9057e5c9abcfc9352366050ca565605ac0a077ca0a579d9b7a5e6e04690d2af3324d40fe8fc0af2f3a3c7449128a57f3e847fc56fdaad6509468a90291a4a4b54b7e4f89859a4f5aadfc0af2b7d543e7408e852a1d4ad695a8f88ab9357247c452b7a56a4ada7c6d5c9256d40868108f8c9f2b40847ca568bad164afa8a9d68b190d5a3eb458c849e973d2cb4752cda59a5a3a8adcbb122b55a365a4968ca93310c4a4c576baed624fab77d6ef12655b7eb6f893eac1f583c49f52e3a502201c9718298a497492c49c5391a72224f298bcdad262d53b61ae94eca74736ec9d152859d024a12a6ad65729a95016a02893eaceb55840f85737ae6e342ab72c0a92dc94d7639d935ca097412c49d55679fe6559a9ecc37b27b14d16342881b0bfe4d127b5cff31ed55d56baa9674acdb37e4b364f979f2e454abcad52f2ed55bb6498946d2dda252280dc9350d0e160c371901aa9b324c407b94d8adef32bc65596f6af27023c78853838a8e4e0abc8c07724ed5e3e0238fc6a72b32349ca53f7a7ee347abc6c041020e3d6aa74c9350b0a53a2bc5c49b239d5e266578c8d19315e1e1209236af0b3edc7ad5783811e4742876c07b21d95c0e0449702af031fe4a8b5463a8c6454abbfd49f1f415df674c8f12ae3b5c7468e577b911a347abbcc5b10dde16bcb40d1691fb15c06a958caf2e01527e498949f2d015dde371867b0d8537b68a28ded23e55b3648396ccab432e5c7cc567dacfa24c2baad7552b415dd67e1932f0ae21e4ab93d72721a15dce6468c94aebf3f0c997975f1e2d5dc680f8fb4aedf3c5c79390d09f371c1491d528fa51e3e6abb6cdeb1f415dae24c8fa924c55da624d952f239d5d9e7d08f1504820a72b7acd0b127624e467c90cb2de94e36967938cad371bccb4d57658f6248ea949d0a125215b5e74796d69f3b23c47ce4f979f2e427c94957638a9619629d5d14f1ee64eaa8d1d14f23455d867d08280aebf1c743899244ad233174b48575d8dca5cd2badc6e30d6d5d660fc9388aeab5d545cb4e5d9cba2522b85cfa105094ef69de970aa0ab2afc0838abca34741ec7b9902123463e3482a8f9eaeaf445c24c90d8adf72af408496faaeab466c5bc5749ae92454a89dcd1d1a3e41d4201840122754cfe99f912aaea707f48e852178802485aba8d53b29b64ff2ba7c6e50d6d5d36ab58d14ae9758bc2d15749ae2e4a4aba3cc29187a4674b6d57459a2a3dd4a6d56abad56168a724c8971c915d0e622972cae8359d484f8b96ae7f11e422f819eae7b3c9478a515f926a07dc8af573b975e456ab9ccd1d21de347ab9bcd0d2bca0f24b2957358cf61b2c35e57338dc646fc35b5731968e5a32b97c2a328dd5cb662d9690ae5701f47d0572981060c22b93c2bb2bb15c9694c90a0ae47063c0c88f10a4eb1a1c93a57219d761e4ab8fc98123e95c76b798d1eae3742845b65719908e211486c5717a1423e4ab8ad1a320a95c4e6198c44ae233e4cb1b570faa3630c46558c45192a5c3662d970bad2232029ffd3ff2d2159d65b69674adff536c6ad96feaceb2ddca7c8b812ce95c2664a951cae0f2eac7cd5705a1422db45c0570380ea4872b80d53b259e536cb7fcd151a4a5bf68a793faadf7042c4a45573aae6505414056f9a77a5a42b7bd2cb1eea5bd696794db271b4e3496456f38802100c78a56f19a3a59dc68f56ef8cca17b48f55311808a02a498856ed83f63d6ab75c57b1fb15ba6a369520adcf1b8c49a56e580624baab71c03124355b860f6834f2bc5565e2a39596a94324e424d94a0a5df23bc475894a9e931ba48c089c30d7541968328f48a31346248ce92eea47f0d1491f56df896e5b762499266adb74a2c97756d98e1252dab6bce891f8615ec83656d5868609ea7b3cf671261552e49f88e52a955b4e3768658ada33edc83556cf927e0b14b0756bd92761c74b5e56cd8dd6477ab65c6892a115b260468f14ad8f23d48ec522d824e48b2b62cee927855b0e29e85c324d95a260e881cb2ae65a22b60cff323cd594eb298938ad7f3d8c78b85491d853d460e78f50ad7b225492656bb8e3a426ab5cd60724655ade49986650bd6495ab5ad10724d950de3d89436ab231a1cac856b391f2252ab58c93b0bee225c82556af926619a429e910cad5b225492256ab9d42169a9decc3d185246749de56a98fd2168aac8c5832b215a9e99295d92241) (ReplayFast.packedGroup 6 0x4dbc22184e9059e57fca33983509d224e422192752bfe519c16782e30ebe38849d7927509d257fc84a53af9276601c94390e5243a012494093aeb06b24d40c59835250e0e2423590e51276012480c9281275d60d62749806a03358547e18049126a24e47ec8ff10af6398c78b975f039a073c79382ab1e2a4fac1949058ac2b24e42f6888523dd4ebec0993af2c296056c0a8f70a75f3dc47b798159e9e093a93ad27509d24e8293ad3a130561fa449c86cd2d86600c9b784430e9e201c93a893503163f4449d917d302a4a1ca6288e911da44647e593b50bda47bc45488ab28ce22840b1862321ca4ebc37086ef2ef260bc8b4926d29e648c483685431e7a0aac7f8827d064e43329d7c6cd0d75605649c936f301a4134c0e8f831f9660549d75275900e1d3c3f489390d9a5b0c9b786e50b0a49d480c893926de0e24c06904d306a3f2c25f981d1f0660c4b4b5019927645f47ec934512123f0c7ed85ed1e2614dc80c877d24965314943980cb06b60cc311907cb06360c449c5833acae1b02957d1bf255d4fa61438c5127d160c62f68ec723b5487648485850dca563c80995932bfb16148e6890912724eccafe55599c5638cc14d551f80fa547a8efc1eb23bd57f699795fd201d60aec15837d12720e2449d83972ab2388c9b8928709d24dbc1a1932921ca3f1c78d819100ee4874a9683371fe24a043a7906d2dae3b4c372934512124f9c8e68fdb265e3c4ca628e990eea1f72769c4e906860cdc49d819100ee48747f8874f20da5b5ca969281088624d404586e9127260948e6932f1f86531479291191f423f2c769582f92724d4c453893926a623b486b4ed3b03e563a763cec71da64962c15c6e9305560b62c0879cb057110caac84e920fa188c36686bab053110c8f8980704de387c14f5827a3e249c4137817520b155663a79558b04b55f402591c8b04752fc8685559900e5562c10c1eb01ad607e809829aa9e31e7484d87b329e1607617c82e3239d606e80995dab03324d425f9817828a4512c0ac5ed23b5515649a84bf28a9532636496070d7160160948f14a63b595c0c5931d26bd604e7158e3321c553de5b594f72e0d5b8621896e0a0a34a548d69730a3bf05ec79457419fde378c86953e78dca4572c01c44330061d6c9f3838906fa11f4236893b12725d0449a91df0c3641428efc93100964dac0fe90d50fd21f649408fa1053141469f3838912760df449c936f29ae45f43ad9741126a11f423d905126225e448725051a0a21bb436686baa0a3600c9f3837d12724dbc1c4893b29ae220443f875b2e8224d444288df08da11f4231928721aa4144c01875b27ce0e2449d837d12725d0423e846d26de535c43f917d110a11ec221957d0086012487291df25021d6caac51df926a1d6c8ef8de13026434a8efd27b2dae3fc48ca88ff2af2471c8e487d90b9e1f9cbbc5051a0a24c8c8ef88c50d0260147e492810dde1aecab091492991477e3ad9741126a21fc46f888120a24c8c4628681300a3f2440586ef23be1aec42f94cf2ac245247d054c9abb638aca6493b4b02738ac719829eb0233f54a5b5785926245b4bc253e78c364f9ab68c93122da5b42c07c161031e0504916516d9c5638cc15055d5926203d4aea53e7a7ce45b449898030eb6110c3f487d92502539c13791f0b01b22ac8f8580b927604ec1f28f38afff0734bff58099c5638ccae653e7a2da4f9c34486cd0d714f9ec018931293a1d6c23c846926d643543f487d925023e84a7357758c4641f2c03c443288e411483e580590fe22043ec88011016414cab29804aef75dec68e516db0064e82828d3230eb61ae435b88d50d9e1bbc828880122d9600ec0198070fd21d6c366936f1c460e241be8397127624e4a6b974111be221449a917d12620d7402591b32eea41ac29e85db24d9601ec0186cd09d2110c83e91f10c464cb435d88c711821a243768935300e10cc366936f26825b0cb0e942312724f9c8f1580792620d7402597831c3e564a8bec6cd26825b0c99757839262058c0b08f1123665e0a9f3d3e722f9600649c8e8f1d2617b476891daabbf0894aef904582c23c42c01c4e926de1d4c1a193292c3a24e446f9803250e388c1c4847b072e11f487294c526e224ecbeb927b110a0cdc43f888112623fc4940906d1fae1eac7e1885d1f6a473482286b30dc23f24c029052b0070d0c274844320fa47c40b095ff2fae24c48579803088613a48f8826f068641f4aff97d7126242bc21981612c3a24e446f936f102e23fc86b94cb30020cdc9b88e1f053d601645391e0b00724d40c5834309d2110c49d917d2b8612fc0a293c91cb6387c8af9371066e0d6c1aa90fab00324d40c5843108520d6c1aa95d91eaa124c22d90fb02e6457abffc12921855ff60f581a6a653012499457fb86fa47c2bfcc17b02fe3c52bfbc6810d921ae2bfad1d713b24752bf9c93101ea555abf8c6cb0d715fbe5cb915aaf7b5184bde57ed820e3c52bf0cf8f2fc15fae8238f14afd3111449e57e7912e225489f57e5aa764a0abf1cc5f2d155f8694a97309f3f3e7c8945743987a4674ba157df9f8619c48b44f9f8e1e4f7291fc4a7247d40868108f9eafbb356c931849b2de95f6e0c594deadf75bec55f57d999563dd2bebc0ab2a595d8e3749762afab55a462457d3995a3dd2be8c18b072e)) (q (ReplayFast.packedGroup 6 0x49c4150804302ea584a76bc5ed1f7950c61528e7b1cea39cc73b893f11be1d4c22195632d26510498591f10f6655d4a28943126c2044478a86ed1dad608e0e781cd30454f0679a8ba306ba2aa47c2835b06aa110c92e893f0ea64ca449c88df30920cb49e051c9a6de10cc21495d9264a44842a58ff11fca47248e386b33002441a9e0d84b18522d8c95692a7259a2dbc9598f8d2502497449f893911be110c79a893b028a46743a9936f301a2c648288b6b170e461cb9d946125764f0449c980d127e237c67c8d0d0ea646646468d591c3e088c9398c7723ae47649d990691a5e1a249608b791de6507cb838c311d165a3c64c8caf25964b3c9648d251a2a536c7ba8cab192a5d0c64053c1b09e404c9e096a71e72457c88d984d886210a487d984d2bb2396c7aa91daad4f051425c95632b1e47c47f8843108525a9ac27c443301a497449f88df127605143a992732922475c8ec84b923e2601c34890fb00ee4c2c0e581eb0d9a50cca6e541f9a3e507c41586cd1d454b96aad983ab097497449f984b126253b49724e0b926207f4025893b028a110c055835d1ece5b44150808f1c3e41147888179071a3844705947b036249fac1ec7f53079612e92e893f30961a3c3489334b09b0fcc1f68948b0971b3435c5849927e595c88291d71c3e49ca99ac807266942ee3d58fc30a7e42eac23d0ef301738ac9065841a5020d743ec5335a16655b2aa9c93f0d02554ac21d84323f95e1649d8145126207f4025844309c2139c055835d20d65e1499a80fb3082602ac22d04523f943367f890cc9fc7427c5b192a7259a2dbc5c28b9b2e76518449d90291a1a4ab49588f8d1a5e2c648288ef32e0e5c066188e8b18965a3c95c8c992d164b1cb8055a7ab4e3f8ac21c08f2089610625c97832dda05f40bc4ef5927e1d4c77a583f9c6e38acc1b583d91ba4782c1dc9492bb207ac0d15839898607fc9375837927605149034f35a4ba24fc3a98443126a1a24481907923ae4a1c46f8939265a5572abbc6ed2a41464e36686baa66b387c14b5827a052348270dc939298a2204c1755b5ab6a3ef26eec1d528295d0678a8fa100860a82987d37106860cdaaebd49f2bad45b640391aeb0071ce4b0352758aea521a822c1632089497692e849b06fa49d4498804b3006110c8b684e309d213743a786cd0fd23e94c04829720b2387c987822f131a0a9c15282a9294a1aec35c86ed2cae271449a96172bb251547b892d905b25d044988f1d0dda0df402584b7282a46840b18f11011e377470d91d2ae833fbcba082d4a61f1d3c14b8e1f20b21fa43ec86cd06fa263413894a50d761ae43769657138a474449a91952c2e4c3a6f3c1e703c63c528cbc67522d145b692e837d088626348f852e584e6539a92ed25d05c61d7c71092751262012c22186cd25ca45b47b78f4f05ae465c274899f05aa379c6f1905923a209bc37694a50d75465e92e8e2105c6110c93a893100964b948b68f6f1e9e0b5c11c92d9232e0b8c3af8e2124ea24c402584430712609c1c48e21059e601ac13c2d51bce378cc1391d0a32f3dc4b0d52e5a4ea24c43f48fa4adbb0e24b6e5813926a07f4c0c525da4ba13a426e899f09c649d4498804b3006110c36687e91f463e94c0992e3052e0a9c1378e1f294a1ae435d96570dda271449a97a128aa3dc412782551e9e4b947b782f905e20bec7f784b7282a465c498804b26225e4499a97a6a32f386c8359197232637840dc8fa1016a05ec0b181789c37042470d91b103454cd699881231e215e9e49882872f4e3e82c18c8a112954ebe697914e9daf43447ef58158f5a1ec449c8ea323ce3b447e191db0cea23b48b4530fa61e3c4292ec44324ea24c4025925d1c460e241cb981530123b5c93a8aab1f0a4a9c96693f308862c648288b71256634bc4989809187a4ebc54a804b24ba388c1c48397302a32dc3a78c8d0d9a24e449d90cb1a164a1c67c98031ab62424c1882ab055209bcb2e91fb02c6188c8728ba303224cd45bb90d1011e40f4abb8273185224247c292a7259a41445b89199191a46749f992812bda3c947d0911f2e0601d4a0d80db16da49a479a82f118ed55deb0d9013286e55dcbaf5831a5c63e8a76bced725c63e8a76bc93503fa062c22182a904de43448fd816321ca023c0b99120a07b14f49368ea528954cd65c293a9187a46741398c29256e4af45d1973b26694d5e9ab90cf0ae253ca9d7d27515563e14221925d071224ec4988e23072e4c44872804b302a0644bc88935163241445bb92a7259a2dc45c293a927e64acc5d1973b256a242478e8cb7191a467494398031ab630f4c0492bd266a4b8c9d7903ca66b30f4697874f23321b348ce893b19f224e49b7844304e60aa41378c292cba47eca308c4918be5a2c960952b2dea54ec6578c9922a65d0c6189707172e2e045b58b6311e217c47ce85750cf61a6c99a94c521ae1ebc3d58ed70dce21fc453894ab02b0d74be7916d05ea09b47b7981505414976221927512621fa43a7925d23e209bc97187d8a17742ec886525d8096110c1ae907d23e2058413782790542387cbe75259a4b249744e28934a887510c68e53afa026387cac78f111fe260d60c8927aa4eb49d427493a0a4eb49d41be8443131a47c293ad275274160ae29b9338a4eb49d4171875f1c4224e4c1586cd2d86) (q (ReplayFast.packedGroup 6 0x1a443448fe31cd624c40fe804b044a0d74bc191a09cd71fa47d1984125c655748f8961b05524114868808f23ee0f347358f7125b2416c27784cb09d639c4a024fe3ac2e2de449881fd19f63f8c0e68fdf011e41148d04fe3927605148cc8c8d1ab224fcb278cb7216230a45d18fe2a9bb4cb48d0564f926207f4025844306ba46ccbc18f5b1bd6593c0bc547b8d9a24fc3a983a511be3bd449d814528f6558cb4991d7103e20c441b94dd203d610e79a925d127e1d4c221893911be3bd449d8145215224c40fe9843250e388ca1d91d923aa5a4cb2b8e3721aa515c8a2936b21a2023c7d094bf208a5a1c07194e6b08724c40fe925d12723bd449d81450d9a24fc3a984433086110c92e89391dea60fc49881fd009624ec0a2893f11be1b343a9936f06ba602c4819273273e387c79c978302f219b435c96571186515c8a294c5039e074c8688ff1113e3bec7908fc32f9a15c4a25859b2479610e3f487d930824b8ca4795c704de387c35c96570d12610c890580b927e237c36691d923ae207c80f86bb0a6e191ca254e379c6e602a7dfc1fd1f7d554e37691929c433cd492e893f0ea6110c71088ff1dea554c49c822b131a0894c22928707020e741cc839f23b2448cb2b97ff2186073c8688fa100864e74877893126223c747db95271e21611692e8e211e6a3bd449c8225131a08ac49f875311fe554c22198452c2e4834221925d127e1d4c79a8e2111fe554c77a8939131a0894c22822b27d249747108f351dea24e4112898d045624fc3a988ff2aa6110c1a19329220a585c9b88f111e3601dc40390af30961a3c99a93c1233e55840f581ed0d761bb499984e706620cb493d8ff1308e3f5c09490d520260a7c72b9414a7d3526c40387d926124f048fe904500ee42248cf520d9262012c0fe93111e3a3c44047907301ee3edc86897ff1fbe1a248b15527811e41ca877c4432cae430c86880432ffe073c7d0981f11fe1d4c84d877521de01dc0cf81ed2a4e595cbff81cf1f42074414c835506b660ea877cf112652549ac22c18930894f060e693c0b08f3fc40458fd71f423c54021981ea5773fc4ac2584b8d9a1ae2705c0430531388679a925d127e1d4c49d81451c4224c40fe93111c164a1c7118377297e50ec49c808f11be4414b4991449c1738844988f3503fa012c2218e0b25024b8c7b3829704de465470f98449c17382c7d14e21a742382e49d8f3524ba110c99498391c16497449f87531c424a1caa5893b1c420ddc943936f24ba24fc49c88df298a388c9948f350686612c0a28753088644148ec96932576103cc2394570dda43dc35d52bba4ba24fc3a98e21250e3cd449d814526520e341bb89391c463c4446f910528765a4c95d8de3228a1bb436686baa5773cd45d1984b1852427c5b192ad24ba24fc3a98e21250e32348cc8d0d127605141a1932930720e341bb893919f2388c788937111be4414a1d8b7925623e348ce844323b25a4c58c8f91259a2dbc5c28b9b2e76518495d8d2f22be01dc9b794c51ab254b4987927b15524a041aa8ff101163e148288ef32e0e30c4745968b258243bc68e920d20264fa43d29153193232bc96592cf2592349468a94db1eea32ac64a8c8118ee0be47f6984728ae591c0d14e0b9262382c02581fd01560d7413782a7054a5b448358f6701f2023ca5f984912764ca449881fd00960d747b3808f297e110cbc295deb09324e449f88df039a07f43a9984928ae475c8f8868909c24f2cae854bf9c465532b23c6ed2c8d3fb6218842921f657647f650ef87e60fdc87790fb297d611e0e781cd21b600ccc2390d09c43497449f97f71c4208944c684431e6a60fc9948343309624ec0a291052c2e3c449b89407306e51ec809956323e2201c19893ad2b1d501e1d183e50742430c9e0c1cf268d388692e893f2fee388419a8e2109c2110c92e893f0ea63cd4994893911be61249e0893b028a4dbca0394912026201c1989323215e39e4403893f11be60e49948343028a1d4c22184b92ac65a4ca3c909b2766563c40f87ad0f663fc480f927b2d324114998941523fa3fccaba843308523ef4a288ed10d664d8273ccf391cf23fc4ac787a511ee23f43d89815011649e477d88c3298960563d58939208a4cc48fe8ff308663ef4c0a88992ac939e68a286ed2325524622193c129220a9414f54919272497449f875311be110c93991d923ae1a44985868912763cd40a29491097260dca038e2109c24ca4c2493c1307e60e49b788072c564ecc73c844304de472402582a09cf339e48fe8161208a4b9403b82f93075501e71084e10886497449f87531e6a4ca449c88df30924f04c1f893b307205149b78f1f1b66387c1119273306e52448eb84b9100e1a2480f93b325ca0a9414f52e5900e110cb158e79039607acb4c8ff11fca4b9403e940d2e821f3479294071e2d4b9697281a70966383c96d8f6aad3307dcb4c4e21a782388405698289c43110c92e893f0ea63cd4994893911be61249e0983f127660e41a183371c420b8c7b78f4f05ae0b4c6d78f1b00ee378c2218f35307e3dbc96e84b3047e4b9c92e893f215e201c49c980d309624ec0a2936f309e404cb538e731cea556ca188e63228a07343768f6b2c895a9e49f893911be24ec0a284432d4e3ce48af8e63309a608ac27c443307e24ec0a2984f054a) (ReplayFast.packedGroup 6 0x5814baf853d24da4df42d185db293e3cf48e98f151fe2435487784571f12492a764d073126a5b0c49881fd03164ca43f48fa529ce0a8c15490d128aa24ec025961b20260aac3a786cd1272110cbba980d207a45c479296051d923e8429b949f26824ce27c4cff303414d062b694f2ad871d3c99487e920e624d4366893924ba110cb6193a1100e4d047c4917d1fc24a1c1ca8397223210cc45488a71142519c31195ff208a1aec37086ef2ef241248b4965f064e41b479e90cc9f134ca43f4874f27421b34b619073126a062c49c925d088624ec1c4861b1f12051425f945f301a537cabd969730021ae435d96b50e1a1bb429b901f1f72601a7f0d3a120e624d40c586cd127249742219775301a3f84a11937f215e511c7e38f83209a60fc7e58537274a4ce288cd6051f8624d40c58939276a3f647e5857b1e2e446438995ff20323f1a8b8c93503164344a2a893b1f865d7c7918f1521aa3f7c7e591709fc358147e193b51fb23f2c47f857b1fc141ce37186cd0c361aeab70cf4d24913f86933911723d95e6621482a722f54ca675e93292f323f8449889352502012c0fe8f6729ce02348ef4fe1a65224c4bcc893503fa1d3c988804b24ba3f844cf8395072e4394be896e11e3a023c8d787d920e63d9c802930901f203ec1b08fe29fc33f842748fa29fc34ca44989799126a07f40c5804b08863f847f88f67200a0d641b08ed303d603e40e58f292d3205bc83e4fe1af324ca449a8fe10e9e57f43d98fa3126207f40c5804b08860d740559405261e3d6cac78fd7084a03e47e596df24de526275ec4dd2dc1477e49a81fd0316477a802c935031612dc8024ed3a1f647c28efc2a705520a8c7d090d121aa12dc25e941528da477aafec931126a07f402590ef1fb203d4046928123a540160e891f6a1df24d40c5844321dd53464579564a15f36bc6d990aeaf335e644e286cd0c361aeabccc6e326bd4c3e1a195ff2fad3f8699489310e9e4c440258939088624ec1c48fe10c364c3c4e286cd0d753f8649a818b1fc207f425f81452f32404c121824729a238b449a818b28aa091c868904520095346c0c9455208a3c4499892e31fe243440e981791fe6186c3d28f210cda1ec47e194d1243e194436686ba9bcf0a8c1548de6a61f1b8c35b5003ae465652b94d72918ed4ca699493a0aa4f1b94a9353299272110c27483432652400c9438389072a0e5c872893b1f8e4dc478d97d70e9e201c987862326a2519c38695fd1da54c3e801838912760e541cb874f26523f1c8729371306a3fc483687ab09d24c3c1ad83552dae201c1a197d700ee5c8c943925d1d7a50fcb708939272e1b9436686baa72f24d49cb984b086610a4bb795d9239a1b84377931d0be250cc7aa81eb09263f8ac25c4e906865f5c8bd8fa11e4a3f0c37491cca63b10cc7958ea30d9e414a801c44309d25dd43668ffcaae35d0cba38c8125e232546558f751f0255c290ec24305460a8275ed3291272110c38a88a90e9e3af49438389072a0e5c872893b26e23f1c403921d1da53af649c84e91d7a400c73e8e852ee24c72801cebd09d24c7480193349d7b1d3c49d84e90fca201c75e873b0fb9403e8e6900ea15f0e5cc03554daa7a55329f4d0d105665762906c93503fa062c025844312763f841238243028a5e64a2a904521a205e480281831ff20d64aec53058e9e45b298ec74f0fca24e4454871524ba110c40387dd20fa4c74aff8f8326fe499498290931f96492c9d2974f8bce42ca75ed25d1f12110cbba874f0fca24e44548715100e1f7483e98070e724c74aff8f1b1f063c4c75e90032e9e3f3c49a583d8d9e60f2a93c68726bd3ac63d887e90e9e24d40c584431e4615c4a798eb121df3f6494092e32c363e84809961f1f9643529cec6c90be2479ab02c9390bda22148955325926a062c0458e63097a12dc4a4932503d65a64086816f1e515dbe0c58939250e44648f6932f08c22724478912b2c2a5dbc7aa4e1ba22e430ac17c939305e23a470d4de79bce5812afec9310dca57f2c22d01321c548f63a788e90f5e59aa77dc4bd06c2470abe5c8192f955ca624f9728a74b3c6c2c093a5300d60fe76491e51f8620d49ee55a7aac2569a9f0c66923d54126366953705064124a2582ab0b8a4f84baf916911d223e476792469c6f559492b50bb8f5e42eaa02d0132b254f163be87a0a7a74f4c9e24e7185560a6288cc939265e47b489591190bda3f2cb5dcfc32d763c5aadcc8f12b71416e49a91bf29d15ad63668ec92d6939aea35903f84863c528f6c939265e47b4b1f903e9fc7505487d8282ad6b1b34b5a55b9927222a4adc5701a8a63bccb9d970728c25c02aebc93f0d022394bfa551fa1a2547c78a57ed9262527cbf654dd91fe448ab0bc1872c2d51ee7948948b0871b3435c5003927222a42f388212005497630d925caaa324fc34495509c43430c0d08f3d2a493cd60d981af2185497692e893f0ea64dbc2218f351c421b34c21822b045e51ec9438377073a0e7caa5893b11fe448cb2b90a91262012c0fe94dd0fd23e8cc2092e3055243440d08f3d0b4648ec2d3853d2bae3f0aa6ec93103fa012c1c0822506ba46ccbc191d1011e46a490d827129cd51eec21822f18ee08944c6822b1c422a547c78f3524ba24fc3a9844328f642a4498804b03fa5374b2b86810d1e)))) (q (q (ReplayFast.packedGroup 6 0x4d963749364a47f10ac27081ed247d41260948e11242960de498835d009607f46f5906b2d86110c49d9837048e5e0c21691a4b06f24ecc1b82a11bb2439aa6ec93f1faa53728bbd6c324ba110c1be91772cae4124b9589310096477c33d867d0aea24d40fe92752e5624c48bb91df0cf624d40fe804b20925b0c1be844309d20d7421684252f063c7cb0385370fd256ca93ac7e924ea4df48d885431d4214dc216827f2c0e3d4ca4982ab1e3e1f6497e8edd208a4a04bab808f293e60648e98fa112761754792975f2bd1477e22196c306fa10b4a52904923be1fa424d972b1262012c36691772cae4974a8986bb126a1bb43a787d92502539c88c829705520a9415582a72026483479295e9207a45c2906cf15011a4daca4f91d3097a16946f88ec91cd254da8efd61d2d855cae9d0961d2d854126b61837d08864124aae518392623d6c88c8fb6a19b049c86153cd85724f32824d1772cae5b0c1be925d209210b48bd90cd23065cac33d893108863af48ef936b08ce47c2b95d1831262497482496c3085a45ec8bb965709365cac0fe920d2ffe3e84aea80bd017e09eab95d0cd2092460c92e96c31d7a126c3119177126a544c498804b085a0584b2b84432ac25cac101836121dd460e86695ff0ebe412492e96c3085a45ec15182a90c4645dc1be8443100e1f643f391830a864c94364867b0d761bb437086ef23e2119c49a96570d2e434486991e524ae51547f88ef92d0224ea992c42d22f6595c1be849b264a3af424d842d2cae0df4a8a972b09c647c2992c9352ffe3e848a391f0a19b412492e96c3085a45ec311816102c645dc1be90cd20924974b61842d22f645dc31193250cf65fdcb0e96c2afef1b2435d86ef0dc21bb4bfb837d08861d3c40387d923e21f9c8c184e309ba150c49a82a30552595c1be849b0d2e43447f791e524ae51547e584b71df224eca0a916903d606048da924aa19b433433d8931126a07f40258ebd23be36eca7850cd9262012c216917b02c2058cb2b837d219a126c75e95612a2624d48ef81fd2ffe53c6b8197a7246d46d605c8f28a64b10b48bd82a305520a94bcc965706fa126c75e90cd2ac22594a8a95f10d7624d437690d12ffe3e84992874f100e41149c791b529e23fc47e590d2a19b3af424d842d2cae0df4b95920d09c624d434491cea093412486695ff02c24c14498804b0ebe1f948bb96572d86110cab086c91f4a1f5424d9119052e42d471289351e3a50e2824d0cd2bfe058498289310096188c2219049052e389478e8ea50dda1aea824d30512621f947d250cd8fca45dc866867d0cfe42cc3a787d52d8645dc86686812cae0df4274849b239d4336b619177219a4124498804b0fca595c1be844309361d3c8be947b12621f947d2547ba232539ca3d86232a2551ee49a81fd2ffe3d9c7db808d1e2a38541598ddb056e3fbc8e784bd096e06b426e983b12922594794517d92620d748be5049a0924c127bbc74f1eed43363f2816122ee595cb61837d24ba5584364849b219a51ecb61917720924c12a3dc931009602ac4b88f1d2f0e1d3c7d28e150faa539c7f791cf216a138c26e89352ffe12dc0fe951f1ece0acc6ed82b7035a51ea866d6c30d92126c8bb95610fca595c1be8443219a5b0c8bb904926094336498804b0e9e3e948be87d5223242d449a9439affe5364a8f517d9262012c0b081632cae13a4beb91cf22fa50e2824c49b2cae0df427491cf0d1e1a4499a5177ad860df499691a0abcf579c9175703ae063c4288cd11929cd38467088e0902f146d66d69237271e46d4ac78fcb22ee3fbc0c58934a2ef3f2c48189091fde24ec98b9722ae075c8c78e9702a2fb24c405581fd20d6062c7b380c5019645f48bb4eb19d623f1abbcc299223338b414b4fe184860f728bec1ad0345492e7ec87a71fe24e3cc1a9044af5f5ebca434f89910a4922b70c6cd0d71398e8098296ae5745ec6f390c3233e04a4b9550ef852e3a947128f1c9d4b474414b8de31c4a4112758c0a924354836bff842d22f60aa4151951ea6333a8c8f65073900e403ab61c9392d8624fc36690a91262012c3f4875b30825274a73961b05520a8cc05c93f11be3bd4aa8893b126a051412390d12c9e207c8dd9657203e448478c808f011a3c4482292871cd5593e49f91d523b2595ca2b515f92620d74025893f11be110c77a87532aa224ec49a814503fa457c943838d07164754b49965726d64354b278fa104860a828afc93f11be1d4c77a86cd24ba457c30d91bb1186602a8afc9312aa224d40fe893b3072051402586cd127e110c8ea91d92d26595ca2b92731c624dac8af914521aa0744123808f2c9e3e848399045263205e47f9861b0cda495a778c9390e263bc2839c5430a8209fc140833921f542b6b2b90aca65341a496056c3ad86137427184e908864ca43a787e90fb24b8c15582a5054e4e84498804b1f4a267c49c9073126a3b2490681fd1f423ac4792975f0d9a24e429e926d1d4a186ca255781914e5e02764c935126207f40c5936b011a12dc8e980ff12915b0e839893503164ca4366893908861fa4b61893100963e940fe94e72c360aa415582a320264344a2a893b1d623b24943839521de519c3119045207a023c9978e6322423f2cb7050efa50e24d449881fd0096062c868945512763ac43a787e91272) (q (ReplayFast.packedGroup 6 0x1d6c3f487d9100a1ffc2348479133e45dc36696cb2376186c85b8935118e1aec8ca86df2a0e449421e948ea24b45147a6893b2986449492191a3204a5fa449c816b02ce5572774c9332cf65bb430d8689118a1d94234847909d2407c78c86cd0fd242a429b86bb0fb224c492b928123624fd47c593c31e4e3ba4750d5d1221d46c6344893508ee11a423c97911e2251fc6fd81cf29595bb649986cd237556fe0819412acf724cc1118f1f08ee267c30d967b23761aec462901f0a6e495ca77938f0c8a18fc921567b8d9a24ca8c1d56103455d0686889350d1246eabd0c1cd039e5e8415e82c11e29418eae8948d9e2a3e8412195cc9c0f60247038e391c5e5732b95c2ad2bb15a261e794acac3337ccb0c4edb8eca3b6abd7c62923f947d692a827b1e7a5d2ab80cdf52201520e4709482a7474e8c0eb81dd1291520e3b29482a2d74d6c93c51a3a0a6229ca8b4e299a1634046888e291a4e468a92ed25d127d48a63ec87770f4d52ce49b94b32451586649b8df9296658629d4cb6b28a62e1c9d44def9e9a18048a24de99bd237bc91451638aea1fa42d356199bf237cc91450b9aac2595c35c57a7a2ee24ca734c22f06114a464988f112366011c6f55755a1ce59fe78a90d12cfd4a267c792a716665cc45b692892eaa4a426f8c38d07164dc2badd35b2eb54fee692914f27f552ae49f875b23a948562a088a90c79384619f97d6a39719fc8e5577d8fba3f6cbbe565f927e126c1bc91cea5bf10e48fd57218ae25c842d353f7a7ee3472ba9c931011e5d4ab7bcc832ded5d168708f10a5934b3c64092c9192a5d1271bc9332056186c71b956525bd38de499861b205638da901c2b724055bdeb4792c32ded593e8d689329c373fc42d991d0a24724d47889105028647caa3bc93f0d1251da9e2c33d28e5446634491dcb01724fc47f90789f332d8c49a8b79213e4a5a947cb63126a2de484f9710adfb3434b7e893aaa2f1f9ca8b528d831624d4b2b9508a5233e3c9538b332e624a64850929116c64a3494796791f31457e6da8db71b7245baaa5d65726bd55c66148f8f254e2cccb98929921424a44b839463186255c2807c9311f9612fc49a8585201d5b0e29f944aab7356e449c525d897e3fba8bbd177127e4974b6192870ea6552ab61d177127e497434096c308864bb4aae5661a1ce090c905525da2ee24fcb61925d088659843ad915f1262012ca4e980b250e0dfc1bb8381133224ec8db9119236e24d4498893f0eb63c749e295d511fe45ec7d0912323b204a40e696571c35446636687e93082446414b94e7126a0aa486882a5127624fc498949d00961d6c2218ef511fe593c89191172cae597c49a81291fbe384490a565f9f42597ca558352acbf445c3f48931293e0234936965f23a654dc3c28df11cd20d42c05c44322ee5984c0597a70d9a24fcb61915f1262012c3ad87e9308242e421694a52a262de4a7382a9233a0a5c54a96191556356492e91991dea33ecb2983c71a1632348b14e11811e41147085163987a30a45b192ad1f0a4a9c9668b6f2566427c5c28b9b256e4af465b8ba32e7651846978b191892414462f8ef32d165c1c9608c312a565d0c8a98c99195e54eca6d93fd1a2a33fc96a951b25ae32ac8108c952546320c8a797471a4a58dcb8e8f93223e506abd3c44322ee59848af8931009624fca4e980b2c324f1492e96c3085a45ec1548ef52ca630a467d9199191a2d8c9568aab1f0a4a9c9668b6f256632dc6ac97a72cc24a047d157a7852e3d9cbd383c7011a04a4685971d22c645ac58c8b7918ee2e8c8288d2f1f1a5c029e2c93f11fe24c43ad940b0fca53b470a82971ece5fd4a6e90131fe24f148e5580bac3224ec0a296c322ee24fc8af8931293a012cb30875b24ba110c36687e90fb261049719119052e10b4a4782a9294a602cb2983c121ce0234a8991f4a1731b343ad90b92f5d58668bb893f126a1a24371935eb06f04a41f29210a2bf4e84b30c61b215224c48bb893f293a5b0c92e96610d9a457cb3086cd22ee24fc854893106ba527402596c324ba110ca92854124da60dc47f9405085a544c49a961912624464a738ef5127e5274b298e5323e2138427396891262042408597ed07fa2522b44c3351eb5457e8af968922ee1b3449d9513126a110c4989405127e23fc8af96c3085a1d4c1ae949d00964974a73911905525cac943837f0702586489191b32cbe52347ad91d11e2a176c7f88f2520c55cae3668931293a594cb0b86b90d765234b7986570ca2410aa46c6cd126237aca4f91b324da3c7ca465689885a0d7422183772ca6544c35c83df07c60f9449a965730720514b44972b1f620234ba05619927e1d4c498928706fe0e048ec91b30efa5862c1bc6cd12620d74b61893b06ee544c49a98372c2e46cc12395c6acc342a48bb893f126252741ae804b1ece598447f875308863bd40558f5b01f65b0c92e91832cf610b4b61567b8252458c49a808f039a59ec943837f2352448c8ec97832b7e595c88b81a4acf704a449880ab247e594cb3d91f107f2139cb765163927e1d4c8db9551250e4e2ab30d6c31262012c8bb893f293a0d740558f5b01ee03e491f875324ba110c49d83772cc260dc49a86892aa2240c8b188df242204a48c15607a166404293ac56d2a49477ebff951eae570f7cb4483c123e5) (ReplayFast.packedGroup 6 0x32348cc92f12a16340468b92d52cea03dca6c82a92502607ca725675a0c634bc71457879e0e231c7a9893708f21a0423b8689126a5e443b2845f08d213a44cf9787126a5b9401884132cea532c6da8db729b2436c94094a6af0f3c44a8c94cb29b24a047d14e07ae7e381c8589786a98f387c98494c6af0f6024b3a978708265b9478854cb926a5cfc6dd951eaceb6024151917a9e0f24cc30d96e0aa330884bc352a9a52e542c95490fda33231e2b30c93b2cc23c52b9fc93521a23c548618e0529594a269449706a95f24cca579177126d609eb8a8e2925f6609c7b954af92663d4c46386cd237541c679e8083290d5396a729070a45332b4a8d4f539ea63fcc3b2893308ee117c234847909d2267cb1d85e70be217b43669229126252bc914893108f2117c4998f531fe658ec36685ed0eca11a426e84e3133e379cb9f8f3d0106020403d948728fe46ec46088c50d1224d40e881cd039643f4344893503960744c2083592612576487d8fe3282e10dc8fe82232a3143f686b967b081610dc9bc95d90c365124b19962f068e3c5c2d582830baa43f2b9fc9330d9a46ec91489311ea6117c7f9963b0eca11a423c88c50d1224d40e781cd2e7e1fa4783984121ae24eab9fc689126a13744998f5308be3fccb1d85f12e7e11e470b967508be3d4c7f989332c7617c423c8e172e7e138c26e8de7245224c436685e70eca11dc274899f0696034cb6589352f2207440e781cd28fe46ec462869129965414a59941704fa38fc205967aaceb59d40f9903309c6379c914893108ee31e4a59964d12663d4c22f8ff32c761a2449a81cf28fe073446284e309ba379c2749229126211e436685ed0bce1d9423b84691746267c79080411dd2186c85b86bb2c6245147b6843d291e41048559440ac9b4344717830b2c9a5732a57c1a1010201eca3f91bb126652bcc2087e918f2186c86a54af918a1a24a568f4d295e5fa421e8ed5271e24eaa57c933295e404c30d94492a0e43547f88c791f861e8286acba30d7658c4a8354af852e011c9908f10a1fb0bbca284ee9839a576c82c90131c5e4a043d38ee921a13d4e7a989312453415c49957a1926a07f4a2b54cb91be532c46a90c3039a5e84914834b0832102cb728f1104463c7c87e940b203d48a6ae6967b20264a04914567bab9a0a6402080471e2a09047884f539ea61d94499845f08d211e4366967b118a1a24b1d94af0fd2610430d93f51e0e24ecae890d6a95f24cc36694af08be3d4c3b284e9126659ecb1d86cd08ee11a423c84dd09c6267c35a93f528fe2e8c49991b918f21b3435a93f52c62541c34891910d121bb463c9631228a3d3434089352f4207340e590050d6a231464690d52612492421e95cd20c6090c1e2910f06b25764a0b90fb1ba6480a924c7f10fc64c24462893312764924809938f2b9a01ec98f97e9088656948bc936f205a22043759352a49324ec9248ed5110221fc78286df129552be30d86ba9e0f13a43b287e90fb211e423489330d9a610430d87ff0d761b7c78393f5234652bc23c84e908d224cc366861b27ea53343b287e930823c7c76f91952986011cae892bea95f5dc429b944b0c7e1914ad292412ba252bab18c6b50d221a2449a8681118a3fc40478c8d21aa58c4a7795d1087a3c447d095cd008e404c7c48298ac6324ec9c7879d1e0e1b7c9b694c2a71f1c7c80f8f191e22088c9c74f89a5021e7286ad191233a30a449a909f16323e449668b6316de2de45c28b9b2e76518461e8c4918be5a3c9f992b11f1a4af48348c99258e1bb449986cd196e1f64c2085b5155634bc7c290511de65c1c618974319023254658953b1e7e435459591ad28924a64850928f2e8e4bc4656951b2ad63e247928db7224e46f4b9c8d0b2a1658c27c4d0d71276342c86592cf1a2a38a4a858ca3237a1e542fb8f88a1af10f4a57d10f1b72418ab18d2d11a2a38a286ad0d51f42539ab3dc9330d9a46ea906c939045e57a27a9c93308d211e47a9920d1c0a3834a5686cd2d953ba679090aaa41b483449986cd1ea63ba4b3d9631295e23148dd5631a41a13a449986cd1dd259ec3b2847708be46bc3ec9309296655bc03d808126de08a4117947f1f423c54b18843321ae23048dd54af92661b3423b845f08d211e4940861b27ea51fca59819700f652bc78880472249483649986cd1ea63ba4b3d920d09d224cc366876508d211e4a3e8db528fe13a449986cd0eca11a423c861b216e46ecaa192fd0d76230446286df0dd63e84020903d09d224cc3b292fd1b6a51fc23b845f08d211e426e84e31c7e6104796808f01c63c44b18841327d53cb63f187f126121b34a839005032e072caec917924aa43eca0b8f2d086e24e49b78dd31296480c44d94c4a07b449414c91450816023cb18547d8c364bf49fa8f151e4e38e471795cd081651f4a379379261258bcc0c9566a41b5b2c49a58199f164f0a6e8cdd11b92474ab18d6311e214bf68dc96e10d2246427a9c93320ae24c2812c4e90eca45b2b76c8071fb53ba677489332cf65bb48bb861b0d1224d4462876508d211e427484dd09c61b343f490b7299a42a489a86bb0fb23b7c498928127ea46540239125295a4514bd08ff1299e3fe43d0864f0c9a24ec8998fc2a24b3d347028fa1299d4656499861b08f211a485489310d9a4fd4a3f8f1109d2))) (q (ReplayFast.packedGroup 6 0x52fe8ec88ff297e24eaaa6d0a9126152fea5f954ca35724f48d58397072a46cc8548930a357609446288c7118224f434489352cae186c3e783330fa20cd4197832723564f24b2692ff2722425421e8493126e24e4219842924c2609449e833523564bfc49c8689126a593449b843d097e231446388c12cae1f3c19987cd0fa20cbc193960b1bca535ca83936f28824c5c14f82a905464344713979f2c91498693094a91d721deca63944ea95323144608689126a186c3e787cd0fa252a4b219441203e2104b18829f1d2e0aa48f586692ced498621e84bf2a0e51049309631052e0a7caf994b51c7610148a68168a3574924c1288c5118e2304754868f216624f434489351ca2595c30d8f3d0f9e0ccc3e88335064e24ecb1991ab0f9e6094462893b2c16230446396330c363cf419987cd0fa20c9ca7592031bca56c4a6193c31dbe389c80f86b31d2e512aa75c7cf304a231449d960b118e1a2449a8e512cae186c79e87cd0fa20cd4197832729d63794a6b94c30e1a404c80f8e972f8e389c92086b30c7e512aa75c8c711823cf4a75936f298a531c81851ab9272480c24d91ab23e247fcad897e92786389c37686b30dd224c4ad28fd71dbe218480f8e990cbd3f5e9218fd70f4e3d342fb8ff11f86448479081cf24424342ad2c939093624eca6195a5202617dc898957923663c846fe94a1034208acba0522184564402be3c93d2fd23e9c14f912b05520a8c7f990d1034e558435d864528953796c1288811bca3c24be38e269bcb21fc30d95650d761b7c8d157c78d661ba449880ab26ad389e30d86cd0d7540c644290311d5e4cbaa3cd39f28f2275c8ee5249a492595c71383352dc25dd4221893ca493389c49e9249066a110cbba96e09f9f24fc6ad937f1f9e5da449b8c77191a33e48cc8c8119324b0cbe35249927a0cd41998e271d523cf43e787d1065e0c9c924893726fe1a3c34490b3126a4c9c21684290862110ca23893920fa5dd40b08de529d6495491084a522f2205c49d931f028a60e4788959b1bc25a64aa98e5d2ae6584c6e490589bcb0584111822904de3c4482c8de1008605c40ba9612a2f3110c49a8937222e12948ec939f22f223fc6f292731276091c8224e27a50e0cd4197861b304a595c49e86cd1ffa1aeca8989310dda195c3288935016202cc872893f2b26539c02590131c4e38b4154978321a245d4a2b9242b04b186cb705179926a1bb44bc81f703fe505482c917900866094ace8ff12d3945e614e8963053d4c7e11193d6afeb5fd449f51e18db64782901c937045e429a6e9d35129915a8676096a0a49345dc49955079e7a53149b7877b29d5379649a88ff273e24ec0a28de4a71f24fcb91937ea1ab24dc0419255244e51c471a951ea5230d749484f6d9a423564b4f56319276482c4bd92069dd357642528f54a38f3a448e3564d9e0e12fcbed4f7d99464fe47be50338bda50b28e3c931220e3c5c2bd91c6a22324c42a59110aadf24cc366953723c951be49b822928de38e4ab754b3926e08bc98a54cba1d63c42a72c22324a9564e2219592a01324e41bb93892011566eacd959d240d59d604081a0a04b088ca9e54eb926e127c1629254a61b1aec4e186b6a3c7478c49f54c792661b3430d94489c3f24cc30d957eac27584c49a4f53927e1d948f1d55113ae50ea985d30b127d45d649e917507163c42a55c8df295549c649e8161072e49c2803c93d085a0df49935547aa8e3c4293bc07924ed4d264549348a7fb404c14b5629885a58a2a81cd592dfa55ac77a950327f9420e1239082a89f513c80391e2aa335dcc65850c19156430287fc93d086647fa8d8d26d0b56169479e93d524a951fe940835d0eca1f4ab92cb2b12662c648d69724b08b1e8cc2287a09c0f1edc3df894aa95f1b5cb5b54b78e1652da783c9331e0e42a44984f0788be11e478386810d1224d4a578e071b5636cca3f91b12f0d381e783868f0d221d94274950508f211a422f8f070d021a24499861b126a381c87f899f08ee3c74bc895192e7e01046db88c71ea60aa401989371c3e102c8bd94c704f9387eb3d95cd1f4a387c984943ea95f2e8c783868916f21a0449994af235a2c647c88b2b16665cc449a8ef32e0e30f49668b7128a65cecab48c4928064fcc95992b525725a2c3478691118e186c3b2846908f213a465b8a950d9a46447c793f518524a647a98c31214224dc63b9743251e1fa4b478c812e8e61046978c9b25e632349638cb12b024664978953b2a36542c79f956b1a02345c96a90d71c515e1e88e92f6a1af574486b4e0788f23c1c34084770d1224d4bc888c71266186c22f8469133e381c20c840b21fe5e1c23c846908be24cc30d8f070d021a2449a90ff0eca11dc27494ed1c2a4c34a75902529b25cfabc3cf532dca24dc78895192e7e0104154803322f6531c13e4e0788f23c1c34084770d1224d4bc8868f0d2224cc30d845f08d213a44cf90ff1c0e3c1c344893500825e1ca76902529b15e1e49990a917463c1c3448b790d0224cca5791ad16323e445958b332e6224d47799707187a4b345b894532e7655a46249403118e3d4c63b968f27e64acc95a92b92d1630a461897431902326c963893708f2231430d876508d213a465b8aab1f0a4a64850928f2e8e4bcc65895812a76546c79f956b2f0e55849fa86bb0dda) (q (ReplayFast.packedGroup 6 0x5396a7289369f5b205caaa5639ac723eb449f868f0d2242cc614868116c6595c30d946f16f224d45d1893d2efa1f3c19987cd0fa20cd419783270d9a1aec37690a912622aac9cf80ab1f0a53cc9f185a3254e46ac2a18e97259a3bcc5b5901f16de5c1c5c391871e3e3b7476f8ee118625cec8d991d92e86518488b8e8b235a480c7c19721085a4bfc9a5812723e2530c154920f0522527a901d19d187a30a45b192ad16f224d484f92b11f1a4af4b458f85016224f419a8f1f300e46cc3759117165602ac54a86ed1ab224fc6978333065e0c9c49b92031272236c95d82292cce073c0e6916f21b624ec68596f6accf02c449e9807165602ac54a80b3126a427c61e8b792cce02c405990cf29865c9c89156679276599c89152bb8dda24d484f8c2916f20a046fa82a905463e8486881351e82584c95d9666a93f527cb795639927a58e41c0837f236642a44985639a50e3eb449f86812cae186ca37893d2efa1f3c3e687d1065e24e4b1c8939126a24f46f8893b1dea24f46f8893b015624c4943893f06660c9c49b808311fe476488b92551c464dc46ff95a71ff958e6a7986cd0d76168c74b901f1e3e3b7cb1c86cd21524e7ab1cd1d911b658e42d7879cac7324c48d9838d0dd6530c867893aa73f4e7c4985721a9e63b6449c893f11be5c84bc091d92c723c0ca278ef71dfa60c28d5cb1920a13eb630d86cd1f5a5df43e696ab01563ff449853e38d9a5aaa7d6d46f126a24f4bbe87cf0f9a1f447d693e323560ccc19a818b1d8a3f2c75d93b321d250a29f1c7cd2efa24f47d6946f126a1f3c3e8893923563a3c19983351d763f0c86f9429015624c49d98fcb2fb550a6a7996e12852509eb2b8fcb118a49928d5c395072e46cc9b889310b8253ca75dc937066a062c9bf97db2c9a3f2c49d8ebb126e127c19983270156020c49892270af646aa75dd4f31d76509a8d5c7c120d93eb6a378935127a5df43e783330f9a1f4419a8fad235642bc8bb893727c624f47d69333250e0df41c4893912764cbcb7088c129894cce49e91ab22ee24dc19a946f126a593449d96e1127a4c9c21987cf0fa2231c460933328594f8e9f18333066a583c49c9287072a0e249b891b3127653cc498932f2dc21b342e385c5298a595c35d91170b5e1bbc88a906d1f963c047f28f172c2a17b44539352a7c7127c93151ab9f5a51bc49a893d2efa0ccc3e687d1066a60948d593e3118a231c46090d92c9a24ecb198f1721a65fa47d391f1085a58529f1d65724c6445c9bf90d89f5b51bc49a893d2efa0ccc3e687d1066a0c9c9b78edd1f5a02ac49886cd1ff93eb6b7086cd2cae168c74b9537203e10cc21689392356387c931937f1f5a3c5aa37c61b0d9a544a88cd119127d480e49b9203010208bc216962928de562c8fa8fa121a2558409481a4a85b24e4a16932f11fe17b4a6293e31e2d419679291bca49317b47a2577daefa24fc92491ab12794926bbe893f304a595c1998335239e492439d8739211e5a849bf849b20ca24da924cc29066a0ccc92498252efa2cac8d68f4b27e6186c5d18d2f0d9a544c7fe893516f224c455580b101663e149538b332e622dc4a2992b32e764adca308c3d233a312495e8c5f2d163f3a8d5c61b072e0e548d989312a9b1b347fe4fcf9852595c34c937f1de631dcb83968f18625d0c7e7577daefa55348d58d5924923944c128689126a427c754868f187a42cc614893d16f22d8cb2b861b235a2cac5d18333066a0cbc19380ab152a1b348548f8f0d762aac95386ed0dbe1bac59997311de65c1c6189743273e44b4b3397271a163aa434790b3233a30f46148689126a427c59591ad1e962d8c5b78b79170a2e6cb9d94611892317c7c792a716665cc4779970718625d0c8a986cd27e64acc7c692bd2d1634bc49e861b1e7a1f3c3e88c8d19324b1cb7b91f12fd242846468d0b1ab2205c865913923b25a1463c920311b6320467c9635192a44fc65892cb1632531c96791bd2ae1428649c8cfb240615c48cc8caf2596434cabc8e8d227e452c850928f2e8e320c64a8cab1eea540c7c08b191f315df68548930a1a7186c2fb9133260e3a6480f56f79ab210cc21697252d5e24e467c928f219644e470f974718f246f4b7b5727927a24d488d843d22be516c1e6842908620a5c14f80e12e4e3ec2b33d19d1e962dbc5c28b9b2e7651846248c5f22a64fcc9598f8d257a5a2c697893d12764bfc88d945b097224e467c8433085210c46468e1f1632531cb7d8c9923124a5c8de92c71906599a896c327065e0ccc924861b304a595c3448ea90d1e42cc49e86cd273e1aec37680b12a9a46ac49a87cf0f9a1f4419a93f521ae24ec8968db71b7e073486994ad1fe203847a6879d1fca5df49fe97e9210144b630d86cd27ea435c49d86bb0dda42a449a8fa1225a3e8479e8f272b3a55f407091451bde4204bf495a91c0259eaacec29d1c5656741419103262544b678a8041053a404c3ce8ff1225a3742840c65f226619a484093c29ba33e840208dd10532533c86d840d1f5d4e7e49a939f27ea435c47f893aaa9b46acc128ea90d1e24f434489352166394430d8f3d06661f441978327250e553405880b30d9a1aeca5f91a912724a1cb2b91171176237cad692551c6a388c7888dff034244740e690d11f42010414c94cf081218fc86d962f2895) (ReplayFast.packedGroup 6 0x111c8e14f899f1224daa59c937069652caa1cd65703165c8c49a8f1f2eb54dee49e92ed26f5570e49d82472b85429e49b807b214d47a68f491ea9c4b0b1c1679545126d53c62b79486a4973f5449f51b5810643cabfbc93911525812b40d27721c93be64998e811cfa22a429d8ef6a64b558c47f905ea1df0f3c1e5813d1f4257327f3c939045e10b41bb95e71fce3e84b1e57dd8d5e074c49a56f59a5e24f449f818b1ab63f44b7a837d2fb945c639e92309e5b0e24b24503d987a467495e547d84563c52892d3ff19014ff6a6d93fca7f734549fd50f1926a12fc8784f898696539295fc0f7008203ca8cac2af2e553fee7fd901c9e0b0d74ae35593ab260d740258e2d20b145ae80f916aad3b1b344995457965646b48985175a7525ceac0cd819221949ce25f94de9b93430488d55738e9e1da449b849f22293fbe27487d8a22b44544cf8fee9cbb24fca6e9811203d5a6621a843b129156366da8dbd2b194d9680f9364ae4b5c947c9526d8fd249b26f0d2872ac611b4b90559b8d8e1b4c4a55839aafa0a62832d0651ef94c7e49985372895381e7038ca0a2f324ec12183e32c614ae695c8c3d1891416e2fd905aae83012c2218296a5333e3c94c523ba6de48eaa74d56329d15cf688f90552e7a44fa898cb332e614d063f49340a4431d4cb4954e38106068cbda94e29faf205cc0555a589565ffa818cff322b1441e88385a4ab6f56dc49c57c78c3624cab79c66d126552eea5d96f2a2cf459c86855b1926e1d3c84954eb970a2e6ab88d7252e21457649886f122b95206a408938a29b1fa42ba85aca96b0d2c49b93090eb61f62a2ec6d328b9590e88b967324a93ae63ad9522a9033fcca4089d723dd582eab1879cadd73f0cb758f16a80730f4ab48c492572500c834968f19324b1ca9592cf195e54eca6d8d151a4a453c83d8f952e2a3dcc6908d1119fe546c655960b1929571e12395c6a9d33d340dd94e8a6274c4c499507392621b942c29072a95324f421e907ca4b724d4372858524b560b63b3982cac9324fc25f905eaf6f5edc49f531788824c5aa37d46f12653d2e78990b31e955e7e650830f194548562f692149c4f3e842248e0b28214c5e25e91c2a51f0a8c94754e5926e020c24f94e4aa0f30f479d92bcaec332849fc91bd05b63c94bb054d7927e1a3cc05560b9862582a6f2c7d713a61f52995d287127e602c3b2932aac175d0c6405261839a3f7a703ce0719454f2615182a92b1956b688b849b2fe952fe09483ba9f5f24dc25183152455374614193d504fe58bc8bd85a4a62715048f251038ea61d5cbc551979fba465aa9fd53f127956a6374902b0cc139360928e4c9bdf12648b2822f110e0eeabd8cc8d233232546578cab2dfb54eca8d8f3f2df947068e083eb07e251b29cdd39b20f9485e49c822d242d4b5696a97b0ab3b17c477b5081b01624ea995d32b127546961bb91a4a7fb345496893faa51f08a41404fe9885a3fa28f4c9bf23d155c6b2b92790c3624ca7abc6e31ead3ace6de8dbf1f42090c21e95cca4bf497c7599184a2c33fcc80651299d223a247479117093612ac8949161127d5826ab188ff2c115fee49e842d2ff559c649f88172ce156d686095b4a7b724cc2a093daac6b4fd486b5139a22e12ac24d89370eb65fd29a7ce7d21664d3a850c6690a8e197a896c5490cd23eea928c74d0ce24942754c18b21855bb62c289092dd93f3e8de8f211ef93d2e83b94b69f4f1c7443e50d39faa602a9a9c3971f8d5fb655f97ed15793f9649f849906f249728fccff10b0a47e2780c93b097e0de4a7f5411a8223c52a16d1771265529e19e94a6a06740cc78b571fae3e4512a14d65728514ccea8d97b9af7232b2a14c47d23b943a62748e109d77020c0cf92ab093e47629a7c621269d3f2e9a88932b06320dc40f88311ded5f0649f97c122293bf6ae093f69def24cc9a891e49bff1b8c84b55afaac624248008934a4db49b47c595ae9c4724f46f8d17712654236aff908c9c230b1470856f3aac21aea891c1fd009605e2a3cc4bf28f15c9e7fd893eae4b3e3cb925675895659d2a0dd41b12655bde49c8e55131a60dabc5d78b127d558eab1890b1275561eac3936f04f5599e2a086cd0b594aee9668b191f21527e499862302cd4c6698c8932a7a726649e950bba17624cabeed7dd127d51e6a3c893eafdb1724bf64f9f926e1fdc7cf5291a52224c2b26c3892c994a2649d8935027a52b47098f38ae8b4114ba24f7f9efe4a22bd3d7a712795da6bb4893eb00f601c49e58119d0a6042a57d4af126552de40c94b6a15f42bc49e5837b06e24e2b6ed6dd127d4f9e9f38930b01f0e4cc0757c3af8624fabb2d765126d5b3645896ccaf635ec471457979d225e5abd4d7a9127d5b663a896d8acd759ac49b505f927e417c932572191a624fa93bc2cb24ed386e3768e1ab07b22b4c1e523da47a24dab0bc3812c2d398e9408e62af031b6cbc0579183125e4290cd219127d56463aa95909efb3df46505051a0a224caaaad555127d428e7408e87127e23fc8515203926a4414b094e8b9e9a05cc32f51878dda1b948a25601ac0224da779d32f1e2e46ae38e94c2a7c757448af89352f3645baa79d657222e23048e7539f885a3752bbecf75195632b48cc8c7925e151be3668e1eb04b4f0c7dd5251915e4942b1cd6393049)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e8ac16c9c1283e3aac9af8932a6a321b4434893126a260b499c535190ca21bc498881710324d44a0f57638c4e5d8a9a8c93d127e3c6473e8ff112664d44bb19177126e53bc2c28935097e4c6c0a291870d9a1aeaacec93311525672701c93d087a2c647c88933283e380c7568ea71cfa24f440b893f09d23fc46978d5b10da21a440c928723e24614162908d126e31dc646982d1656515c8cc8ba30b0624c455591ad2f7e614c80d8fbd16f25c6cb9d84bf28b657eca2f9035213e2e049a18cf920de30a4ab48c31085241a497290f925825434bdd8c99195e4b2c9b98b632e2e58dc8a89691190232546558f7529b650947c0974725e14616a0f8e03127a205c49f84e9250e160c49a84bf20994dce0cd944526e5380e49e843d127a205c49f84e9250e380c99c918512623c64782893d1c0645dc4994f05926e3c149c74e03a67246144988e03127a205c49f84e9250e4e6c437886506ba3abc3718659209a55f4aff4eaf926a12fc8264e959d2a24caaffc3cd052d380e499893d102e24fc2749287301a4e6c83e8f1910da21bc43488650ed20b14846832b1f8e24dc8508e032bfe24dc943893d102e24fc274939b283e21bc43287990f96437c75793e9283e1e643e590df1d5e24dc49e8817127e13a4943939b1fe221bc43284bf28b6517c93595b10e263c5ca458e72a7d324d43718f630cb25d7cabe82ab053157fe75a95791d2b5bbc74a9132a9171b8ca455185a67224f440b893f09d221bc4329287087a41f49cd91852bfe5d8a8c2c93d102e24fc274941f250e161449a84bf209944f6366913ca83f24cc40c941f126a21bc43486e3126a46148df86210d9a1aeaa0fd41f0dc62064a0f893326be46fc3109474ab1f3ea4a18539da73a24caa0fc817127e062ca0f886d10d2563c499941f127a45dc30d886d10de21a443293e91266507c49e91770c3621bc432902d10da21a4bcd86ed1ec61aec33086cf2c3e2014bef579ba50224f440b893f097e435c6da8eb32f36435a9f4c9312ec660b499c572bae560adc868572bae564fa2871d28110de219487182972afa19643768fb1228a43bc0eb81dd282939ce25f8e732b9a0a641e7957d2da64512739c4bf054e0a9487c541f902e24fc0c5941f0ed221a44368817127e24dc3ce8807126212fc73982c905964a04c28948f2959614e9b09452b0a3050c1e7910ba2163c4272dc1f903ae02348fb541f902e24f449b9431127d608e78c94c91265613692387bd0f723c5ab22d4152b9950c625f818b25154f6e36b93daaab74a64b8b4e75a6a251d2acec53b2b3939ce21e893cad4f5f7490f584f96ee5c5a908d20f131a4842973c6890d6d4b7649a8b79213e2e04bf74f4f974624cc58c9303235a3e448988fbc9f0b3e14b98968d2b7a5efac14d32316665a34a2b8b1b2f7d5f864998b19235a5f828bad2ad22e93ef67c993612566514c7de52db86fa52f2b47cc612d1d454e6309152ad173184b4552b998be454aab4d56925714b96ab48c4aa8c3518495c51c9a8c2312a8adcb9922b55c1e5cc9706a5774aec5b75815a5762dc29f9d2bb27e54b369668b6ea6c34b345b84f93a59a4fcaa0dd41b1f254a56a0d8b6c9f1f3e3c94a52a79f1e4a9a7c2cf852529581e21997e923e156d6ada8938ab93059435f527b84da49eaab9d573127d434e869893ea11b26548464ed18c361b7c36286c2a34b469449e4fad9f5a24faac6cdbb2b193f5e7eb893ea95752ac49f5261a4c224d2b21c8df2c8552d61a194b4a0ff41fc49e534f9cfe4d3aae9c7552ba543b605890ecb0233a04c085115a22a24fac16c80730595a1e0599686a8534a1ca1457cb8ea25f2a8f2c7490e8e4792aefd07722d95d7639c8763296d41465d186cb292230a4828975d15563e1495392cd2bbe19ec8dd575d97465d74aef92cd1f223b4458d55dfabbe5722828d0510d963d248dd86250c4e19fc40390772c0d41465558f8516324142768c61b1e91567649986c92b3955d6599964f2e6145d69599174ab935724aba973a9f7b5cecae45175a2ea5722abacb7128a539e649a8b79213e4ac2991cf85254d4f2e49b8fab296552465d18f8d29224fcc9e592b316de2d8c9818932a9234b347c892a716363e148548aaaa75b24d45bc909f29d5501e115917aa7972de449a93f3213e4ac2aefd3f316e24acabc2d7911e2147a68f48932a2f324ec1bb9178b093445c24d9720ada35b5cb5d5647a2ee24ca7f6cdcf1e29395e3129180b08f1fbc6f250ed858e43b2aeed5dd12655d4e498835d2ea549ee7d082752bcd52f621695e929793a76a258e9d1f7550ce30d8932a10f17f4843531d9e465c728e6c18b2ffd5dbe423983eb09753947885397927224dc11782c52e0152861c394a0a4df08bc73057539262012cba9518ba23e41548c5913e9c27384c8615827927233ec67f9141229e41ecc139020ab034bccac0530f893e126c49b870d127157f64988f151f6e00f48354ec583163b12769d177126d4066af38f14a13b1d4484e58119d0e405cc0853a5a21a3fcc219922eb07f00dc8f24f2d9e5a24fabdccc7925e65ee27dcc5411f155ad631191faa34b10fc8d2500b8106402a6e7cdcf1bb241aac00c76f127d51ee49f849b06f2062c92e528b893e4454783838909195a46b488c3d251545f604194709d4b0d0cbeb51c386c2) (ReplayFast.packedGroup 6 0x5bf4bd897b8aa1f18a40b1893f1d5e3ff449996cb126a3c6480f8ba30d022cac58c8aab2f7e46b47c894572e362d8c877909f16f25c5cb1b8e5d27fe4d84a29973b18664b949c791531f7a55a48c38dc52cae52dcba38c8319364b1c40f87711ab236b46d58da92196543c76f8d2f202e24fcb6589351ffa24c421e8eb311fe41049408e4b2c694106ac28ff120825b2c49a83cd079e5c7c37691c4a083410415490d11f621bb48e250179a163bd47d688ff18f2530c80b93fcaa1f397449f8f19203e1dc43148eaf1266543cc08871f1f5a23fc46b88db10862124abf91e71d46610478b5017907e33e2725c3cd22156106ad58eb4a96f1dc47fe8dad1b5636a439c9337296e404c498843d28fe442aa5bd4b712754e3e61e8c44ad8724cc454957f27865b0c78b4e5d974624cc0b18b191f22515c9b0893f1d5e5b2ca29973b1f7a1a0459586291ffa2aacbdf91ad2e362d8c8779569126a427c5bc97172c6e30cc97291871e32371c6e28dc31b5a36ac6d48e5d18524544b489153127e407cb6589350d02427c5d18b791ffa2aacbdf91ad16c65c5cb1b938f0ee224c4c2089391f8224fc80f96cb126a1a0484f8ba316f23ff455597bf235a2d8cb8b9637271e10b43479657126241ac7258ffd238a24fc4128cfb0ee224c46ac8e1b191a23fc80b871f23323264ba3961f1fb64b046578c830ef21dfc965981118ee1f3c6978cb72ea1392e49d8377087a471437696351ff2442c6f584b90782130c6e78e4b1f425cc40948e5504da5d542538e1d282d61063f498409c8334bc9fe538f99f624e46ac893718f24f146408cb71936546496392cb2e8e4e3a9fed2f32b0232c47ba92cb27f93976757893f0c521aec3768939174624cc0b18b191f22515c9b096cb28a65cec7de868116563ff455597bf235a5c6c5b190ef2ad224d484f8b792e2e58dc61992e5230e3c6480f86912cae24c46e38dc529da32348358deb1cba41c425594392bfa45e4412871f2ef2105c20692171c81397639c8cfb127230cc49f87711ab224dc63b87092332397461e93ff1e0a24ec6868c451902454c8148c9b192a4b3c6578cab1eea34bca6d93faa2f324ec21e9178abfb24c4afe8f152bff041ca094eaf8d9a24ca9c7cd2f2ea333ec49c958125e6546c6588cff2ea14e3669792ff27194206943837721013c166198c3d27fe3114640915319364b1c9659199195d509689696baa77f020c9df4fbf9f7e24d29b9c931015257f294ac4ab0106569409481cd2529472661891c8a83f55f4a0f550d836e06f48e851e992664f0c78b853f23d1493e49c8819249d4e5e49c893709320cf49cb50f9986645429a1c6e325cd4b56ab58d1525a95606ac097b8ad6b24f4a52899f2d6942368bb8932a30b032c0648284a43b1124025835d24395b2649a96c92c253a9e6ad846f1ab13ab668e889b1a3d50ee49f876b2875461e74d968a9bf33e3ca2b8b1aa28b0d0c8a250e3a35a5efcb8b5439839a580ac14cb2b30513a66b478e9b987a3112a0cc93106ba5362ba5c42d2c524de4984974a9f8310b47e054078546501a980c5410d9a42f42b680fd2ccd43c6a5396289feb07641fe8ff49f830a8c115827e9d571ba430d96bea71b342c9c65295a17206729f7d71b27de4a52bb6c28d2ed951167f985f112721264b1d50d7926622a498955bd8d22610a6eccdd91ff1459e0e790e722cd5a3637686baae6324e41bb9652a25f5c74080912e9f1f3e3cb98968d2b7a4a62862d0c51d3d3bae63b89371902326c96397b0a3ef12dc25e9414a28b00cc9a550efa52641bcb839341a13e613a74fd51b1f9e32aa80bd0172aa955e658c8f849d2b1f843ee582d9632506a9f6c38b048e4fb2732c93b087a58c2bd1c57b2f454d467c290a91555530646f87532981507e02586589c07380c943941f126a24f4499843d27361b34a89541f9c0624f440b893f283e062c796541f902e24fc0c58e03127a10f494391f1273624dc40b941f26a224cc49f84bf1fe221bc43292671cca60b474a93390b0655e4334865f0cc23a7c3769341238643bc8a25579a83e3a5499c85790b064a1c7018817126624dc49e843d305a47c449f84bf24ce0ea488b980d27363fc4437886513aa55e4adb87131e2e4f0c7b1921f0dda074c8fb4e95a50e380c40b941f26a224cc49b893d087a60b43a7893f097e60349cd886d10de21a443290a11d2a3f0c77587a71e4615f494090d69dd7219494388171c0624cc49e843d301a4e6c49b982d1d2a21bc85091f1127e12fc93383a9222e55e4baf8f171dd656daabcc817283e24cc49b893d087a60b43a7893f1fe221bc43488650bda5d7cabc82ab2502523c14c94451d5560b6b23893c9d5755f480a50978d9a425a701d3511c06507c7f88817127e3aac99c982d1f8243c434f869d260143c649e8f1909c61374878893d097e3c6421e886f10ca1d3c7d18df128323a6c74c94390cb2438c37683cf228943c649b94ef1e224c6c87890b712653f0640b982d1d564ce47019351283e24fc0ca84bf127a138c26e843d1fe221bc4328fc1127a24fc6d78f192b1d3f0649b874f1f4637c4a0c8e9b1d321964376869f1f820f3c87150efa1de47da6f9d0b3308d37c66f8893cb05b24d475593390c4e51d44994eaba83e3aacc1696e1126543be1e795cd21de0a9c1528df31bf2)) (q (ReplayFast.packedGroup 6 0x46649608c951caa32bca958cab1a1654ec967951b29b633fc68a91411a223484b4f8d5b2f922304a0794389e0334bc984893302c62c647c8945716565a3c3748aab2f7e3abc3768da912720df49cb954d126a1d3c24d938f085a30a47808cfb26c237649f992b317465cec95a8dc71b8a370c78c86292dc24b1c49886ed1272126c1be84e906420c7c93194271c3637ac80f92db1fb64dbc3e79810a58f32dca9192c72502106488d8deb191a342c96d919926de08bcbb28c772b76500a963d52325020a646f5927aad1f24cc31491c4aa9b24cc31486e323894e5e499862928ea24cc0b18b191f22515c595938f1b8624e449b917f152a4a647578ba326c23764b9d8c2918624b942168da906fa126c906822f26f258b471d95f7272e32dc9f992b3256a518463c906919f646b449a8b79191a55345b197c91ab65a3caa68b630c523d22b47caab1f2e4544b47974319323204963952b1a5e5d1cba8554d92661b343148ffd155636a449b8939271e370c1be849b241a10b49bc89331b8e371431491c50dda5534783976d2ff555366e18939271e24dc6d4837d085a4e5c49a917f19f632dc499816316323e44a2b8b2b152a4a647578ba326c23764b9d8c2918624b9463c91ad2e924544b4793f325664ad4a309069191a3264963952b2e86320484f849b241a08bc9bc962d1c7657dc5bc8f591ab634bcba85749926a2de484f9748ad9f13a4b67538fa71e36a4499954d0d924a3449c95eb2caa1fbcc11554d974624cc0b18b191f22515c9b08dd92e762cac9f992b3256a18a4aa68eaf2ad2453463c90691b524e3c6468f011b8e37146e195189d3f3a7c67f5519926641c45b18939093246b45d186cd2dc24714a3a95192cae062cb7386b6aa33525c376893516f250e4498909f2e2e58dc61992e529f232649639519011a5754adf9520aa333cecbdd8c99126224cc2a087ef0d9a33ec78c93ff19025464965965912621b3449c849906fa36b46d58f19280213a4b6782c51c225f6c939835d206e407c46397cf282612f4afe871f1c8a04249e99217298550063668cb7308e1ce4697901f1ab650047be970b2bfd5966835928129da0d743ec8d5b196e41dc6979401205e3f3a8a6cda912724e3c24c89331b8e371431487e5229a596427184e909ba106498289310d9a5b84a3a90b71f4a608cb2b89351bd641ac14c97792e5657f48389602ae1724e41a5822f2e15608e3148de50e72608a8a6cf0112663c64314914cacb31d3c3f28da912724e3c24c89330c523c041be8dc71b8a3c6436685412dc24714a3a94972cae1bb449a89312cb2417482f93251e5a3e94a4482e720d637ac8e88739260256cc0d68f13287206847608ebf2bfa4584aaf8433242d4e3e4998629271e33ec49b9199191a31dc5d1893302c62c647c8945726c23764b9d8b2b27e64acc95a86291e3236a481e9069258230f4aa68eaf2faa53e464c8caf25961d3c3f291ad1b8e3714b658937126618a478c914d1e015b2e6ad96cb09d2106465b93051a5e500449886cd28ea42dca448fa516f21ce48358deb2ef25ae4afe8b632c425d22b65cba31266058c58c8f9128ae4d846ec973b0c5236a449c8f01187a2cacaa68eaf2faa31dc9f992b3256a40f483489370fca0df467d91ad1b8e3714b6586ed0dd224c436685411f4a41ac6f58d2f2b6640d4add85d525914e3ea3a8934a29b1b348dd91b92b7a407c3848edaab6756cc07e914cad9718a48e28932a96f126c8ef554daf7e553455552c98ae2599a81acb6329f2356c371893516f2323484f90352e2e466464c8d0b2c6e32bc9ff8f0525915706ae095110bb24fdab85c93909320df4216920d2e153976bdf950f8dd22aaa6ecd45327524c0c5b154f9a33a5eeaa7bd09f29ed3abe8d6971b235a2e8c757930329f22de4775cb812cc3427c8374eaf96c643baac0d5812a353c06314893328ea24d46d489391e0224ec21e8ba302c62c647c8945726c2514cb9d8fbd207a30f45bc91ad16561b347fe8aab2f7e5c6c5c084bf12625b84b2b8eaf1ab60df46e38dc51b86126c90c909f27ea55cc65b906f2cc23cec69797d52fc63bac8d792811bb13bae49c92db2df208bc95c8eea9bb337648354eaf9b5224e478392ff127536a649986292dc218a449991c51b5636a449f81630c523abc7fe89311b5a543c49d8dc51b8e595c78c901f0d023974a5b8eb3087a24ccb65893517462cac58c8aab2f7e46b47c894572e362d8c877909f16f25c5cb1b93ff26c2514cb9d8c3325ca4e3c8a98fbd2ad2461cba38c8319364b1c40f87710d1e1a446ac8edf24a61bb4a878d0d127618a40b1893f1d5e3ff449889332d9624d478c901f17461a045958b1915565efc8d68f9128ae5c6c5b190ef213e2de4b8b96371cba4ffc9b094532e7630cc972938f22a63ef4ab491871b8652dcba38c8319364b1c6ac8dad1b5636a4386893718f25ee4948915f278a5ce467c8e40af7318a40b1893f1d5e3ff449996cb126a3c6480f8ba30d022cac58c8aab2f7e46b47c894572e362d8c877909f16f25c5cb1b8e5d27fe52dcba38c830e1a5ee46ac936128a65cec61992e5271e454c64d8fbd2ad2461c963950f191a32546588cb71a5e5bf2929d2532026398c885835d0fa53b7e6468c95196224ec76f8d2f2f621bb41ae87cf27c6386cb0557b1996e) (q (ReplayFast.packedGroup 6 0x3284651830f062e5a629a4c933237a41949a4957e9d835d448a6d56b229956cea6d92d321963432980d2f323a35f64bb64ecda27e506aa94d0292a51429e49b82c7214d45863a09160a49b24ec49985f70cca49347669256a1df43bc837914b20aa5972c13ccfb245233fcba898272a1646f483297dd20aa4aa2c11cc8d258a3254c0898229bf34a9c6fc5489b02a514a968cd112042349c9684f6da9b63db2b1ec2a92c79417664a97ad2fb24b2cbb65225a5ae4892a00d2c32a3a54ac67f92d31a22349ca0052df927a10a496f5603a5ea5472affc1d91bb957f661494fd2bf955d6aba9852addb1d8cb7653d3a2aa4f4a73bce7706aa568ab85cfcf2731485e6519398a7a74a9481b532b86860cda976d2c525953ebe49b822f06963ebaae0d42725e141ee9788f809d3f343449d8d251a4e347468f93b91a220fdc74f57a7af4e41eaa01ccfb280624e285dc9332176228c8b4527399f624e449d8d0d205249ca734c4991cd157f6b7c95fca83324c40559418ab7f3204b7fd6ff1a3a347c20192c52a563254c08953b2c464b4cb7f96811a3e408444b972b1f9e56fa83dc93320f6570449c8681127a110c84092ed2ab9572664692b0aa334b0cbd692cb2a31453696b914ca44b4b44810507ba0f61b24a4b507b927e570449c893d06fa24dc24c844320f60d2c906922505960b24822955ca0f7570449c893f127a41ec1be91a0a0f724f431486c92b8224dc49c893f126241ec93b9045044e0df424c816302c25dac209922f1fe6577478f95c90cfe192499555c98c8e572283dd3031269500ea019141229e5cac83d9020a9eb56eca7a4e45ae564082afecc812dfd5006b409400a06f5cac7ca56ffa58a3254a9598112dfd465e58c8f84adff4b3ca9d96fea80350047ca50bb926642ec2f591972bb949cea6d96fea803453cb95507ba0f6596696994db2052342aadfd51d229e33fc8a056e799fe500a958d2c5192a54ac9589519a59e54ec96b9623229b408469292d0b04754aca9d976da59e588c96b8d251f2a4b468a792a2accb4a6c65696649f0332ac7c052f9a5f2348aab5d56b25a15d46ab58d16a9b7536c9685403a9b6345ac08cc9b19614b1664c92c4a56332646584f939f264ac2956d2ad25614ace7c992b2a7e74fcc9595509a55a4aca96bcd5925ad4a8e6ac92a2ad03356c96b52a59ab64a92b95cd5b2545459e8b38938a007400c49f51b7a36e24faadac42d2b6946968d2893c9eeb3dd449b5409a81224f2840c37d21014efe9df8936ab3b39f4ace5195a32a5caaab9c7652ae54c861619320ad9f5b3c49f54a1a94224e272dce5b126948469088938a7db4fb449d5367afba3f3a74ac7ff1d295a7e83492c29c0f46f43398e06a6574d3c6e9584b991a4aa27d7cfa1282a01fc7d755c1ab8224f2bd5c935028a5eaaae0d5c1127610fcc25893f0d024cacb4f91fd126610cc9b3861b2d01570e86091fcb097612c49a93031265612e49995c112760e24c25843f028a45dcae1861b126e49dc82291230cda4e748609408ad03191c9ce584b926224cc3649496ab8324ccae0984b2d0219ec3649508ad0324cc30d9483127e110c4999177126e24d4b4091fd218217c436491e70c8e4c32c25d84b260624cac25d5c1262224cc8bb8937290624fc0b0893524ee612aae0c93112661b24a4b584b926e0d2c7d4984aa9a71fa4a694efd9dfa174cae04e61845e39828f7c43323dd4cfe3108f469cf34fcc73c51a5885a4692b1fc93911e258fc997933e9bbb37747d04e9b9d36454a756cabf0bb62af2a21d4431d5a252aa49c5750fd244f4a4952dbac5e4de2a13d19d2db55f765c797dd17194b1e6df8dbd1e75503e6da8db71e755a7e49e893f0d024bb29c6cc8d2551472e2bc856723953dd63f295b09d4f5a446404fed91464432a8dc681127d3bae5bc8eeb126945161549144ad034c44b4054838d02520ac26c6b13099466eb59919b2fdd4dd69979374ad675c6c96e57b7927e0e2427497b69e073c0cb595753926246ccba98f10a69731e4bdd5473ae5a454a703ce0723795f3e19e97ce9e035f54a7c4dc799420c5c65154fd98623a62912c937045e4894b14939f1bea53f2775d71b1dd53dceb8d92929c0f19d47034e99a5ca3a628dbcfd5236d5ef68ce97bca2e724f41c49172a81310fca045715ae2a34bc7b95225926e08bc24c92249baf24dc117849924a95e7649a8db52f39474e0d681a923a537366e68dd720d5605e49a81fd302d4e5e06780d3233d553649c90e72e61530640b94c0a7df2cacc14914b27dd5a3e3a988d4a71f24cc0b18b191f22515c9b08dd916564fcc9598ba32e764ad49c78c2928c25a3c3748aab2f7e3abc61892e5230e24c4376954d126a4e5c49c8da9085a0df46e38dc51b8618a47809473269609ec8c68c771d325b84a8d8fed19f64e5caa689351b5224e46e28dc702c60df49c7842d2d1e24cc58c8f9128ae2cac3748aab2f7e3abc9b08dd927e64acc5d1973b256a30a4a308c3125ca461c6e18f01269609ec8c6947318ee3a6449886292dc2546c8cc8c8d2582326465792cb09d2062c24d8db71b760734094971d241e3824a5696f92a5a32047538c9519563dd4a6d938c9fdb0d746f5cdeb1fd9546e3f486e90dda24e43a7818b093633ec65b95232df24a041548c811bd63234b8e8f151936) (ReplayFast.packedGroup 6 0x37ca7ffc9350dc63ffc499501da872555a6e7c9310082373c14c54f5a9ea4a8a741ce830d1a407294bca952a3a48a475f9296a52746b494995a12e2e3bbeaa18b78a2c34584a324ee79dce3bbc77253a5a74a5772aabd5572f1a3c52bf3c93925fe24f4bf38939264224fc1be943312661b34bc59321127e5f9c49c893d2c1e0b2c1be84ab2c76049cbca938f2a7d5e2e49a86e330665e2c1648939127e0df4255963b2a7e049c9c79002a643342c49d8a95254e2d8c9668df927522e8cb9d9175127a5f9c49c84ab19f62dac595932106fa50cc9a19537215224caa9bd7e7264224f449c837d2a6e24ca9a1ccb7268624d45bc909f1702323483788ff0eca55a44998b192ab646b485486cd1ba24bf4b1b8931155630a4619974722a24ffc61e919d2c7610b497291871906454c7f98c95258a44d4c08952b2a76588c9698d2f2ff6609cbf48e491f3137464639842a6434c848548932a643342c49d8a95254e2d8c9668df927522e8cb9d9175127a5f9c67d893916d624cc30d86cd0d761b8c49a8b79213e2e048379569264232dc8dd95bd2372595c6f98c291ba24674117842d18624b948c3955b2c6e4544b968e9b2e8e320c697982325923adc98e4dd1952a4a9c5b192cd1bf24ea45d1973b22ea2dac49e97e71266186c36686bb0dc62de45c08935213e41bcab4893b2642556cb1b8c3325ca461c65b8d0b19f624e4614919d045e10b4a3291511fe65cb489a8e9b1a5e5d1c641982320ea44ec75bc2a92e963adc6e85321927a5f9c499861b0d9a1aec37189350dda24c449d893906ba43b4990928706fe0e048d491b31e32011c7ad8e1b1b525bf4848921b11fe1c7cac2962f249a587c3e58ee70b4a3e2c8335321927a5f9c49995378c361b3435d86e3126a24c487686ed127624e4255822f085a0cf4a32965323e254dc7f981272fd2495c31f932123ca3ee49e188950e3a410a990c33d127208bc14194b905124c84948531da63a4b22bf3c93925fe5f9c374893d12724fdc49f837d286624ec24d893712661b3489698332f16499c3af95632ff65fa47b1880727695f9e49c92ff12665f9c4999035126e4fdc8cc8c8d213e2a549538b63259a37e49d48ba32e7645d46858c7719f62dac5bc8b8120de55a4834955b2c6e30cc74c93991a5e500449e893927ee24fc1be8b63126e31dc5558933233a427c24d926316f254fc9c78ba3152a556cb1b8b192002062c21686cd235a24c41ae83331f8e049ca50822b27a638840d681a91b964342a00ccb72a76588ca00912519295f9e81a8934a7a733ec6469199152a4a9c9668df927525cec8ba8b6b170241bcab49069258230cc74c93992596342c5958c2922a25cb46408c952fb2588c9698c3d1a1624ec67d8939152a30a4ba392f11f0233fc688914127a6348497c8d1d1a3e5f9c94f53f792724bfc49990a927ed555e49881032aad392649c8abf157a447c82a85d51c92594c908822b3009392688f893b2d6239248d5913ea7ef4fdc49986cd2f2e231c8dd579792661b3430d893b27ee1aec49e893906fa126c47f89370ea61fa48dd95bd23722304b199797278638a42a090b32db25bf49b195dd221a565c3298ff308663b7cb58920e9c5334bc67d8c77152a4a9c5b192cd1bf24ea45d1973b22ea2dac49986cd0c3624ec9fb86bb0dc62de45c08935213e41bcab49069126e46643a98c3d1e024b0cb7c8c812f5a4b2c8ce8c290fd246ec46097971556342c8d689391656323464a97d92c464b4c58c955b2c6e5d1c9788f8119fe38a46889141253e4eac88f90c8a6ab4674b6d4e419862390277ecefd26aa44ea9fbcc77152a4a9c5b192cd1bf22e8c8ba93a92e7624dc4998753207a41a461e9543126a427c5b58b79170241bcbea8f010d9a46ec3f4893d127210b48ce8aab127646646858cfb27ee4a1c45e91f11a5e5e5cbf48b192ab658dc9ff8f0519025eb4a888c77152a4a9c9668df927525cec5b58b8120de3c04bd68d2f235a24dc5958ead217a4e4c42d92f31a3e4742a88d5112eda5f646468c94a7ef31dc54a92a716c64b346fc8ba322ea4ea4b9d89371266186cade8753237240f48348c3d2a8624d484f8b6b16f22e0483797d51e021b3435d86df0dd61fa48ce8aab127623fc8cc8d0b235a33ec49c8b2b2e425b1c46e8d2f1632556cb1b93ff1e0a3204bd693f719f624e454a8ead0a7a4e4c2d292f31dfa47429fbd56d27ee5d1c980556d8a8242ccab687ff1fd942f6366861b0a7a428485e8fd4ad5b1c7c80f4e41987a31147204feda0563fb44a54ee592761c7477296aca02f593c82a9188ab371ffc4028fcd2b361b7c35d56c791b25b1ab05c57122795ec6b889746a09f413c49f555b9656556a954d2a92a155bf680f96e09d834b0ca8e952b1d8139068ce972caf7325ecb6452d5a53e4b528add19d2fc55a96b528f16a6835fbc9a0915a9d3f3bd468691992a3a540cba68cf925a63a7c91252538c364712aadc933163246b4aad53f7a0ea3bf49fb85710fe6169a8b3c939085a24d41bb91671f61553698f8f129d8333fc760547d927210b488f905528fa553276fcfc31f3d4b2668e95bb073659d60e79674a06b186ca3a56218c4a1ada7b6cd251ed951de40b9476a5532a544988aab1d7e4aa2b65cd012ea1557e65082db26913afe82a8ead20c952fe87394bead33)))) (q (q (ReplayFast.packedGroup 6 0x8ac1518282ae235c44bf3875312763c1c89492872aaa237449c837f236e24c41c091b3082a34bc54a92a716c64b346fc93a92566538461492b717465ceca308f9f126a427c5b58b79170241bc61892e5230e46648ce91b118ee5eec961835d19f65be46e78c812f5a4b2c4998ba3152a37e45b58b8120de5be46408d0b1276186c36691c50dd63bf496792d720424a8c8a78d252c465f646468c94a25324cca708939085a5c443a991b1236e5f9c19287e9225234bc63b893b1f3e24d484f8b7917463c1c555919d19f62d8c54a91ad254e4b346fc93a9256630a495b973b28c22dac5c0906f18624b948c391992f764b0cb7c8c812f5a4b2c61e8d0b12762cac58c955b2c6e5d1c97997d92c46540c9698f8125ae4a6c810911f29e944a649c8f2322525d949b79100a36324e4bf39711236e24ec7cf89350956538411793c52c5e10b419e972f1266186c36691bb2cae24c41ae833506625aa48d8968d1e7a40728dbd7112332342c49d8a95254e2d8c9668df927524acca708c29256e2e8cb9d94612fce3c1c8ce8cfb16d632dc6978c3d2c225f8c8db94e117465c44bf38f07127634bc65b875311fe24c449c9733126a2de484f9519250e50a484096c72aaa535c34888dd0f0a24cc49a822f09563ae4a6687e9127623fc216861b0d9a44f4acd968d0b465d2c78988af2c820aa4151930705ee3d34b0151b798ee5eec961952b236e427cbd886892b22521486957b196f22e0483796f919025ec491251b7926a406c3449485236d580ea1c96c8aa3333eca70919d152a4a9c5b192cd1bf24ea49598c29256e5ceca308c3d2c225f8c8cc8b6b170241bc61896f91d364b0ca958d0b12762aac4988939165651944998b192ab63fcc8d6861b0d9a58dc89a974719065eb4a8c953b2276540c82a9602ae235384b888931126e5f9cb99893521da24cc366861b067a0d7449c93c5045e12ac49d88ff085a0cd41988765238a5c048fa841506fe0e048d487cb221637048098e1b0f395c46a708ba32fce5ccc49a909f16c62a545bc8f07196e34bc95392cd1bf24ea4b9d8c7918522dac5c0906f29fa4acc95b946120d2342c49d8cfb2df23204ae48d1d1db65c44ba35733aa8624caa70d7e729c224fcb99915b2c4224f28add05712655cce4cf893cac435884a70893f152a4a9c5b192cd1bf24ea45d1973b22ea5f9c67d893916d613a465b98470fde34bc39c873b187a40f4be39733126a2de484f947b17021da48378fef2faa1ffc402915b1ffe46649ca89330a821b348b0539598ee3c04961952b272a5f1c27498470e761ce449985410d9a5b848e28feb24ea1b7c84796a11be63bdc8ac92570bfa40bc456864524da3c0c8525395a72a49ca7ffca95254e2d8c9668df9174645d49d4973b2fce538449f84e9207a5884c2397c70e721cecb998935213e2dac5bc8b8120de30f4bea915b1262062c25f95d11a5e32dc5558cfb165631e47ff8f01191a32049628c952a566044a9d940319fe54749148f7d25e22c6480b50a5a14a3e9ab10c93d152a4a9c5b192cd1bf22e8c8ba93a92e765f9ca70893f09d240f4b10909f16d6611c99090b516f22e048378c3d2faa456c39d87391a5e32dc6468fff2b7e31e47d187ff0fde24ec49985410c361b34a928fb9238a49d484796a10dbe3bdc8ac9257115a3c0cb6255bf9a1624ec67d89391e0256fa7ffcb63152a37e45b58b8120de4ffcaad9636a64346ec3668932ac4324eca70893f2fce24d480d962109d224f2b10c6e3308e37cc85a9620a9c35384990893906ee24f2a70c93d29c224e47ff89332fce3b9430d925528b245e485486cd0a821fdca9291bb0b4a5a3479e96571c42445c49986cd0c361aec36f86eb215224c4b4691b906ba56f4c1e87530fee0cd4859956d2aae1ebc79290931dbe1c249c196fc9c4324c41ae893928720cd4aab54599ffe24ccbf38ee50c365e3492a893929c245e4854932112724f64255893106ba138427386cd0c3615043fb952523761694b468f3d2cae50e4aab83232366049ca2c81431c42385c20996c9232a4024917810705e2488aa70d25529c24954bf389331ffe521c77254e192661b3430d95bd2376595c47f875326423ffc49c95251e7a53847929439222e612476f886f10ca42847ea54e18fee24cc2a086cd0b4a3ffcbf38ee50c3642a4ade91bb264210f436689310c365a34347835d066a42ccaab94e12afa5de292ad7e71ffe24e449992551dc93b06a9d8c8d192a3b02a70c69129c24d8c7ea96d89d8755f47614f9f9e0e1a24bc695910c4e537292ad0a90c36495276dcc7919f624e4ae48d1f112e100c7e792c32a564892bc6c6890dc61ada912ccfb12725eb4979953b2a3a588c67f92d322824892990c933264260f4366861b2b7a24ec2a088ff0ea65e3476d8e7f0d761bac36f956d26ba565c46c87af0c863e7c92b88911d96491a76dc9332fce4c8430d95bd127624f47838fd529ba407c39c96d8af1b4c847ff97e712765e34a43c93909561d4c49990a912620d7430d95bd0d9a150449e8f07066a521c8e296e1282641c48dc968d0f0a1e0cb2b94392166555caaa8edb267e08b4943864327494c86bf389330c3624e47ff978d2152495649b84ab12620d743668325066a0cc4b70941320e2489c92a968d2cae38d480e578d92663b9630d91b92b7a) (q (ReplayFast.packedGroup 6 0x439c7f08f14ad6b53847668931127224dc1bc893329de4684b5a97ab20893b3649990a91d995ad6366893d085a110cb5a9512afbb2d8c5558f8516d62e044988a952fba41bcb838f272cba4154a0d4ecd9d9a5cc449f89392c3a5382766c93329c25cc476692811f4624dc63c8c8d15562a549538b63259a1b345d18939127e467465b849b187a24f4697842d08860df4b1d8b19294a3fcc7c2947516d64ea48ba893516f24b7495e909f170241a483795bf2df24c4c3a098469d9b5384b98893f1d9a24e424d8931009624f4216844306fa539c26e84e3126652946f882a7054a51d449b8ec9241a3e82766c93929c25cc4803893eafbb3e145b58a95170241bcb8397dd1d995cc6b98893ca093607c3ce5731a9c25cc449a89392c2e10b449881fd009624cc8bb8937045e12ac824816320fe0d7419e97832b263eac82c837f1bea0aa480c507f987a538454a92a716c65ebcb98893516f24b349d6893322ee31e45558b191f0a2dac96e8b81213e41245d1906f1e02188c95a903d20d224e483f8d2f1a1624ec67d8cb71db648944994edbadf23204ae48d1d1a3e225444b964f227e3e1cba497471db541fe7839006a09324e4a709731126a24cc8bb8937095608bcb0b8443085a24c40fe804b23420dfc824907f06ba564c8d98deb20b141fea70893100965cc449a81fd127210b42218a95254e2d8cbd78b79259a4eb44999177126e08bc255904920fe3c1c8d08c7915562c647c28b6b25ba4ad481e906917021b34697919d213e342c49d8c3d19f632dcbf6893103fa012ca7694132efe4162bf6cc292c225eecbf69281191a23fc3b29429294e44a49cf95f7263a60b4acf92b0afdb30a45558f8516d62e04221893103fa012c61e8a9520b25de47d097ed27f260b45d195a12c6e5be4a135049a09224e2a13cc81284d4896ade91b91be5509e67d92c32a56342ca139224ae631a24b98893b29c224e4c059287265a4682b98d7311e0e24f2b98c939200e53864999057126253848ce8b63152a37e45b592a7259a4ea4b9892dd185230f4b088935213e2de45c0955b2b425be495c8933235a2c64bd792b728c25f8cb8897331272486449f849b06f2062c92e8769196e12fcb7b97e71656451c7d08ba32c6e5d1c64194031d663a8494095230fb224dc9ea9628a80734b46469402a6cf3e947505403955624c467d92c5192a54acc08953b280633fca8e9367252d5cc681a8932ae675ccc82b8932ae675ccca70919d152a4a9c5b192cd1bf24ea45d1973b185230f4b088b6b2e622de45c08935213e41bcb7c92b9155624c44998b192ab658dcba38c83228253845d18b63152a37e45b5973116f22e0449a909f20de5be4aad96372e8e320c8ce92a7259a4ea4b9d8c29187a584495c97af256e5184bf197e72e2224fc2748cb71272342c49d8cfb191a34bcb7f51419a5a46b4a70919d18522a549538b632f5e4b346fc93a9256e2e8cb9d94612c225f8c68597e72e2224fc5958cfb1272466496197ad2596450427284df191a3254bec962328064b4c67f96811f0240847cc972b157e2af482a914f021244bc69251419276342c67d8939196e3234b7f5733a9c22e8c5b18a951bf22dacb988b79170224d484f906f2df230f44998b192ab658dcba394e1233a2a549538b63259a37e49d48ba32e7630a4b0892b918f232049799811235a2de449a909f2e222aac49897af256e5184bf18b2b2e6631e484f8aab126253848ce8c29152a4a9c5b197af259a37e49d492b717465ceca3096112fc6342cbf39711127e2cac67d893909d232dc646953b258a4a5c97892832c4633fc9698d1122824a94810972b22aa4aa497c57339a5a323467d8a95258a4bc496597d3280633fcb328ebf1f015cc681a8932ab1324fc67d893d1a5e13a4a018cb72b115e363a99554ab3f56849de5711ae2242a44995711ae2224f2bd7d2cd25655c46a708939085a5c441bb843d2f5e5f9cacf84e709c25e3449a973118ee538449c842d2e220ddcbf3843d2f5e5e3449a8cfb152a4a9c5b192cd1bf24ea49598c29256e2e8cb9d9461213e2dac5bc8b8120de30c497291872e6646648ce97bb25865c94b1b91512e5a3204bd692cb1e0e34bc6468c952fb2540c7c0974725e15cc649c8377085a24c4255822f28ca4f6419e90ed2c5252e4b988127054a5d64948559fae6624e4216971106ee10f4bd789310fd23e94acf8e5516f231dc5b18a951bf22dac5c0893329c2467454a92a716c64b346fc93a917465cec6149733187a5844bdd92b3256e5184bf197e72e2224c47598cb7233224e48148f07155633ec5b58b2b235a43bcb7c8d2f19025eb47604e55926a3acc49c8377085a12ac72a8933221e1b34b708db5011a5a34b2b9166ab3f567caae5733a9c224e4216971106ee10f4bd78a95254e2d8c9668df927524acc61492b717465ceca3097e71e0e2aac4988b2b126e31e4255822f2e6651948348e552e6224cc58c893516f2049ca3e83df07c246b484f8f7f1eb230c4a7e974319064bccc08929b09ce13849ec958b21da54c48a181f925214a6e84f89330d9a24c449c842d06ee12ac72a947d163208bcb98843d20522e8c555919d185233ec54a8cb72dc254ecb2b8c3d253648a467f975125da24e425583c3078e4fd4ae6927b29714bb66868d11191a4bb47b65129885a) (ReplayFast.packedGroup 6 0x3fbca83893919f24d84a298f8718f21fc43f1973b1d5e41a4a2157afa3aa24f42748cb71dbe24ec90e8935174612fc5bc8d2f1a1a2a549538b6329c250c40c5909f259a5ebc3b491472ba23234a75973b256a3acc81e8fa1221e4a044998b190c363e8c7f791af294e415c8e28c790fe21f8cb1497dd0dd61b7c8348cf92887510cafe521da06a24cab0ed52318f14e2672d93889dbf3b7c81a8932a89324cc36694491c3e5a5ab52d6a5126d42168428f12a7bf24dc478875927bd4dae36b87e926d53b7e49989370fd23e948ea86cd126a5a0c30d968d127612fc49e83891d664a24bce910ea42b24dc49994c70d9a186c90a8edea3ab475449890a91265476649f88d711ee47628eac9330d9a46ec8ea8c792c3a2a549538b63259a538490e8f53275a5ebcbf08b6b25ba4ad481e906916f22e048ce8c3d127e34bc3b28cb70d1e1a448c88c292c225eec853919d187a5874a70921d1ea62a549538b63259a4eb4bf08b6b25ba30a4b0897bb2f5e4ad481e9069163224cc5bc8cb71a1a2e8c85497dd15565be4a0d8ebf2c75429ebe98c791a5e24d484f8d0d2b425be46409773214e4cccba38ba32c6d475690e893d1a5e5874a708f53126a24ec7d18eb3087a523c8ea89330d9a46ec49f921d233a587454a92a716c64b34a708f53275a5ebcbf08933235a37c45958b1925325acc95a903d187a24d484f8b6b25265f54bf194cd0d9a49d4b7c92b90c365e045bc955b103e3e8c6978cb71a1a1a4480f931f1d2e199cc18941d19f257246419747174658da8eac93f0eca46749d08aab187a3e8c3f4919929c2237c7a98935213e2a549538b63259a4eb45bc8cb72f5e47548ec9693229a595c9b38c292f42323488f92b727de5c945d192bd17024b74ad08e412c6e584495c97472fc64b0c90b8c831d3d487690e8931215224ca90ed21d2c3a24fca70893711be1d4caa889330c3655ec366893d12763acc1ae95530d7224fc40f89330c361b3480f931f0a6e199493655539266186c3668935127e24dc46f91d52d26595c9fa8ea0a43b487449e563bafa63204bb990a72a3a323464a5665991a599290ed61d29c2531c90e96f120ca58ec54a92a716c64b349d695531bf22dac96e8b79170224d484f955b2b422cac58c9299126646b449f968712622e8cba48c3325ca5ebc95a9569230e186cade893b28b62aac366843d233a34343b291bb238a46e4b2b86ed1a5e417427083351bee32349608c3d1d664f8c9ff916f21a2558c25c8e9b1e4a3ec49cc8ff1303230a4ba38c83192a5f6479f8ee31f024bc47cc8c792df63f0c1539844a0bb24fc49d961d29c258ec49996871262186cade91b90d9a46ecb2b91c50dda34bca63921d2de2419454a92a716c64b349d695531bf22dac96e8b79170224d484f955b2b422cac58c9299235a2e8cba48c3325ca5ebc95a9569230e343497f8cf9191a3acc9f193ff2ac63a6c82e8c81190631e4ba388df1152150493a97ab204e4da2c0cc7651266186c36688a90a821fbc8599819204e4a149b4521dad0e24c48af893aad0f42a44995553ac3a5384b1d8933126a24ec0a2843d2a7a1b3430d95532d0e42a4498835d00964874876978302f219b4a25962f21c25d14882954f28d55a1e49a861b2aa61b340a2843d2a7a010c854893106ba43b4bc1968702f24414ba9954f0cda4d34ae196c0ac775874a70893f0eca478ab0ec93f0d021b2c8dd4df7926224d404695211bee3ec27e6cfcd0fc61f72b98ce0d23e55eae49f876b103e5c829b5c9370aea3d84b578fc4a7b724cc36b85f1226a4f6c83291bd055255fcb5b90c125b545762a5915cab0f561c91c52178f2e323490b52d186b25142a9ec2232a794df629b937c9ceb1b5c2a087ef1ce95d4664695c0a86b2a544988aa9286a506a842c5fb2109469649f91a523b9429ea9d90a71e7e54a467c9750a8ef51dc49f505da58241728a6c93f0eb63854a55545d91b62294a2e575199fe5d448a695b321964b5c68692d0a1e324fc47f881711be1d4cb904e278cae110c328940524854a1638c9284a8d751acb6451a593ae475aa9ec2c32a79429ea9d8f3f1dc75d348a64e9faa76325479f8e9ead5315d4b544ffb9ff624fa87ed51d21fa4cca776ceed1dc6426a8d3c6ed234d5ee624884b722295cd63719734a7b74f6c4994e758ad6168a8b4d52919f14cce9799332aee75dccc0857d3991a4b12ae0d5c12fa54b566408c9530225f6479f92f11f024b52ba7d177163548563329214a70324c44039380ad0b5fa4b425275926622a42a092752e9e4032883c933220e17b48064fdd9fba45a2c07c93906ee5192b5ac6910eda4772766c4e906fa498aa6ed01f29b9538649994e11d9a45dc49e4ecd9d9a24e4b5a893712665384c078ecd29c239d449c56b59d9a538422496b500860aa48a18937127208bcbdc833d214e4692bdccecd126e24cca7096b512725ee431182a91b6e36d449e932d2b7a389c34792810eca37cc87857b99272538473a8ecca287091c14d4e75927a0ddc8d0580f8c4624fc49e980f02c6563ca3a8934ad6b5ad48548932a34b24f482291a4aa4f549c73a58378102079c18a9268ad6b24dc76694e12d6a24cc49c822f127e24c4255949d0d9a112449c893d06ee10b475998372342450ca52932d2a26595c49a97b926d55ad6b5a893c9fc3))) (q (ReplayFast.packedGroup 6 0x5f2449f8dd7196e33e4bd38b2b16323e4449991ad226260546ec94eb15565efc81f930316f25c148cd8c29174659848e4905128c246748cc944318ee53f4961952b12723434a538c8d2d79529e61e93ba9baf13a475256bda73254ec9dc8c95233a5c32a75c6c90c361ba435d5821afb2588c8a992a120425c5469093b11f0232349785443927a24cc30d86c9288624c437486baa88724cc36495eb127e49dc1a59443133e0e541cb90e51e3a00c4b728411304209f2a21c9330d9257ac49f92770c36510cb2b930d29d65af481f8dd712661b24af594432cae53ac685861b261a24fca22834b2196529c27495fd19f208bc216917f09325904c1f9115289620c441d9563248157f665b97a71266186c5d18b2b16323e448d69131302a3764b9d8c2926063d24555966123924144a30919d233230f49dd94732cc654ac967968120425cac8a996232a7632349cc54a7927e127c93156bd927252e4216917f09323c8cb169165222a559cab186450c7e5af49e152418c8a18fc92054eb92661b24af59431127d510e499861b2dc152e61a58939085a52e26ebd7c9127e50c449d503fa07e24f2bd7d7af206d541e64a98112196562281fd03f126540debdd970d2d165dcc81b5109921241ca81fc937069640fc884893f2a0e020c6eb5507985241445d197a716561b24a83949715564c0c99195752e76518449b834b207e442449f84e918f233e45d18b2b0d92525c5559303264655d4b9d8c292cc253f458c97bf305232dc8ce8c8d273654acb808e451a1650c449f5701ae1a30f49dd5507aa0e24dc1a5903f221224fcb808397072a49dc78e90e500625b94208982104f9541e498861b1e916086153893f069640ec75e8083097a12dc8fb946d30415c0681f89370696442449f849f24c5442649b868129061d9449c822f085a42048849700a07f24dcbe4893f286224eaa26cc2920a2518436497a7292e2aac9818ba32cc253f48e497a70d92525c5558ba32606598467c893f09d232dc686919d185230f49dd970d2d1654ac722cc8d19f224e4bb98c952a764ee69dc96231a3a56cc722576fae264674b8656d18dd244b486296d0a84b186c3749424a47348e4bb7944caf735ee449f52b9a57224f2732c93d085210d48f84e3f9c7e252279cc93b1e72399409e903ea3d724cc450866b23d548de2168225246e0a248bd5237a962089491b50e392662c648714e9d9e2e4f0c74e4f938ae63f247e2552f8e9e5b5aa5cc939093252e4937952eacc32de449a97052cc1480607b8033055248029b5c9370e9e4daa96ad153275e432c68693b0ac3b4dbcada52519d66443a829d05324a1613ebdf984ea7c34f8449957d39f9a5b6ca9d95872c4632548a990fd27624a84690971520414f8629f93e09d033a047a552bf835a4afab82d829165624cc58c91ad2f7e5c128c3d1992f593fa67f4893cae9724f4791856f1f425d2a95cc37d2a7d4df63f4937cadf35d3496992d72df24082c03d15325453cce47d8f32adf34a8ca6fd153275e45a49d852f99a4245a497c5811992a6044a9d94dea7bf1fa49be93df2d71537e79f951d2ad65d3472255b99e025eecc27961116c656e4614528b9a16380c6e491eca43b5cacb7391529dbf588c8a95037aa5654ec81b5169a2d233ea9f9d2bb27e53b9ec0a93f2ae0f55e4c0a5037ac46536c81b584f9ee65984c279706a3e73234b0c4fcda7325dcc8cc8fccac335cb4bb98c952ef95b3640296cca38f3a248e34de99bd258648904f9b926e1eb47cd515da2ba24c2affc9351f4204e4aff91f2ad635ac47738f16a73741a4a7e964f1dd5614e87c8ea6acc74664b3157af987a4eea8eac88b243d56768148d0b2761431689989af1ec54ee6b1192d32d024084b959153275e347c9dc90c5276139168a992a51c8940de8a992a5206d5926b248931215224ca7e6cc792e19492649993c324923c5a787d3b1275d45566909154ad173234b4553419ee64d02842d1bf21093c267848f0f1f993a0e49f8e7f1d054ebe69393aea2ab349c8aa52a59a4a4a928a9cd25275d4b166808d10a5f733fc97d52e598664b92b40cd2f2d014b5e69792d6a54334bc95057e3afc64b12b45d68b258941a683492c4a5835f8c96052c3afc64b0ab31d68b25855c6eb8d9662ad235a448a95587ad22320ab96d72d19054f06ab086b89fdb3fb449954dda9ba24fa894d12927815136a269586a68f44a49a34ecd9d9a24fab42c43d2d095ad6b5a893eaf1b5e3449f55af91fe56bab63d6c7127d3a06740959cac93592454a92a723aa24f4bd7893b2fc2614c49991ad16324bfc49c8389223610cc21e939b1a5e24d425f8edf243a062c944876529de46745bc8d0d17465f2485494c70d9a51bc7de973b16c62aacbee91c52b7a46e49fa91bd23164a2c84f94df1f0e55a4c0c82cb191a5d246148c3d1d665be4c038c332e8e584475092b91656461c94097d32c3a4b52b24d21d0d1249f437186b6af5f48748ea8f071279487676f91d5127624f41c4921d126a5ebc0c596489be724f449c953f271e5daabd7c93b1dbe24f48ea8389243a24d4499861b238a1b7c375905715565ebc919867d09d219fc6f98c29097e1b2cb419289087a3acc65b8ba316f234bc6868a95254e427c34c93f52ae6418c7508c8d1f263e8482a92811f1a5d2c8cb8b191f46) (q (ReplayFast.packedGroup 6 0x2cac87157f1b08e5fc439d9802a38708048e15155a54a4554a755719ae325f2449f503f9ca224fa828ce51127d5c66b9a9718a8f753f4a3d571992661b24a4b971919f624e46468c2920a22e8cbd38b2b16323e4449991ad22625224b9d9461233a24f481f8931155659848e48f95132a11dc22e84dd09c611d42338cb7241a46649d194a7258231dca39970d2a5654a2906c93906fa24dc165834b241a52e4b148e5b1f5d3e5681f89312f4e2e8c5559661127a5c64a21893906fa10b467d8c8d185241445958b191f2224cc8d6913129125ceca3086c9126a467495c97fb1c0e24dc63b91992bd653f4994939925963e5449986c9126224e497f893b207e24f4216837d28864ae470389372bd6466463b8d0b2ff633ec8ce8c29283248e481f832b06665e9c49986c92bd65fa467d89390c3646746148e891d8656ec967968120425cac8a996232f5a5c3461e93baa47344ec967968120425cac8a996232f5a5c3461e93ba9f2b32dca9d8f952a3a3254a53970caa534e6464a97ad2b113b0e7468e89126203d4aea906b0dda3b0a703d1651bfa3ea2b8cd71912661b24a4b5719927a5c64216903f12621da470384dd09c611d42339529274648e2a94d03f1c0e265465b846708ea24f427184dd08ba5e9c5958b1915565efc5d1966112625c641be842d2a525f246468c2920a23e4449991ad22625224b9d94610d92186c8ce893718f20d2c1178e612c5253f49cd939f2c823ea4152944b0cd25c04aaf98111a1610f4aae8dfd07764e2487353a3885a24d417082e305ce0b7c73096292f323ea415293a3268e04d47fa8ddd2959381e555903f0ed224f4b8c842d126a5f2497f92b92ff624ec68597e92d9a381c91c88f112765b3481f876906fa10b449985f10d92186c17082e305ca0b24730976b22fe590498d8dfd307e5adca2591eb264a0eec6f78847106219a433396b1270a61347e44e07af4e2cac58c97bf1746598449e9719085a54a4be489330be2323461490511f2246b489894892e765184364861b233a40fc49b8c79058a0d2c117917f29fa4e6c65b9641307e512c61e88a70cd2381ca3dd3bb27325c34a9d8c9528f55c66b8c89330d92525ab8cccf92f923234614905117465e9c5958b191f2224cc8d6913129125ceca30919d127a40fc555966123925c644ca84dd09c611d42338cb7289a4664a5392c128e654ac9cc953b2d7a32348cc8ba32f4e2cac58c8f91126646b489894892e7630a4555966123924674a3993992a764144a3092c12a5624c449a893d207e0b8417182e705be5e64a1f91c12196536cb4090212e56454cb118d0b1d661fa47d292f71d41470649a893b1a1a588cad9968120425cac8a98d1d1a3e5ce48e083f31cb64b449d156bd98ee5c34b5e8c951a1a547486595fca89b40fcb8c8995196e119c23a893d09c61374bd38b2b16322aacbdf8ba32cc224c467c97c9191a30a48288f91126646b489894892e7651848ce893718f24e6ca7e944d2a56432cb809773192a3914a9d8d0b29b648741a589351942328c9fc979f1b8e0b6c1898fe3287e3c540ea95ceae332e8cbd38b2b16323e4449991ad22625224b9d8c29155659848e4903f0ed233e4be48c8d20a251848ce9719233223c4960936b185241445d197a716562c647c88933235a44c4a44973b28c232348ce8aab2cc2472467c971923324b0481f89352f9224f41628cb72a5640dc8659241127a062c79652419a164b3cb4090212e56454cb11953b2732529ca39536b98ee53f49cc92cb26d6432c92096cd11e224cc2f886c90c3624f41c48e03272237247958f611d464e7498c888110fe199c7c952419a164b3cb4090212e56454cb1197ad2e1a30f49dd536b9266186c49e893b071237249b550379276062c796571997465e9c5958b191f2224cc8d6913129125cec6148aab2cc24724be4905128c2467481f893718f20b1465b9719219640dc49b89352f9224f40c58f2ca06f342c81b8c3d27755c6649b89352f9224f449d818b1e5948e649985f10d92186c49b88f10aea531c91c8fc31ec25adc2cf9718a43b5a04a8e921d20415eb6bec8c8d192951eea8e947aae2b4b3cbec97149d4f3a9cbd6503fa07e5cd449a57adaf5a54ec79f96bd22d26042afed6e72bf951ee79f974d2bfb55acafe519baa5654ec9679715ac4657f6b4095fcabcb5d34af25807a5ae601a950d2a12e2957968a993b125423484b8ad7152041601ec039020a07f40fc49e5443a71e5b92afed15329d75cac810503fa07e24c449986e90c364c3281fc9330c363d24bd3903f29d624cc36495eb127e375c65b8c2920a22e8c5958b191f2246b489898151bb25ceca3095fd260646648ce944318ee2aacb3094fd2d3e5794a53970d2f5a54ec79f919b233224cc36495eb21963234c08947b1a15466eac48c8d19295796afe893f06fa126c93155fdabfa24caabacc3d257957f6afe861b1e9224c2afecc8d29d640fc49c90f11bae32dc67c944318ee5e9c5958c29233a186c7a48aab305257f48cc905117464c0c99195752e765184b4f952b2906432c9cc953b29b65a04810972b22a65b9ca8e8c952e1a529e5558ba32cc2529a7cad6e72cb25a047ca972b22a64ebc68e95e5276153ae49e94eb12765f24a3d919aa9d724c4a758932abfb2e8cb838dd92e765eec61e9610a337) (ReplayFast.packedGroup 6 0x3e3c614936125663e34af390cb2e6a48cc6ec9057235a186c49a8b792cae5cec55586bb28c23e1c75791c91f2e1b2c798893d1266186c35d86df2466595cb2496cd264e4e044cf856f2992191c9b6939d0b4e229c8674f9796563e5c87c94732d16472c63c97011d4e5dcc685953b097e3da467c842d045e1264ba583e5027a0eec7068f409d4f4674a39968b185224f42748cb71e0e323475351cba396374c3d8874f26fa524c7ce8edd2d71579e798893d127210b411784992bce5d2a6e9ce7f1d0e374a830ca95254e2c647c7936125664c9c49994f118523cc449e8e8f1d1246f4748913f0d964674b248ba31f1a418465b92332e6a46b4af594971bb2595c49a8b791be62aacb9d8f2d21963e1ca308d0b1d5e47249bb964921964674711900718f233e4bd7537796563e5c87c8f952d163234c0897472e59418654a92a716323e3c9b092b3264e24cca788c2917463e347478e89237a3a4489f86cb1e6224f48ce964920c24c9c8e58f31215e4ddc32a861b2389418659592332e6a46b4af594971bb24a64b2b9061126a2de4b598eeb1be659545558d0b2aea3e5c8e490cb19f243e47ca968b2175472e3b391caa6ef4c9c79893770f961f348e3933f28894dde993856f0d963cc49bb913d126251166e98f1f2c01466ebdd970d233547e686891f8af5f32dcbd753278d963cc449e964912664c9c2749445126e15d43f4874f22c64df4a9196ab100a1ffc30d92332d721aec7cd918f1db24f0c78b869525de1a4c2fb91d4a88b3cc4499893d288a4c9c2748cb717463c1c54a92a716323e3c9b086cb233a5924bbb91990aea1fa43a7937d2a4a45dc98193a12a465aac6f28c3d185224d4a298fbd100a1ffc83a92bd294e186c91996b92d065cec35d867f0e3e3b8476e96110dbe60acc17975728e65aa47f29115191a342cab192a52986468c67d57779e6224cc49e9445264e13a465b8ba3133e3c1c54a92a716323e3c9b086cb233a31e430d977720ae42dc9198dd90d765fc47de8aab2cae5cec614946127362a5458c8f8f254e3cc449e9327174624cc30d86cb2eee3ef49b08dd92e7613a4bf88c2928c248ccb2b9057155624c45bc89352c92511489a90750d7642dc8d68c79196e267c783919d27b64cbca648b2b2cc253f4b80969f2ee654ec7b48f3f19f210b41178499191a3254c08951d1a1655ac25f968120423accb9591532d96542c97897471f2e447c82a95f721ce04f4b9883baa73724e467d842d045e1264af38c8d273624f449c842d22ca126411789330cae191c32a91a124ae3a2cab381632c8209fc7038de924f54e6e5959661253253f4b80939b2ee63254a95953b2b124fe47e78fa125b652ba7b4c93d09d232dc783952b29b65a04810972b22a65b9ca8e8c8d19295326499861b0d965ddc49a8f31127a592422186570c8e19449ce931f2b8653240b1817302c23c7c38f8f111ed23efa993ca9516323e3c49986cb1e6224f4b249327126e31dc2ba87e90e9e534c8b1952522ee5aacb178c29165641d4a3491ad0c365ddc94c9489174657ac7a493df0d763d3c757893516f25acc4988c3d207a24e467d86ed2faa4eec78097fb1f823becb3184372b963a02993c933127a4c9c79886cb0c365ddc49a96832c925b342ba87e92d564df4a2292332bd6532433e867f1be63cb440c870d305623c4bc093571de65aa4b04924ea64f3cc436589330c365ddc49a9683152a4a9c58c8f8f26c2514cb24893d288a44d483a8c79264e2e8c91995eb1e921aecb9d8fbd0cfa19fc6f98f2d155639d49ed932f1852518499294470ca2195c9bd5325acc24c9454a8b191f1e4a9c5d1936128a65cec49e89351e5a0e541cb837d2c0233e465b9666a64b4c947799339284243048e7537ba50e412a993c93112661b2ca4b54479e6224cc49e9445215e511c7d4893d24fa24cc3658f312c92401c221932726f624e4c06867f29e65084751933926e94e0649886e9270151a6499861b126e1b5c49e9649086610b4a348f612d5e24e429b8f17207223c47d9957ab0571b5c49e9649086610b4a348939305658faae5c93d12720df449b8a9512622aac7cb8abd223e4154b9e810902163c543d695cb247657a2740cf312722342c6148937233231dcc2991872e2a323464a4e759266592473a8e809de724ccb248ef32986199438f954cad530b8cb5456679a162a5458c8f8f254e3ef4a3094fd2d3e54ac967968120425cac8a996232a7632349cc5601858a5f3a85dcc8d185243e4a398fcd2e2a3254ba3972ca39f30a48e492872c923cc498189351be64e4468590cb233a062c24f937f239e323465b92c1217631e461e947aa1776074b544df3927a24e41be842d257208bc24c922f1bfa37ca779cef32c915aa636b85752a4a5aa41709640a38f3a3c8e34f31af9224faaced1532b3a4eba986c6e328664b9a8cdd68b2ee6466aa75c93d29d624c4a198f48a62f080498b54eba9d624cc30d930c9d875c4c7ca513ba9b2347c89d971d10b23b0aa75d71913825fc4a7589372e321d3c37586df12661b244e08f312176580438486e90dda0d7405597190fca15d4b5c966726ba03f4bd2520d987a3c02b8ad2cb2e293e568ce9472a9d743a4b8c89c12fe1600e8ce92c0a54b4e64a9d962322a65cac81092a5259e54ac8ce97e29df7138c2208efaa1c7))))) (q (q (q (ReplayFast.packedGroup 6 0x5062af7c93321520cac49997c30c3612fc1c48931283257bc09e81432f1e24c419583332f8610f474e55ef887a4b9c86882432bde38ec14f555baf8610f425f83891e0e556c055835d2f8e24cca75818b09363b14bff960728323f847e380471d393f860a190cd039e3f8274ece9d20d546e6aec92e6aab724cc30d9607126153463d687af29a13aae47f88b12d35476e1a19346ac0f1b347fe5547918e4602973cf4125ce52b280ac62d20295ba680995cca00b4014b745099a13224c2a3cc937069624e41be842d045e58b4b1e966d245553963d4871f2ee152c6a5894e4aae355c40c5893f0eca595c7eb893b28f20514b248189030e4fb49888f10aae355c44984e2d897e601ab02ce032c0941ce49986cd2625496e49a893124b641cab06c9312dbe583289bc9370f5a44da8c6c42d0686126c1be822b231a45ec0188e2d1c760eec0938fc72f22551a7eac93f1faa5552765d01f127d43360c390cca09f24e467d904f2e3a342cb8a55ed8cd21994af6509981ee4262962d2d3258941ee49b8c77233241ea72bc68f1cad3b3eb2b86892ba14966a0c933522893b1e37185f51d8e49647678ecb0cc2581c8ed54d1a9a23aaa7edc7631fb550162219404a1b3436449f568f9b6a36ec6de951e9c4724fc03b82cf015a60d40d181ad22295f0e27497c29f1324dc7d48f88a77f467c0ce91172cae475a799c8b11e6538d671a93bea8bf1d9449f50d98eca3eb2c0dcf2330363ad274ed7791f6d55fe499957f1d39437e06e80df052d465eb2b818b232d3a4674889371266437c3d68fc324926034b42882f105a436299ecc3d2fa9405680a86632c0e4cf49e1505b926a3a1c82d57a98f56200c7ec5423a33a5c32a33c9392c0a5a14a3351f99276161449a84bf1c6247e2b53d32f27863c5c2fb96a69e8f4cbc78b96850bda5fecc06912aa893445ca2452119f8e371414b4e139272384c0949210a67324d425f95d0a23324fc48191189c7f24fc34489030eb64692a74d4e9240d5e9ebd39060a54330a48ce94912579613e7c28b2b235a613a9a0cb6326464b34c1493a9165624cc58c91ad2f7e4d0297cc61b1265384e7078e12a75f24dc19f93bea9c34184a7052c5a58a4ebc97c92a09cdb020c0f684a90345396672c8e6d1c7d5f0ebe1893d26720e2483094e11266186c7a382c505a224dc46f8dc90fd251227a3c93d26724184499861b2c925f0c36686bb07125384a6386e325fe372449a9431126e3d1ca1157c3927a4ce41c4927d20c25924a708e031266531cbe1893725fe3724bd4945f1c4624d2bd4c9372c923d1c8f657c38d9a24f499c83892f865ea4b2b91979bfe24d2711d47512654ce699c9061298e538299cd3391c460b1493e906129c2592449990870d9a205c47f8f472b7a465a711d33920c25384711893711be592440b88ff1e8e5a3c34786911de7592483094e1265e530c38f935b12661b347794e23a672388caa189329c47418449a909f16f2592471196cd26720cf4a70881711fe342c5d18b63152a24ccaad86cd2152186cade91b9238a5b84b1b893115566064460952d2c6658e46468c3d2e8e3afc3f497812f964d5c80f960b1de53afe830919d126a427c5b18a951bf22de49c3906f254e4b349d4973b2ab658dc9728c2921f251cc7e691752ad25a2c49991ad16322cacb2494e1219624f463c9853192a47cc9788f3f259e3afcba69153254234849d892c519f210b4117972f26925cf494f4ebfa0c224d484f8b79233a2cac5b18a951f023afcb325339a672427ca93983316f14ce649a9833a06a24caa93d527058a24dc8cc8c7717462a54953906116c64b347118df927525cec8ba903d191a4ca41688c3d1a165924a7090cb270e41bc78093991266556c366861b2c6e5dbcbd68c951e7e5c549678cf92d024084b9591532e9a3e04978974721ae401e4259214aa4f549c803906129c2531cb24906129c23d1c99789370e9e1fa449a86e31212406c49986cd0c364d14c198ef3250e4ce47c1931f0cca5a5aa93d5271c46401c54a8df9165624dc67c919918ee2e8c54a92a720c22d8c96693a92e7645d481e8c3d233a342cb248933163246b494c8eaf2b725f5496197cf206a5d227a3c9370e9e1fa483094e11d233a3c74896a4af9f24dc8cc8c77187a592483094e121965dbc8c39715191a3252803c93d200e0cf424f952d016602c4872954924c6595c49a86e3212e24ca803c9310dd224cc366861b0d75549e49e8ecd89363b32711ce23126e549c8039061058a0cf4a7089330d9a54b4be796390c424c7c3248f46af9f46e416290af2f9e3c7c789927d2b79549e49990a91261401e8038cf9127a24dca939601058a24cc36690af2f9e110c1ca97752a25549e49889332c025924b769526a32f4cbc7795601926e127c162893d126a498c1ca83972c0224dc1628a95254e41845b192cd275a54245d1973b256a24d484f8b79155224c48cb938720de55a46468c791a165924a7090cb12662c6436694352c6e48348348c3d233a5c4cbb78fcd192a4b2cb8a96f51942328cb0c87bb2e8e22a42a087ef220d418683093270ade3c8c798893d126e1ec43f4874f29a648d4bb290df2c5e445c9b7874512720df4a5e5061927a3cc483084e9196e2e8c4cf93271d1e3a248de8e91227e1b2c8ce8a95254e59244998b1929e2) (ReplayFast.packedGroup 6 0x421c46f91770c3658cc7da846508c65f5c49888070dd244b47a390dd0af61ec42a594e49f6b57bc49d927d210e237c7da89330c361a3cbb887652b4e4ecca6086cd292d5306af7893b24fa432c685908723322e8c8fc8b63255a2c647c892cd29824eb4b9d92b3256a40f4ad38c77187a427c499917728ae2de49c3906f2faa53e4b4f8c8d27325f0c55590e32c6e5dbcbd68f3f259e325430d87651b9a5d1c67c9820a76724cc7a5966b2b2e22a429d96ef1f85569eaf7893b24fa205c47f908711be4ab449991772c66186c3b291f903165f0c04190e91262201ca4b86e92112569c89697b51fe64eccb535087a55a5f0c49b90e9126242a44995771a55a24ccbe1927d2bde24ec73e8e850d225dc49af893721d21ba449852ad974647e45b192ad152a4a9c96695ef127649f49218df927525cec8ba8b2b0eca23fc8ce909f196e205c68589331632531c30d91ad210e40d485496e12b7a3bbc94c8ef325fa5d245bc8aab118258ccab4933d1d1e30a4ba390f9187a44fc8de972d28e65a2cbb992f52a76547479f974d271a4b12921c93b11fe205c499861b0d9a494cb7086570c8e1944921931f2d5941260258ff1011a3e849719048a55b4ab430d8932a55b1d9495688071ffa16843ec52ad8eca57bc49d91f916c6427cb268b79255a452467c8cb724fa432c5d18d0b1e0e24c45559323259a4eb4b9d92b5258649dc6469373250253b43ec8c2926124674a30893316324d449c3906f239230f49dd94732d1654ac96797d32c6e438c8bb9311215e52c29b9c76512664bf48fc8ba31266427c5b195ef127659345bc8b1926a24e1c8378aab26464b349d6973b24fa24c49b9804b267a438cb1b92ad256a55a4646914919f232dc8658d0b1852467487c94732d1654ac96797d2a96352c478857d3996e432c61e97d2a6e747e4961818b26e64b9c498937301f603e478393171d7a07448ca8949086e0a62973c0cd2f694dce93e95ef12764dcc7838931262e47e4b2692c324ee127cb66876511fe062c40b906b01524394973906b23f2062c8e980c12f694b9e246911d1f5236fc7be92e7217e3aec0f693c1297602fc05e91950dbe0a748098e2b29860a0499d8e14a5cf4b9c6fd90c2a17f47e40e881cb258e2e8caf7893b2c9a2d8c5559323259a4eb4b9d909f16f24ab495a893316324d449c3906f2ad23c1c9618c8d0eca452467c8cb724fa432c6858dfd187a5f54960952b259e2e8c5559323259a4eb4b9d893119f232dc85f95e505be5262af2cc791e024e64a9d95e52a3a3254b8693bb25fa30a29b9cf0723f24b0c4989277093e062c6da8db71b72010407b94d926e64394b878db51b7236dc9b9940f1e0e57bc49d91f92c9a4b0c6468ba316c62aac99192cd275a5cec84f8b79255a4ad48a48cf9196e49f48658d0b1f5224cc58c9351270e41bcab48c3d2faa50b49dd94732d1654ac96797d32c6e438c2219270ae1f12348e980c12f6950b6499876525fa30a2961d5ef127649f48658d0b229233e465b8ba323f259345b18aab26464b349d6973b213e2de495692b5126e40f47da86910d1e42c48ce8c3d185258448cc8c772f764b0ca9592cf191a4e64a9d8933163250b4777970f2bc944760c5973f1d7224ca8a4d1f909364734a19818b0eca45246e692fd1265373649891f9093647340c5927d085a3af4a038dcd1b6a4bdc8ef911d126607ac1d68eb923ee45ea6e6c42d280e24c49a38fa11e2a4c241a594b522f6480449b928126de0eb46e688df281a02fc0cf51498eca526c40390890fb252d48a49346a4fb49f4a7589310dd21aec3668932a4fb24e47838629257153aea1994eb24fa1d9497e8932a4fb24e424d94e123f247340c5842d280e49f47db92372502201ca2091a71f423c548bd94d9044a02ec05f94a31e39510649c927d29c2510c2168ebd093647e48e6818b268e44a497b9047219a24cc0f58eb908de47dca209702a46f24e41be8f0724fa5384a21849b23f247340c594b5268e44a486689331d7211bcbfd92372e05469e04692f7208e558405f91a70d755106112917aa9d7538449c849b03160df478394eb239a24cca20846f0c36581c75c94191e2a510ca9f822b1f8e37f47a154419bae538275ac2cf2f213bbe5d1984f15561ba48c954eba9d653827b9cb191f0a2d8c59597bf1ee624ccad08eef21c557beaf7893324fa1b347fe55efabde24c2893c9311e3a59ec885828b1d393ae636693f4abdf57bc75c89372862062c89389330c363ad499c876f07123c1c21e84bf0d9a4bf4b7093f511823e84bc7834b1b9258a4ae690132881449e75a83891e0e062c21e84bf2c9224cc93e91c50dda449c854893123863accbce8fa11d42399488d95cd06b210c41e791b89d6b24cc93e94749d7312fcaf7818b1d7224caa20d4b5235e3e8446388c5291a5734790943f28824dbc75a944eac9b1a2437186b6af1f4a040c5933924a13ae630d90a90d9a550c75c893127ea4a047598ea0a3f353ac83055ef83165f0c78395ef23f257bcbc783891e0e12fc24689332f86593449b91772ab624e446f87531b92186c21e86e924f23ff4aa38e57118a1a441a197d7100e4ecc81991130a9615248b59157261e17b4a1594c4a3f33a9449851138dd23c1c88991f91e9a4054a1750339272237c778912d20655e3e49997c32152)) (q (ReplayFast.packedGroup 6 0x4b1c7938fd11bae342c4988aa90dd254bcbdf984f187a40f49e1933d1f765f8cabe8f7b2ef25564c0f8e2f1c9e5d24761971327325c5464a97292e19507ebf4843d086e1104974cba323f22d8c58c8f91259a24ccbe18e3522ee515c9d4973b22ea46b4595893b191a36e46df8f7d258e13a461e903d25d224d4a7b97d52fc6507c37686e912622aac80f80ab1c225efc0238c772e923c04bb79399192a5f6479f96f51cee3f1c91f849b200243340d69004a83f4b1c8fc8b6316323e449668ba312665f0c71a917728ae45d49d4973b207a30f449d92e929ee5f54bf1861b235a2cac6468db91b7e3df479384e91ec65afc498901f1c2255f463b865d1e024e64a0f893b2f8647e471a893322ee17f45b18ba316323e44a2b94f7126a46b45958c8d0e9e36e46df8f7d1e4e36f42748641278619a4a97893115563844bdf8c772e925dbc64a97d9209e3cfc73b918d0fca5d749a787152d45407e8fc893503162d8c58c84e917465f0c4988aab015638441ae97bf18ee5d24780976f27323254bec8f3f1cee48fc1be960ca5d3186c3a78f271212180437186590cc255f49e195ed286e4a0480982a3053954d664a97149d575374374861b0d761b143678eab2a6a3f4c974854b203e3eec45786651fba509484d97a910c65b1c4a5550f8c3655e4a8791929dbf536c76f565999f624e4b7396592b3a4a8a8bec49f22f9398e7ec8e632c3d4b8e7d092e2a5af4a04403910f126160d67e398351e215a060c5968eaf134664bc4569fa9fa5a7abf1cc8d2fc55da67e397689f13020c117963d2ca1393e9408e4e9e134664b4f518798ee461a786ccf92a764b2c73b4f0fa1522aaa73bcd0b127624e467c90cb1ced45a69dd970d192a5474941974d28f64b4c8b48f0f2545499ea9d92832051475e64a90fca69751cc7e657e3a5825f8c8cc934aa05333ec49c893b1a1a40a473b511d98f232348344e5d92662c6430d8e5ca9ef24d45bc94f69c170aa4705530da9da4c32718d281100e536271ac9370106127c162833f1c695a963f494c72d495afea9796beaf6f24ecbdb893b097e050c7185515a1a2062c24f95152f6952de0c594b6aa2b545488e569b927253848bf834b22524e5ab25d64b2d36475aa24d44924cd3b7e6858edea33731e48cd4e77a59e3b7ac1ad7c3015a60d276fcedf254539be6d782c5093e13a40c795489cf739ec7378e769e173c2c7868f089b5b36b46d98f88a07f47e481f5051a3f24142be4d1f92f9224fa951d2a32d024b5aa83d283255a541a74ece9d1261421630d90849fcf3f9ca7057d1afa25f0a887cdb7221d384e70994e09cff39fc82d5605ac0a24e2a21d44329c1488625f9221127d384670897c2a273126c89c893eaa7312fca9c4eb59d6a5f0a77dc2011df543a687497c2a75f4ebcbe157dda0c25f72a41d1f9290624fa7c1cf8329ad428ebb190a2adbf062c95696de9ca3394449f57c3af8624f293fd7a7024649fc79b91171bc1482e8ba903ca1e343c4b2454e9a9d2482a951d2a32041421e16898009e0f33e4b8a5719ae324182953d06116c62a5495392ccae57592486594e0a5474a8c956972a9caf395c49f501fa03e24fa7b9cf73127d3b3e767893e9c474ab4711560da55a583292cd259127d413e956904eac9b593449f4eab9d5624fa766d2ad1d9945569569154ae2b4ab4b8a52a5a55a4a92a3dd2ad28f5466e956919aaf734ab4bdc4f339e6624fac08d2ad30214d969b2893ead034ab4b4053b9a55a4ee2bdbd2ad2f6d400e9569002ad9f4ab4b6755bdab7a24faaa1d543127d3cb69568f2cadeb4ab4b7a5115a55a4452a40d481127d37866f0893ea4fb1d9449f5643ac8624faa5ad4b5127d50a6a14893eaf834ab4be0547fa8fe24fa82fd2ad20bd4bf697e893eacbf4ab4b2f583db07a24fab6ed2ad2db96076956981caed34ab4bb4537fa55a4dfab2dd2ad2cb54e2e9c5893eace759cc49f52aba55624faafdd2ad2bf5498e95692629c2b385449f549ba93624fa800d2ad200156569569594aa934ab4aa454eda9da24fa858d0b1127d4cde99b893ea93b527449f54d5a9aa24fa81dd2ad20754136956904ca4d74ab49355267a55a499ab4dc8f7127d4f3e40f893eaec7209449f564b91b224fa99ac8dd127d46fe348893e9d8f1d6c49f525b902e24fa807c8db127d3e0e413893ea4cb1a3c49f4fd1a55a3f42888c93f126645dc49884e9100e161488892652ac624e47c186e50e9e601c49d8fd1201e496c763870d237d601eb768f56a30f5c34b8451db927e1a443b097f4ad3b60a4555969d1ff9501eb8c893d126608943149145085a501c8ed893d031636a488251dbaffe477c8ed90891261560e84497f29cbb39748c952f3a5e6560c8c397d92df25b9c68596592052601a72bce57266a5d1abd4c57b2f51407e3a9861b0dd2407c2a58fbb0cd6592c36286cf2ec6431489692ad279e23fcb4d8fc31006426c4a5886b2d8d55deb6b9424a3b710b40559407228a476c7db91df0d9a023484495770d755fcebf986cd2d1943c687894e0abdf5c3461e93baa55b4ab449e55e389be578ac22c57b0f626112b84cc8d23325c22bf5d4712fd54c36887948ca44f4a041ae87d8a21f36d46dc910e9c6b38d491352ada55a4c3449a52ada55a5f0c1a192ad0eca57bc49d88ff12665f0c93e88171e0e) (q (ReplayFast.packedGroup 6 0x38d427484bd096e498ca0f84bd2ac656dcb2d893923f25f0c75e89370e9e062c49992df1c6a37148628dc30bda3d548ca90d1303e3c849db94189b874b7c6e197c32b6e0d0c4998e7b1b6a36dca1f961d21b539ee49b91f92f8656dc75e90c525be37146e180af283e12dc25e95632cb60d0c3a79647031624cc71a84e91cf6507c25e956312725f0c75e89370e9e062c49992df0c5213a4235832b23e2603421495b52c1a3bb4374952f0d9a55fa73dcea51cf624c4a0b952f284a07ac792951ea4c73f1ca4f92632a9205b41ca80ad1c464b8473d81eb1ede3f8ab6ad26b222a0e54208841726a60cac6e196d51ede08e496c8f712421431696f8dc52f8602bca0f84bd2ac61d3cb23818b126618a427497e9086e105c931832b2c1a54bc8629424acb747e4be18ebd0686507c0c592df1c6a13a41be849b20023b34b2d9129228a10b425e90cd296e47c47e381eb280e370c72155b7a5be24dcb23941f23f2062c49986291c6a13a4be195b70936400491f8ecd097a0b3c199832b274e4dbc3878715271e5da486694a1232a06b4868840d213260e4c1253a7a3f2507c96f8629126e591cadb8ecd06560ccc16784e9200212f4be1923f093656bc3f2874f031624cc71a8f75274e1eb49e19215271e5da48669195035a434484c86e9304a50947b29838ab6f24dc3f296cd0e9e24cc49c8715115248f4b359137274e56dc3d596c30bda1b3c362956520a63f0a96fd2df127613a484a52dfa5be24dc7dd893320fa4b7c49b861b06fa0e541cb9287283e13a4a33983520fa4a1c96f893706fa13a4a33861b2e320e5cbe1839526e25b8c88b8ef12dca4cac3a78931250238cab71d41f20fa0e5cbe1839526e24a1c96f893706fa13a4a33971903164454ab196e52dc64cac3a78931051e0a54c229424b06b5f44c1a89311fe21ba48968fc320d95c66a0f818b20fa0e5cbe1839526e20df449c928725be24dc71a84e9210e4d4c2308fbb2e324b7c49b908d283e38d483e83972f860e549b8935327d6434496f893706fa24e438a8f1908c211ac843818b250e40ec8fc8ea91eaa24ccbfb88a92b6e3d7c8958eff27c223b48f4887f1e463c547028f412f5224c4b9f87e5121250dc8639084ae335c641a196e500624fac49890d10dd2201c7aa89330c36519c89696eb1f861c4c38e8883248a0aac795827ca10b1c7c84257a992665bacbd4880d1c6d40ee30d8932a5f75b2c49c8cf9219656cc97d507d89d241f42218ba320762aac73391ff23f224cc58c8b63309d47fe8ff91f916c547fe274907d088640ec5558b2b12620d74be180ab283e5064220843723fe38d458c97bf1c9a13a483e97c3088240ec21b941f12620d7405590cb1d7a583461e957d257233e48ce91f90886323496f8c77126e466484a8aab2e0e60a45d1917527525cec499861b235a55a4994874f1a1643fc99e97bb27325eccb8a8c29192a1f94bae934f2ede1b34b5790731d225d248478dfe9c9b24e42158ecd200258340238fc71c9a48b478a81b52ba9399e0c5941eaf675f0ca0f94191c6a434427496df12620d74055907d088210dc84a8d0b23fe4b7c49b919918ee3234bd9941f1d6a13a4be18291008e314461e93bb2e1a3254b8a8cf909364334bb457b3a0d658347db80f92f66399c79b94712b46030c758503b89d241f487f92df207624cc49b97e9088650cc49b861b0dd23d8c8968fc31272201cb66874f2a5e5afc9da87132ac623e493591172b6247b43f387df10ce56a2a19c6e909d250ccad79103126644b47b196d72d7540ee0c5941ea5bf507c27482c525be558c81d52fba5f6455296fc4e9283e0b1496f8395093e498a96fd2df1b5639ba96fd0e915524b7c595970712621ba4c14941f2d9e0b142748ba32f864dc48fc93e512662c645b1934106b60d5430d97bf031650c4c27920b26fe24ec943912d2f721d3ca339576af73507c16291f92862342c49d84e903164dfcbdc97c30106127c49990e91262201cb678c3d067e31e49d78f0126de4474af1893921964a1c8d691f916c633e46468ba3086658548de93992e2a3254bb79749268a44248ae9076abc7578cc1d843723f5578ebe181ed2bc54b7e27497c3283e0b14bd3818b2f724dfc1cb839526e239ec81d84bd0106127c75e92df30753eee8bb8932a83f507c499506d8e9e41b2963d3992ede54d2a0fc9350c361b8c36686ba9c671ba4b754e2b9c5638cc14e56eba25a5baa71ad7c3126638d48bb941f2f8638d449984e90c364b1c49d83891f76201c94e93e7258e24ec1c4941f09d2062cbdb8fd1065641f46e29778a7cf24d49f3957d04865de47bd832b1c7653a4b2b965f255a44427ddc931253b4b1c759893aa58f24cc30d941f2f8638d43a78f27258e24d480d89090c021b8c94e893106ba5de4abe8fbb278657b4a1b925f0f9e1c7c34293690c5e544a94ec9351212406c73f98252dda4a72963d2c706560b341678dbf1b7a5f0c8fc818b1b723e84499861b283e38d479384e928220a6414f957d1c5e609449891271df60e5cb6f907d23e252646fe8e01085207ac0e580f903f23aa49748f2908b226ec3368f410cc5609630d86e92a5e6092963cdbd1b72507cbe184e92ff624e4b9c8cf91b7e47e40c58fa106862e8c5b18b191f224b34499945727525cec8ba861b235a2cac6468e351efa) (ReplayFast.packedGroup 6 0x4802ba7d8292e9e3e12ad9d6e72b664b5495157fb926624f449c97fb283e47e49d08935213e2d8ca59893722ee4aec9d68b792c5a342c30d919d187a3c3c8cc8c8d18ee32dc5d1969d2e7653dc9058f0126525e24a9d91692a0e30a4bb793052c6e2aac87157fbaff65fa4a0f91f912724e8449a909f16c652cc49b917716564aec9d68b7927e646b461e8f0f2332323463b8cfb196e56bcb688aab16324d04b8290e32f7e4ad481e95a126523c04a9597892a765964b84976f17465d229d0c61b28e958b6a598937127258b4a0f91f9093653849d090351f4624c449a96812f1d3c3ea598937127a45dc67d941f196e52cc49b9199191a31dc8fc8b6325763c3ca2b8ba322ea4ea4b9d903d265254ac814953b273240d4a7b920cada31d3c30d96d0a96724e449e837d296653848fc80832c5a126c2169465069608bcb2981272c7a39a449c94e1283e24f42168e6128864c144984e699f5239a471e97eb0d9a465aa59c93929c252cc9c78475233d4e3e1648939127a0df48cf9723271e55028cfc93929c247e4041962d233e24f424d9478ac5b24ccb1695612519384e159804106b23fe2b16d4e101825384b168e131b59397ebb79810ac5b24e4a70893d06fa126c216896503d607b4709893729660d2ca32822f2c5a0b2c093922b1e22397c9c78031050a391c729894909c64ae2709c93929c224f4216837d1266558406980d5292e384c11596531c760a12709d1f9127224f41be849b1c2624c4a7087e91266494c81a89350e9e489ca6c90018dda575478a541fa83e24f2adbd6232f1254ea787cf9126463c3c58d541fa83e13a4adb893b071212fc800908720994006adb893b09d2507c25f900112726034a6397dab01b56dc49d838909d2507c25f9001127210f4499980d28dd5f6ea0f95b7127612fc27483892fb624dcafd91171f864f74be184e91c6a507c96f86292b6e24ec1c484bf23f2062cbed9001127257ec88b9093126e3f0c1a1936f138e1c4ca1f8f171e463c54af990132f4624c494487cb21155e8e40397a2a12724dc7e1834321263f1489b936f0e2a3cf478b943f1e46434479c8f151c12383c7a081a72ac21aeaadbd5b721d224c449986cd292d56dea0f91f903162d8c58c893325be18a45d197c3126e31dcb238b2b2b6e445c83586e9225a54bc75a8aa9309e5efc9a9938f1b8a3aa449b9199191a31dc5d191f916c62c647c892cd12664b7cb23945727525cec75a8aa9309e2cacbdf941f2b6e445cafd906b26a648349cc86290dd244b4a9791752ad24ca483a8d0b218a33e4b8a980719293aa67548f35039e0734749926b222a5d7c20b832b279a0a629a9c93325be18a4374912d100e1d3ca0f818b26a6558c79a93b51bfa3c947e3949f1d9a05a47bc8f6aa6a749ac9a991149e6b47e4be1941f1d5246646468ba316c62c647c892cd1266515c9d4973b22ea55a4994952f25be18a4374912d20ea201cafd8d0b235a1d3cab18f35276a5d247498c3d25ca3b0c67d92c69d6b56dc88b941f23f2062c96f8e352f8602ac75a835d2fa20d74a0f91f91d6a24dc835952f12664b7cb2386290dd244b4adb911716323e44a2b874f03162d8c5d197c31e3236ac9c796ed29ee50948628cf91fe6507c8fc893725be591cadb906b126618a4374912d271e54bc83a91172bf6342c5d18b6316323e44966945727525cec8ba919918ee3234ab493290d9a435c614919d29fa4e64b8a8c952e1a30f49dd54259d52073c0e68e93284a5d7cab193cd24d6105cb3d57d1afa255249358dfd1d5243440d492be9d273a4c2f696a6addb5bb4957580792664b7c31491ad23f22d8c5d198072e924492862d41f126e4b7cadb938f222e13a4be1837d200248fc1d590c523e141ae8fc941f2b6e445cafd8d0b17462d8c58c8f91259a24cc96f89372c8e515c9d4973b22ea466463b818b2f86323471a8931155650640558eb506ba613c86895691d524ca46fe9549271e3714865906b239a2c645958aab2f7e2e8c49991f916c6613cbe189310156507cafd89370e9e31dc0c58e3520d63edc07a8f252a6624c4be1941f015624cc8d691f916c62e8ca869749187a5dbaa99d26b2e7e4a1c30089092a665a928e6d20d1f6e32549cc91cd1e0d55262748fc72a9156de5d191f916c62c647c892cd12664b7c49b964728ae4ea4b9d91750e9e466463b8c8d0c5213a4adb8c29233a5184994965b127233e4b6a8fd108c24a2c555984f29fa4e649658c3d27765c34bd68e771c063724b028ef12d493f46adb965b1272432c67c8937233231dc64691f916c62c647c892cd174624ccb23945722ea4ea4b9d8c2928c24ca48ce941f031613a4be18fd11d4a342c5549534a51733e449c8b191f2224cca2b893723f22d8c6468ba30dd244b4a97980729ee4a2c8658937233231dc8fc8b6316323e449668ba31266515c8ba93a92e76518499494fd27325c54af78c94b00f201c374874f1266180448498072bda59a2a9ad84f29fa57bc9cc9534adab56dcb2d893923f25f0c75e8343126e1d3ca0f818b12664b7c71a84e92daa36bc6d583971bfa5524b6f926b1d520ccc1959563097a073c0d690d11bba4264790943f1c6200cca9793b526de09f49978ed6adab507cafd95b72cb65f0c96f818b1c6a5b54adb965b23f25f0c75e834325be24dcb23941f0316)))) (q (q (ReplayFast.packedGroup 6 0x2a546fc93a9256e24f48ce964920ae5fec65b8389087a380c7f491fd28c247244998b1919f210cc5d191ad206a42dc366929928de531c49a8b79232e5d248de909f097e4ce4bce90f92d22462cbc796631eb23e8ca95958718f247ccac08c8d2c4a4bea701cba32e753cb67968e03206a24ca701c93d031655d425f95731c0624dc3f48dc89e5b24d481a89329c0760a4b2496cd23f2062caba9339127a12fcab997fb1c0610f4314954b1e5a50c420991471f425e3c9bc8fef126658bc3f887e32dd21b34929944b0dbe1914335863f26da3c0c43e5187a30e24dab0ccc8d1f9955d65959829152a2c6494c8933235a552c6149057283e47e45b192bb1bf24ea45d1973b239246749f992b72aea342c65b8c3d277651ccb3190352e925d1c64695872c32325494190fd2e99537e3749253126560a649998290dd2494ac14cba323f22d8c59592bb155660a49d4973b29be24cc58c97bf0d9a186c8cb90cb1d7a1d3c3f48eb90fd21d3c49e8eb323f2417c81a8fef126a4b5c25f95149d7340d46e44ebdaa9630a482b91c9233a30f49dd947329225184b31941f12661b348cb97fb298e32dc49b8c791d7a5c346468cf92ee654aca9d90352a96467482b8c29187a4eecb868c9519f20d2ca0f91f9127a10f430d97fb16c632dc49a9749097e50c4ba38eb920c64ee4ac092f10066343497d97612a15432eaa58c2920ae47e45b192bb155660a49d4973b2392467461e93bb28e65244a3096632ff624ec8658d0b283e24cc8fc86cd232e552c614905716c64aecc1493a92e76467461e949128c232dc9a28ebd126e31dc8cc926e9b9324cc36691970c3624f449a84bf1b923fbc9fa978ea0bf552c1a591f9093e24f421e838920be5f048f896dd303a12ec16f943f293207ac8be97b503c25232b31d663223949be646947a9d7b552c49e842d06fa47e475e834b22fe49bcb1480d3272e59bc2718de6a68b5fec49d90cb1a16507c8fc954b1852415c5b192bb30524ea4b9d91c9233a30f49dd9473196e33e49a2919aa8933cfcba654dfa35a24ca82bd05729bd372649b87e91266186c0c5893d2ff60e2425f8dc92891415e82b8932acdb59b41dd566fa3f2020cb379594af7b30f4bde554baa961fbc73f554b9266595c0c589350dc6425a73fce7f1266186caa5863f1d1939febfd941f1cfe24f4a3a95632ae64c8c49d88f9126622a430d96cd0a8241cc9c8902323c2494c419883d0c8a412a811c6670cd640acad590230ba645c43ed4e7fa64624eca3a893d2ac655cc73f941f13965fecc2391af0e7a1e5c7ae4e7faff639fc49b91f9093e3a2449990710c364c8c78b893aa8eb51d4991893b0e3a404c499861b2a964f0c7dc86451d193ee67dc941f23f25fec73f8e8912664c8c49d975d0c36552c33291bd127a30f48d68b192196342c63c8b63196e379439d8c8d2bbe4c8c49d8933283e5fec73f893723f2127c30d954b1bca1cec80d87430e7a0d2c333866d0cd622a4b66881b0bce412c80688812ac21b3cab295ab204648c48d793d10ed224c490090d4abbf577c83b89311556489cba08ba31eae2cac7c297bf29be4d0496a97491e024ca472f4fb98d9a3ee278bcf172d863a4c8c1554baff624cc2a09390a8eb24cc2a0932312665fec76a861b27221914746d25312654c8e499861b2646595c0c589350dc61b3435f53239cfe24dc499893d0712127c9918e8d2ae6417c88a941f0c3647e4a3a91af228e5e3a746c4bf126a24cc30d94749d133a247465323926624c499184bf2a954c8ea0f893d2ae645b29c8c9330d9a512a73fc93d1cfe24cc9c89323087a523c81a89349d1b24cc30d8e8d0d9a5b0a991d41f2ff624ec8658d0b272230f48ce91f916c639fc4038aab26464b34959893d2e9e4ea4499917726824ad495e8b1916565efc45491ad1262466465b8ba31d5e52ccbea893516f25d2484f81cd2c5a3b0c64697e3254a604467c972d231248f4117893d085a4e4449997fb1152186c38a87e50e9e58f48688f27298e4924839884b2f99462654a946f231646229c8d1f9126648f483897fb1152186c24f9391127a48f449990711cfe201c498843d281652cc49a978f031612fca18808d2f3a52b416f9269079e437aa05c93d087a24ccbfd88a92816545c26e84e3247a47e4838861b1cfe201c4989281093e5924a77804705321b3494681a31eaa07ac8f394151e5e56aaa77d23d2c9253bc8fc89332ff622a430d849f2e463d548395391927652cc49a818b03423fcc839540ba83e48f449990710c3624f473f880712624a043a7940b23f2127c1c494ef2722425413b8ff9008e5c8c7879002a81724eca0597fb126622a48fc849f0316068c0d095611fe64c4aa05d40b20353c3e6fe81a09cff507c7d1523da83e24ccbfd88a90c3648f43f2874f2a2e37943ec87432b561b34a25578f927a5e3c49a5517aff61b3ca8b54b3aff6507cbae861b0e9e52ca803c9331152186c8039072a68b507c65b8cf92a5639dcbc4953aa03724d480d93452ff5552e49a86e3283e24f48b693f12bbe552cab995631cfd537e5d18b1915563e1449991f916c640d4a7b4fcda33a3f329a2d3451e95475eac391d6ae9b5d3496994df254558b661e9712a967502c7ab53a1987a3c02bdecc292f7939f673e8e851ead4b568fc8b6325762e8c90556f3ade6) (q (ReplayFast.packedGroup 6 0x4364b1596c9222e4812a54d10b20f2595cb445119a1e224dc8a5893d1f0a494c49890612c92538492d8fd330020b1c1619721222e457c759843d06ba469488c9657126a516c8689689052e0a7c8858047054a0e340a194ad24060cc41e184b92952446c6fe90fb034a59f470c967ead13494c4989649079a5a22902c123240a38640d25203a4a624c407280e12405452ea7096491fae452c67c90f1174641845b192a7152a389c6fc93a92e76482c63c9405233a30f47fb91bf24ca53dcb89976f2faa3c047c79773259624cc73b913f23e65d1caba94e1303224fa8a5d64929c243648a591bf1f0a43c449b822f127a10b419e964929c2496c7e9883f10962114a61871f26b655ba8a5d6491fae5382713cf8524a624c449e964929c2496c7e98e27126644fe366861b0d755016a709649280a220c442913f1f0a494c498835d127a2aac8308b6324b63f4c54a8ba3229646b4499514ba2962cac71395930886382cb2e963728761b3430d86baa8772c6ca1d941aae7b56ac8f35405927a3e1492989312c92538492d8fd329865014595973d2c9e452ab9ed6490e3a404c49e92531262538492d973ca2972e8c9298aab20c22d8c54a914b28c65d2458d8ff70dc6425ab9ed73d227e0a8cb4295cca89331e4bb797132ee656048f994489f0b53847c2924321e230f48ce906116c64a9ca8496b5185253847a993ad256e4af463c97e1126a427cbf797bd223a2de47c28d0b196e2a545d1906f27765c34bb9953b1e7e5be4ac096db2e4a58da7c2cf8518525ad6bad964929c2496c7e996b520f24994a824f85974641845b192a71f0a4ea465b95091f1a4a64b958c3d2776467495e973b2c225f747c797e49f0b494c5558b191f093e3ea399662ae5730f4b95906116c65924a7092a7152a2c647c793a92e763bd463c9679277653f4b0c572bae5643c463c572ba9c25cac84f8f5312695caea70972b1ea62de2b95d72b1656494c498804b2eb65924a70925b1fa64774b2b8933127a10fc7a986cd0c365274c0b95d124c20f347f8829725021aec7ed8647263e3b2ab95ccb72a762c64b955299963259e2beed19d28e65862b3cd2532fc241bcb3c97dcb02f24d40a292531262012c49e8eb3087e5d6cb248fd32d9241246da9817079a576ab95d75b196e494c498964929c2496c7e9972b127a4a64ab592a322a65b9cb658cf9233a3bd48ee96b524ca5414c2489371d6608bcc25893d06ee10b49298931223e4154a5f95f6b097593c9298aab20c22d8c54a984aa53332dcb278a9525325f84837906116c65c5cb1b976f26aa56028fcc331196d494e8548932a5834b94960952b259e4a8c8a996232a764e6461e8ec29d5755d475551dbaaea476aa2fd57528bd3f4eaba8fd2ac9755d4b2550f1aaea43c293fd57524fd490eaba9243127d4bceaba92f29ee755d47b9530daaea4c32767d5751d9d4366aba90d89c7f55d471f5259aaea49627ead5751fa95936aba964ca77f55d49df4f33aaea3ccab7cd5752df14d96aba9364a3b355d48ec57abaaea5eaaa2ed57528ba24fa8d2d57523493feeaba8ffaa8ef55d4a3b56b5aaea5ad2bc6d5752f193a0eaba8e82a9bb55d4a6e56c7aaea5b1a6d4d5751b5156f6aba95bcaa8755d4aa15481aaea52026f0d5751bc13eb6aba8faca4fb55d493e4fd7aaea3f5aa55d57529553e0eaba8f82ac8755d4b2154b5aaea52d2a14d57528513d4eaba8f52ace355d4b385831aaea60c449f5119aaea44628f1d57523c551feaba947ea14755d48515721aaea5c82aaad5752aa94bf6aba92fcb07b55d4c1e55d7aaea575a77ad5751de95fd6aba97f4a71755d49c55673aaea59ca955d575255541e6aba90789c2b55d470a549baaea526aa76d57529d942c6aba90b0a66f55d499b549daaea5272728d5751ca15356aba94d4b00355d4c00530baaea4c2ab93d5752e4d3b2eaba8ecaa79f55d49e75763aaea5d8a925d57524955d6eaba945ea66b55d499a4ff7aaea3fda8dfd575237d3b1eaba8ec6a4b755d492d500faaea403aaa2d5752a894776aba91dca4cb55d4932551baaea546aa1dd5752c92538492d8fd316f23fdcb5a943b2eb55f86aba94e120c22d8c54a97e1270e3d4c5bc51d7adb6475ab36d66d245555d6aba89310dd2494c4995575926624f4aba9177127a55d48fc89371b5a110c0259277206a24d293bc93d2aea186c98881fd24ee43948228f112662570c09f8ff302f219b47a251f9a3f22d8c9539509152a3234aba9057127a552c61497fb1e5a25f4314817702c605845d189332fc2531c7c693a92e764674b239461126e31e449e941f093e1b348cb8fa9222a558caa58c29233a5cac82b97fb196e40d435d89350ca2195cac78d0b1daa607c61e82a920ca51ea796d5751e5a24d40fe818b2c9224f4bfd844300963bec49994df071245cca048145097e604ca2a95c309ba10a49298ded2ae657fc7f8948f2bb245dca63861b0d9a51bc3238fd906b23fbc49b944b21560a8498494312c5e488cafc8e6b1f52036497554dfaa9630a482b919d283e47e45b192a72a123cb49d692b7126a427c5bc8a952fc24e1cbf79461196e55d4a6f8cf92a5647246468e772a764d2c61e93baa9bf24f41be91a09e5b40d44995461a8c24724bf15575aaea3cb4a6f8aab283e47e45b18b2b27e6552c61492bb3052) (ReplayFast.packedGroup 6 0x47128c2d1852a414e8661e976f233232dca9593a125e642c4ba3566da9c224dc04184ab2c7a59b48615259a9c22c647c88b2b126646b48989815207e2d8c9d4893d1f065d6c7e98c8d0c365b9461e835d27963eac92c83311dea466463b92ff174639747418eef19f6342c905973b2e925f54c018f012ede5e2464a92cb2fb25964b11907b25a65e1caba8e56af0f4a8c8a9913b2e3a6124bc35329a95624cc81f893d0c3651dc87a8ff7196e538463c9315165652ac58c8f91126646b48988ee7302a40fc5b193a9213e2de49c397ef256a40f4646893d28ee10b449b963d1efa4ca467d952b0c3630f45d18e5d1dde5d24780976f27323254a9d951d2cb143d6a708f83085a3f5c840965327825a3c9a390f5216238f4a1e4e839fee3a0c73e94851ff551de49c8ef52eb624e4a3b96571fad51dea709315295624cc49e89391f5a445c6468b2b16323e448d691311dce6054a3b93ad213e59c45b18b79270e5fbc95a903d126e020c63c945f0c36467461e8ba31cba3bbcba497d51e025dbcbf19773192a39dca708933127a24e492d945f0c3655848448f0d087a376ca464e779cee068c8da81cb24a139de8548f0ca4a3538421e9251291a0d641b090fb2c793c36a708cf925963c3473b8cb72fb250647be545fa9c224cc98a893924b633e45958b191f2246b489898151dce186c84f8c3d27f2073c0468fd72cae546c7fb8b6316f24eb49c397ef256a40f4a2f8ef51271517e49b8c7928be32347e9932929c655845d18e5d1dde5d24780976f2732325496597d91cee3ec437686baa95724cca7094ab127208bc49b9315165624f476395d716c64aec5d192f92d3a482c63b8c3d1bb25cec58c8eef1e023c2472e91ad04564674b72936f044a56b467d8c8d2f124664965964d2e925dbcb898c952fb259648c38cb701561b347fe86bb28324002ad6d4e1126e2cac76395d716c64aec5d1969d241631dc61e8939220a5ffcad68ff7275a5ceca7b8f011e12445c09481cd2c9e33ec72e97492ede5dcc965940d29c224dc76389392bae4414bff95ad1fee445c8ed81cd1e4a4224a418135295a558cc24924b191a466464a97d92cb241ecba397c51ee950360d387e92819520ea708f111e3a023ca7095610d761bb40669520a957538498a893d2dca2cac8ce8c3d24b652acbad94831dea3eb48f18b63126e31e488b96731cf24aec117822904464eb45d1973b256a40f4a878db71b76593c0e68f3728e25cfc73690c31e2224cc58c8e5d03d638149e38e25011e186c7779749224232dcbea8f012ede0804bf197731e1a10f425c83cd2c89543e499925b127a5b94a558ef5126e5d6c7d682290446520c88b8c8d23c639e45b192bb275a2e8cb9d92b5207a08bc63c8fd7233a30f430d950f29ee5f5478097e3238a538437686b30dd2376c8688f152d92430caea8dfb1e39376ea70893d240200cc6ed96f3283232dca67835906c253b413e8433085210c4af091e6a99f53849008ddb00823f4c49e910f299e3c342fb970aa957595c88294ab044624dab72d4e11b525b9298ad31529c224f4769893908866024988936f2eb651dc77a8fad1fae24dc88b82232ae25e4c70594e103fa36d497b96c905b604fcbc24e0b9c1607b4a7089392ae25d6c7d69673222e3bd449b8fd324b6110c02597a72556538cb47947121a2539c97193c91e4200ccc0d932f26f210cca404e0ba9c224e4ab8975b1f5a445c77a89371fa6496c221804b2f4e3c547d094e725c63c8490080331c16060cc0d932f26f20d641b095e123dd4c5649e94e1262a60040259311088624cc8bb89372c2e538498a893322ee24dc221980103fa012cbd38e0d2b4a07ac0f692a1085a45fc25596292ae257c405e97ff209236f47d752a1a9c24c544999177126e3834a1f980128ee496c22181fd2ac24a840b0813f030e186c891866d28963f4c7d69079006e445ca6a928f2d914a86a709315126645dc61e8e0d254231e4c0094772f4e2d8c49b8b191f224b349d68ba32e765ef488e81ed03d65e64a1f8083262207f40258fab196e32347d69571222e48ac6df90d11fbe4fe404693991f623c327efd4e1009636fc98897a71e2a5cfc7ef8e591bc653ecb0d55a5a9c24c544998e0d287e496c8bb89370106600402597a71fa63eb4ab894e3222e43446df922aac2f24e4a1e842d2c2e3f4c6df8fab2b4a595ca1494a530855696a70842d2c7a434422181fd00965e9c7c495a51cda07ac8248fb71e2a60dc1868e2f22da3d9a717d4e122fe3f8c05e8dbcaf2753840fe81cd1fbe5354bc94ed3845e3b4c4994f67a9da3d9a6dec36101e541267e990489b7f36fc6de8e2f2bb53836a70925b22ee24dc221980100965e9c70695611fa63eb4bae90792ae2445c76594ed1df25de470595c49c1b5384c00947701064c440fe97a71c1a04fc0c390eb1ea2539a706d4e124b6110cc0097a71f563f4c7d6957129c64aac70681cf25c646baa73cfa129da539a98ac93d262a45dc4995315a9c24c5449c964321b15386a708f5321e224dc49e914b1f0a54f4929893106ba10f4759915f2c92538492d8fd3126a43b486894a924a624c449e914b1d663e148af9061126a4344a2d90f1126e0cf488c835d2a7a10f4a7096491b56050c0c38933295a5a24366861b078612e414b829f24060a9419b84e12d1a))) (q (ReplayFast.packedGroup 6 0x477ea7089330c365f24bff91df2b063c52803cc77211238fc78e89330c3646b458c97c916c62cac6468ba31cba3bbcba49543192a41ecba390891d8e401aaa1cc3d2edd422649990892a8624d2844d089126224dca1c8e51127a50e4499861b21125fcca70893b1ea6130c25c908124ca46fcb2b96b31266414449b893d2ac645e449e55638d9a558c859842d045e3e248bd81eb03da5052ab1d4e12ac646fcbad893d2e7a5d6c30d93cf2f56476480788451096479cad587d2ae7b3b2c3e9973d106e60c477c803722fd5cf6bad861b23b254e4807884510965cf2bf9d4e1126202ac8bc941906ba5fcc78a4f53a9c24204b2b893d127650e449996b320a2422449889370956020c7a983a5074e0f8470b967524a13d4ea708937010612ac8448933213e5d6c78e96b320a22d8c5559341235a3dcc7a98b792872343484086cd24ca46fcb2b893d16562c64bdf97172af23b9cb83971b256a55a4646861b18f2402c49b908912665acc828893128724204366893d0c363fcc86b94e1075a595c49d89370956020c0d1958d236a072c928500ba016068470b967503da074c79d8ba32c6e4b9490697e31fce24ec1bb8fcf2d3217b470f8665241220ec7a6921e9fcf4e64069913f1fce435c36f86eb192a20dcbec91d91e7e5d34a8e8cb7278a42cc2a0945d1e163fb286bd4e1127a034c86b917ea10324cc30d96e0a8735384499975b2d66414449b84ab010624f4a1c965721023f5c8d2956329fd5acea70975b1266186c49b84ab01065acc09481cd2dee3f4c81f943921724efab7bc93709565acc49e893b06ee5bdab59d6b32a8624cab59d09f1e3a2cac8448aab2e0e24cc8d6957916325efcb8d8ee7126224dc63c96b3256a5f247b9956924ce44749fc8e51a9c20d2ca3b5267987a3c029fccf1d126646b45bc8b2b21122aac58c97bf2f922d8cb8b909f1ee624dc25593f9174658da9fcd4e1127633ec6468c79127a4fe49659267205232dc7f38c952fb250647be4fe7987a5dba9fcc93727324fe47f350899266538430d90891ca24d9437489370956020c49e949b100e52d4216822f1baa58a4a1e8e392fd6595c9af5365a9c224dc19f893326ca08bc49b5365a87a4d94a70893d1266186c8448e51067e12ac0419471208e40449a353658dd2595c9af5011900e5d6c9f890110e724d927e5d4e10106430c0ce8fcb21713c7678e8935265a3d4c49c532d9e3a24d47fb893d21024cb48d04f1d9e3a24c449986cd292d3c76a708f1d2cae5e9c49e9177126e4c5449d843f2eb63acc9888db51b6e00cc499910f1c261b3490082a9261a186c1b097f9030a060c9bc8433086243ec77491e6a6235384025893b1d66051421f97a701064c440fe8ff72cae584cb6490d10716571c12393ed228639b41b096310972383cbfe9414a62b53848bb893706964c528bbc93d22ee24cab09d4e1028a07f47fb96572d92584c767808f24fe3c4278ec9330d9a46eaa3bd4ab127a51dc2168f1d06fe594ca70913928ee60544bb8ff3127a3c7478f94ab126640fcbad842d1d963e84a7089330c365a3c36690890d761bb4aea80ab017a56648f28e149f433e84b1394e1268e53b49a7957d2ecd594e7eb965329c244e4a3b981512ee3fcc98a893d1e3a3c7c6d98db1295624cc81f96cd2eb610b430d97f51da24f04b4793471f4253b4142967b006e00ccbf490312a3e5d9c7938e3d2afa50f49a791332c964cd4a6e894b2ba63a543a091e8a27324cc30d96572dc1605649e94771e3a0dfc21694ab302a595c7eb9139245d6056a709315127a3e0c78e8f1f28ee0dfc6d994ab16323e445958933235a44c4c0a903f16c64ea4bad8c8d085a186c61e966d1dea46649c58ba31cba3a0c7778cfb28ca476cbc6920b2e765d24bea980318ee3aac780976f27425e2464a80ab06ba496496597d922764f5c76f4f1da9c24c54a558b191f222cac49991ad2262605481f8b63275224f47c1975b191a51dc216861b2dca30f48828f1d024e0e04b368ef523324e2c5d18e5d1d063bbc67d946523b65e347ea920b2e765d24bea980318ee5d8cb89976f1d5632549d08f012c325f64055835d2596596489d907b29b65d1c951934f22a655f4b1197371d393c76a709315127a5b9488294ab126640fca3b842d0c363c747888f1b2f22377c047950129c24c5458c8f91165624cc8d69131302a40fc5b193a9127a5b347c1975b191a51dc30d96e5187a3fcc87a93cb1f560cc477a919918ee4bfc5d18e5d1d063bbc67d8d0b24165cecba497d530063c04bb79789192a4b2cbec96592c4641ec9699747254642ccc1e91531d2a347468f977b112638da87ad4e128ee25dc98a94ab16323e445958933235a44c4c0a903f16c64ea449e8c8d085a3b9c30d919d213e30f465b90f51fee2de49c397ef256a40f49948ef523322e8c72e8eef19f65d24bea98032a563b0cb8997892a7659648c3963d05be4bdc7f3971d1a164b02994c93d295624cc30d947712ee3fccbad842d26523eb4422956eaa034964a8094e1196e4c54a558b191f222cac49991ad2262605481f8b6327525d6c646893d28ee10b430d919d187a3bd48cc8ba31cba3a0c7778cfb24165cecba497d5300654ac76197132f1254ecb2c91872c7a59d4c07971d1a164b02a80c937287a12acb1e900b2a0242248c2861b0dda) (q (ReplayFast.packedGroup 6 0x4eeca39961929c23234bad951b1fee24d484f8f1d16c64aec9d68b7912662c647c89457270e5fbc8d690a912622aac7b990b31852472473c92b52ad2467461e93bb1f1e186c7418cf912724b2c92d893b298e506496b92010fa619b43669358a98f538449e8f1d16563a0c854951b126646b44988ff7126a427c5558f73216646745b192bb275a2de458c8f9128ae4e1cbf78c29239230f49dd94731cf24ad4ab48f8f191a33e4965925b1276343449c907b298e4664aa280831d665d6c78c861b2cae43447678de10972130cab094e12a36595c7fb893521a239b41a5808312760be417282f32f324f5cbc892f728da3c4478a8db721d632dc0f5835d28a155860d18e5d2ac25d1cafa972d192a5f62a63ccf925963c6449889330c36546c7fb89352cae24e463c93bd192a4bc4a1f94c729c2020c78c8ca11efa419416e95f52f224094ab094caa98f531cbec543fa9c20d2c790943f2fb20bb46504ecfaa3642a44988ecf127a10f485989330c363fdcb2b90632d2a43ca978d4e118f24ef464a8931259630f48ce89351cba5d1c978977d289256cc65b8f81283243b4a9e8f7d1e6e3c4292dd4e12eb630f478c90b31852546c78e8933235a42a44988ff7126a427c5558f732cae3a0c67c89391656496caaa8ef5222e24dc63c8e5106964ef479b94ab192a590c72e95c11f565d1cac0d5b3196e5602859cf1d16563fdc73c951b16c64aec9d68935213e2de44998b191f22515c9c397ef256a46b4854893115563dccab4861b24ca46fc7418939127a42cc454975d24fa34347659597269e14ec61e957d2dde10f4a768f011d0624e43f287151ce21d2a780cc791e0246f488e8c3d126a33e4646939925965f6464a91932edd3b2e93291bf1d0624e4b93930b1d964cdcb9091bf24ca3a0c49c930b21523fdc49a975d1d964cdcb93927d2a36595c49e9505215224c48df9265216651faa82d50529c224c421e901312721c2c78f89331152506487695cd22160e340a19495240e54e471d911721a23a248619677290154168df92652e4e5412b90c9372a8a5c843cd966aafb3538467c89392fb2588cad992d32a3a4a8c65b915328325bc293ec9331d0624e492d91bf24ca42cc30d927d1e9655548ec96cd0a76403c74a902aaebb4994bae89331d9646fc859853b1d0624e449d925b0c365d6c74a955523b25b34807902ba0564e42baece8312725d7449d507b926e46646468c77277a3254bec95b320f6464cba350a9a15224ca879d4e10696020c49a90f31ca224ec7598f1521a2547c97b808d1cda3ec418682ed03f208047f14db79a1a24ec7fb89351b6e36ec7679739259e56dc7164e839266186c741964d12693a0e741900719f65f245b18f1d16564aec58c8f91126646b489893a90c36422494a8c7727e630a4a48919917463bbc8c9973b2ad253f4c29969f2ee64b2c81497d9191a32528c9c9330c36464a9f9d0890fca24cc30d93f30dd24fc47bb87391d961ada9f9cf1d16565f245b193f325762c647c88933235a44c49d48aab26824ad484f8f732ad24a5463b8e83200e33ec30d9089187a3c0464690692f12466496590292fb23254aa19193ac9a397294ad7c91266186c94a91932dc2401c8448ec7127a4bf4b4d56e19266186cb2b96e0a52b4a54a7051939266464c741861b2fe624f28c9c9330c361ba48c94e839266186c8448ec71d0624d4a4b89312ec64b9463b95bd2f9239442558129039a3f2a972d4e12f922d8c78e8b2b25762c647c88933235a44c49d4908917465cec30d8eef1d8e3a0c72e92e522ea55a461e97131d86598c8038cfb2f124b2cb668f831fa646646469763292e24c449e89352ede3254bec96592e123e0465b92f1247e50641ae80ab2e8e60f436696e12b7a44fc85685411d9642cc37686df269e3a54abe8643204e3fb47ad8e1b2bba10ccb6387af01f203ec06680c71fe64a1c7319651088238ac9095763a9c25d8c7428e87292e24c4be48b631e3a2cac95d8b191f2224cc8d69131275242245d1973b0c363bbc7638e831cba4b948ba9569187a5c4c7619663126a401c67d8fd321466124b2b97ff1ca251dc63b83432741525e78e89332112186ca4b91811e6646fca978eab1fa642743d594d0a00f422477a94e1200e24f449d83772f92422471f8935213e2d8c78e8b2b25762c647c88933235a44c49d48b79270e5fbc30d842d22f210f497f955d191a3bbc72e8da923324b9461e97131d865e24a9d97d9196e47e464a832d2106508c63b84ab045e58f49b85007a9c2401c6868f1d16565f245b193f325762c647c88933235a44c49d490891c7e24d484f8b79270e5fbc95a861b127a3bbc72e956925ca323487c94e121125f2471f89351266186c80384ab12763b1c49e9179241a24c4a76910f2dca43448668f0925f943e6614842d045e0d2c87c8e611baa3e54b318fcd1e7e5d34255893b211238fc49a893d22f2467497f91d727b20cd4196910523bd475e78e8b2b2f92422471f8e5d16c624cc30d8b191dde43e465b8c3d23ad4dc6a7097c921a24334882937123bd3c269ec90ed1e214836499861b0dd2464a803cd0d1e3a2cacbe48b6327e64aec58c8f91126646b489893a9211238fc49a909f16f24e1cbf792b50c3631dc803974d1dde55a49068f092f123cfa72ec933235a2d8c5d18e5d2e91) (ReplayFast.packedGroup 4 0x151b21ee46eaa8dd51b1fee24d484f8f1d16562d8c95d93ad16f224cc58c8f9128ae4e1cbf791ad21522aac7b990b31852472473c92b52ad230f49dd919d1f1e51cc7418cf92ee630a461e93bb233a5cb48c99746aee75dcc96594e1216624f478e8b2b1d0624e467c96572a363fdc8548931126646b449a909f15563dcc6148c3d27762d8c95d93ad16f22c647c89457270e5fbc8e4919d28e639e495a95691f1e4ef41a596e524ca5864b9391bf2ee64c2c7ea8ef528ee52ac88b964318f23cdc6468e5d1f563254ba397512b014c2ea8d8f1d126646b485489311fee24d484f8aab1ee642cc6148c3d27762cac5b192bb275a2de458c8f9128ae4e1cbf791c9233a51ccbb9893d1d0624e467c96571cf24ad4ab48f8f277a5b948df961926164994b93893b1a1a323464a92f11e3a2cac741893919f2546c7fb90a9126646b449a909f15563dcc8598c29187a4eec5b192bb275a2de458c8f9128ae4e1cbf791c9233a51cc73c92b52ad23e3c9de91bf2c324c2caa2919924425f647908ecea5e34bc488b943f2a723b3a9decc77277a5dcc965907aac3342cc8ce951b1fee24d484f8f1d16c64aec9d68b7912662c647c89457270e5fbc8d690a915563dcc61491c9187a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088040000800800024000000000000000040a4000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088040000800800024000000000000000040a4000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088040000800800024000000000000000040a4000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 74, 77, 79, 86, 154, 157, 175, 187, 206, 215, 219, 234, 250] 0x4000400088040000800800024000000000000000040a4000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j15.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
