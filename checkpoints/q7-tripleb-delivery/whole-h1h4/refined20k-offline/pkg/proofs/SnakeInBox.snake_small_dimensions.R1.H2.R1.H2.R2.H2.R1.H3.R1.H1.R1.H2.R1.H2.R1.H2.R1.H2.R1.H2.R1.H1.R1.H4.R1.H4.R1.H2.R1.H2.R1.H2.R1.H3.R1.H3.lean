import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13ae6e280)) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2bf)) (leaf 0x5b036)) (.fork (leaf 0x15e2b45582b) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x15e6b5568)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1a233c668cb)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14968b514)) (leaf 0x1f63746d85b)) (.fork (leaf 0x18628c41803) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2cc53897) (leaf 0x110619430)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x176ee62a2)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d88a)) (.fork (leaf 0x1b633c6588b) (leaf 0x12be50278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 39 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(start h 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(prev h 49 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 43 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 56 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 101 [103, 109, 69] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x141e7c4f6)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d42a835) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1822c4578ad) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x168eca29a)) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22644b889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb5d64234)) (.fork (leaf 0x1ae33c63847) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x15369f28e)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x11562326a)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1857032aa)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xea19431845) (leaf 0xc658523e)) (.fork (leaf 0x1de37c6784f) (leaf 0x133e604be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 41 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 52 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 99 [103, 107, 35] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 46 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 60 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 103 [111, 119, 39] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13de74282)) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x640a813024043084)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x108e0a264)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1626bd578)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ca354668c5) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14d693524)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15626c45883) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x20238440861)) (.fork (leaf 0x1722dc4c839) (leaf 0x1358ba)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17def42a6)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844f821) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc2d7e23c)) (.fork (leaf 0x3b0680cd1943104604c) (leaf 0x12fe5827a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 40 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 50 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 44 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 58 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩,⟨(low h 102 [101, 104, 98, 118, 70, 38] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x145e84286)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x10de14266)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x14f8ee)) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b627c4d88b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb9d6c236)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1498e2)) (leaf 0x1ce394718c3)) (.fork (leaf 0x12223c46889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2ec5789f) (leaf 0x11862926c)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x18c7112ae)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xc9d8c240)) (.fork (leaf 0x1a233c66891) (leaf 0x1376674cc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 42 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 6 (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 62 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 104 [103, 102, 72] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13be70280)) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x122814))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x79072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x106605262)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1616bb296)) (leaf 0x1de3a473867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1ca354628c3) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x14c69128a)) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19226444809) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xda19426845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x11161b434)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x17a6ed2a4)) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4c821) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1da3446684d) (leaf 0x12de54278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 39 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 50 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 44 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 57 6 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 102 [104, 118, 38] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x142e7e4fa)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc54831) (leaf 0x10ce12266)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x14e8ec)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x12c828))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb7d68236)) (.fork (leaf 0x1d232462889) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1488e0)) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0x128820))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x116e2626c)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x188f0a2ac)) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x130830))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc7d8830e)) (.fork (leaf 0x378680cf1943184704e) (leaf 0x134e624c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 41 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 61 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 6 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 71, 39] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13f6774ec)) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61dc39863) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12620c09803)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x109e0c416)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1656c3584)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x11a804)) (.fork (leaf 0x1ce35c648c7) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15069928c)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc4d83b) (leaf 0x11462126a)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1816fb2a8)) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc4581300)) (.fork (leaf 0x1be33c6588f) (leaf 0x13e84c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 40 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 51 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 45 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 59 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 103 [101, 111, 71] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x144858)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x134838)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1508f0)) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbcd722e2)) (.fork (leaf 0x19e3346584b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14a864)) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2b7)) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xcbd9031e)) (.fork (leaf 0x1a233c48851) (leaf 0x1386694d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 101 [102, 103, 37] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(start h 3 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 104 [103, 72, 40] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13b66f280)) (leaf 0x1b6354698c3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x72064)) (.fork (leaf 0x1762bc558a3) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x15eeb656a)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12e25449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1aa334628c3) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x149e8c516)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19224444809) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x110e1a432)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x152874)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f899) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbfd782ee)) (.fork (leaf 0x1a23346284d) (leaf 0x12ce52278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 39 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(prev h 49 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 43 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 102 [104, 98, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14267d4f8)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d432835) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1338b6)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1696cb594)) (leaf 0x1d239454869)) (.fork (leaf 0x1b22644a889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb6d66234)) (.fork (leaf 0x1b232463889) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1546a128e)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x13683c)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1568fc)) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xc758723e)) (.fork (leaf 0x3b86f0cf1943184704e) (leaf 0x1346614c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 41 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 52 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 46 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 6 5 (by decide))⟩,⟨(low h 103 [101, 99, 111, 119, 71, 39] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13ee76282)) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c436869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x10960b414)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x14c8e8)) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ce324638c3) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1468dc)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15a2444688b) (leaf 0x12781e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62f45d89b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x154878)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16629c51883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc357f2fc)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x130e5a27a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 40 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x146685286)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x10e615266)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1706d929e)) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbbd702de)) (.fork (leaf 0x1b633c668cb) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x15aeae292)) (leaf 0x1e6394718a3)) (.fork (leaf 0x16224447889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17e2dc5789f) (leaf 0x13783e)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2b3)) (leaf 0x5)) (.fork (leaf 0x1d22a452889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcad8e240)) (.fork (leaf 0x1e2344678c9) (leaf 0x137e684ce))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 42 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 54 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 101 [102, 103, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 48 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(start h 1 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 104 [103, 100, 120] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x141852)) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x610a212422843084)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x107607262)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x161ebc576)) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2644b893) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ca334648c5) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14ce92522)) (leaf 0x1b632c4d85b)) (.fork (leaf 0x11e23445883) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a839) (leaf 0x111e1c436)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x153876)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11e80c)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x13d8ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 50 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 44 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x145683286)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x106a0b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c456891) (leaf 0x10d613266)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x16ced229c)) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8d6a236)) (.fork (leaf 0x1d234464889) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1576a7290)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x11762744c)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1578fe)) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x120810)) (.fork (leaf 0x3b86f0d019e3286308e) (leaf 0x136e6627e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 42 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 53 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 47 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 119, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14167b284)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x18620c21803)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x10a60d418)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x165ec4586)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb4d62234)) (.fork (leaf 0x1ce33c638c3) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14785e)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15e2444788b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15587a)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11f80e)) (.fork (leaf 0x1de33c6584f) (leaf 0x13365f4bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 41 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 51 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 103 [101, 119, 39] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x148e8a288)) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x10fe18268)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x173ee02a0)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbdd742e6)) (.fork (leaf 0x1b63346588b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15deb4294)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224446889) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be35c678c7)) (.fork (leaf 0x18e31461883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2bb)) (leaf 0x4e01c)) (.fork (leaf 0x1762bc568ab) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x121892)) (.fork (leaf 0x1ae354698c3) (leaf 0x1408d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 43 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 55 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 101 [102, 109, 69] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 49 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(start h 5 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 105 [106, 107, 97] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13ae6e4da)) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac2682d) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x63e)) (leaf 0x5d03a)) (.fork (leaf 0x1762b45588b) (leaf 0x105603262)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x15eeb6294)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x19a324628c3) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x149e8c288)) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13224444809) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2cc53837) (leaf 0x110e1a268)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1776e72a2)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbf57723a)) (.fork (leaf 0x1ba3346584d) (leaf 0x12c651278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 39 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(finish h)⟩,(filled h 28 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 49 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 43 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 56 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 102 [101, 110, 38] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14267d284)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1942a835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x15222414809)) (.fork (leaf 0x1622bc56891) (leaf 0x133836)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1696cb29a)) (leaf 0x1d239464869)) (.fork (leaf 0x1422644a889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb6565234)) (.fork (leaf 0x19231c62889) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x153ea028e)) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x115623444)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x15687c)) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2b452825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc6d8623e)) (.fork (leaf 0x1be33c4784f) (leaf 0x13466127c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 41 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 52 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 100 [99, 98, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 46 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 103 [111, 71, 39] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13e675282)) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14c868)) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb255d2b8)) (.fork (leaf 0x1aa33462845) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x14685c)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2ec5989b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e6f52a6)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc357f23c)) (.fork (leaf 0x370680cd1943104604c) (leaf 0x13065927a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 40 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 58 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 70, 38] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x145e84506)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021f43a86d) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x10de14426)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x16fed829e)) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba56d236)) (.fork (leaf 0x19e334658c3) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x15a6ad292)) (leaf 0x1e6394718c3)) (.fork (leaf 0x14224447889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2ec5783f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x18ff1862e)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xca58d240)) (.fork (leaf 0x1a233c66851) (leaf 0x137e6827e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 42 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 101 [102, 103, 97] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 48 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 63 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 104 [103, 102, 40] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13be704de)) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x122894))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x106e06262)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x161ebc296)) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2644a893) (leaf 0x12a824))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1aa334648c5) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x14ce9228a)) (leaf 0x1f636c6585b)) (.fork (leaf 0x1922a444809) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x111e1c268)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x17aeee2a4)) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f891) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc157b2f4)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x13d84a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 39 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 50 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 44 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 57 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 7 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x143856)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc48831) (leaf 0x10ce12422)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x16c6d129c)) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb8569236)) (.fork (leaf 0x1b234464889) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x156ea6290)) (leaf 0x1be35c6785f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da394568a5)) (.fork (leaf 0x1822fc5b8af) (leaf 0x11762726c)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x15787e)) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc8589310)) (.fork (leaf 0x3b86f0d019e3286304e) (leaf 0x13f84e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 53 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 100 [104, 108, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 47 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 6 7 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 119, 39] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x142854)) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x10a60d264)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x165ec4298)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12b826))) (.fork (.fork (leaf 0x101153) (leaf 0xb4561234)) (.fork (leaf 0x1ae33c638c3) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x150e9a28c)) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2b44680d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x114621440)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x181efc2a8)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc4d82302)) (.fork (leaf 0x1de33c6588f) (leaf 0x13365f27c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 51 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 45 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 59 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 103 [101, 119, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1448d8)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1348b8)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1736df2a0)) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4)) (.fork (leaf 0x1b6334658c3) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x14a8e4)) (leaf 0x1d2394718c5)) (.fork (leaf 0x16224446889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2023045e8a1) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2b9)) (leaf 0x87)) (.fork (leaf 0x15e2b4558a3) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x121812)) (.fork (leaf 0x1b635c6a8d3) (leaf 0x140850))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 55 6 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(start h 4 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 105 [106, 107, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13b66f4dc)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10616d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7506a)) (.fork (leaf 0x1762bc5588b) (leaf 0x105e04406)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x14b8e6)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16626c49883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ca334628c3) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1458da)) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15226444809) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x11161b268)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1528f4)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f899) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc05792f0)) (.fork (leaf 0x1ba3446688d) (leaf 0x12d653278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 39 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 102 [104, 110, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x142e7e284)) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0x124898))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc56831) (leaf 0x10c611266)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x14e86c)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22844c889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11b806)) (.fork (leaf 0x1b232462889) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x148860)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15e27c4788b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1368bc)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1887092ac)) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c)) (.fork (leaf 0x3b86f0d019e3184704e) (leaf 0x134e6227c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 41 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 61 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩,⟨(low h 103 [104, 99, 111, 119, 71, 39] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13f677282)) (leaf 0x1e635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1656c3298)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb355f2bc)) (.fork (leaf 0x1ae33c648c7) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14fe9828c)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x12789e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1548f8)) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c629c51883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc3d802fe)) (.fork (leaf 0x3b06e0d019a3286208c) (leaf 0x13165b27a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 40 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 51 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 45 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 70] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x146685508)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc59833) (leaf 0x10e615428)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x150870)) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbc5712e0)) (.fork (leaf 0x19e3346588b) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15b6af292)) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a224447889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x1378be)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2b5)) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xcb58f240)) (.fork (leaf 0x1a233c64851) (leaf 0x13866927e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 42 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 101 [102, 103, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 48 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(start h 2 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 104 [103, 100, 40] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1418d2)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1328b4)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1626bd296)) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb155b2b4)) (.fork (leaf 0x1ca354648c5) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x14d69328a)) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc54839) (leaf 0x13583a)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1538f6)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c48821) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11e88c)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x12f65727a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 50 7 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 44 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x145683504)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c456891) (leaf 0x10d613424)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x14f86e)) (leaf 0x1da3945686d)) (.fork (leaf 0x17627c4d88b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb956b236)) (.fork (leaf 0x1d236464889) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x157ea8290)) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x18bf102ae)) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc53827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x120890)) (.fork (leaf 0x1a233c668c9) (leaf 0x13766727e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 42 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 100 [108, 116, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 47 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 62 6 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 104 [103, 102, 100] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x141e7c284)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12222408809)) (.fork (leaf 0x1622bc568a9) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x14d8ea)) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644b889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb5563234)) (.fork (leaf 0x1ce35c678c7) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1478de)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da3345688d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x114e22442)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x184f022aa)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x11f88e)) (.fork (leaf 0x1de33c6384f) (leaf 0x133e6027c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 41 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 60 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 103 [99, 119, 39] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14968b288)) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62ec59893) (leaf 0x110619268)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x151872)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11d80a)) (.fork (leaf 0x1b633c658c3) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x15e6b5294)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1c631c61883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2bd)) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xcd593242)) (.fork (leaf 0x1e635c6a8d3) (leaf 0x13a66d280))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 43 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 101 [103, 97, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 49 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(start h 6 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 105 [106, 107, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x231426a88c6955b0c6c2b083189557125c24c85149553009427e4a8188ca2a02553c6ef0e092a9639c810f0e752a8e219856508592a8604684fe953f140c17e836694bf0e7c2598a5e953b10cc2b384309537045c2814a8186f22a0254cc5070aa607d254bc1cf0a0d2a560e78504952722dc4e788b89523150c08b4a8f93062982546c4ff0286023a545c4ff0a56022a544c4c10aee131a543c1ab0a9e069a528ca51053213fa542c817104d273643389cd10d12a0e4688a8293a3274446d4a8393a22362540c4e709e529f653e82be9357269c4d583ca94ff140c08c854114b129f62b082c094f70c8418d4a7986420c9428a4a77912607a444a4a75879a16041e549d191aa274446b4a73867e0cf44da4a69882a29a2538c3630aee0d9a537c501081e292c26f89a3069626444dc4a6d931626e2535c33b067226d2534c4131369299e1898571062929964c489b894c710c42c3842a94c326b44dc4a5f87ce16041f24a5d8722133423f4a5b8232140a52cc1150a05295e19a850894ab144c4e8822e94a70294171850494a3018414d8500949f140c09f811e949b26e451f839707d128e60b78a38934710a44d1842e9497140426f8344949313f4093804f00ed291e218857f085d291628484c50b121302521c4fd00b2049c03b4a4188ee11e44da4a3f87e20fbc4dc4a3d84b20fc41e84a3b887210f44dc4a3982d626ca51bc05f01f928d618e856f062d28ce0498095136d28c602f84df0a0128be5158a2d832a064c4d94a2b82da27e2514c189031626da513c8f31205278e4f1879c944b278c3cd4a2393c61e62510c9e30f2d287e4f1879493ef27dc35a4a1d93ee1aca50dc9f70d6128664fb86ae942f27dc35649db93b61a9a50ac9db0d49284e4ed86a29423276c3504a0f93b61a7a4efc9df0d1128364ef86869417277c3424a0993be1a0a503c9df0d0127964f2862e940b27943164a0393ca18aa500c9e50c5127c64f8861093d727ac30049ff93d617fa4f6c9ed0be527864f685f093bb178c4ee89e10ba927f64ee85d093f713d405349f9836a06a24ebc31d0ac60c6a4ecc2e90635279e16582cd0a2924d649a89b293c71e444e0879293bf19f44df867e93b71a6c34e82ef015e14024f4c68b0a621a324f7c6b706021ae24fbc6a9138e1aaa4fac63313ea27cc4f2866513ee1884317863f13ea199c322864e93ef195c32a86170a5a18624fac9f513ee279431889f30c4627bc30a89eb0c0e27a44ed89df13c6279c4ec89d7120223fc2cb49d793ae16924ecc9d90b65279e4f385bc93c7278c2e549df93be176a4edc9db0bd527a64f485f893ef18cc32149f58c8a194a4eec9dd0b7e26ec2e049dd93ba170a4f2c625138a189a4f9c9f113de184a4f8c9f113e627944f089dd0bca179c2ef85d30baa173c2e189630b8127ce4f685f493e327ac30149ef93de27b44f485f693df27ac30249ed8bda270c2f749eb8bf626f42fe49e993b627942f449db93be276c2ec49df93c6277c2e449e393ce278c2dd49e793ce27a447f88fd0b2927a64eb85a293cf27642d849e593b627842eb49db93be276c2e349df93c6277c2dc49e393c6279447e88fb0b2527964eb85a093c727642d749e193b627742e249db93be276c2db49df93be278447d88f90b2127864eb859e93bf27642d649dd93b616d44ee89df11ee23d42c649df93ae166a4eec9d90b51276e4ed89dd11f223dc2c749dd93ae16724edc5ab13b313e42d349d789ea16624eac0090aba002a4e9c0090ab6002a4e8c0090ab2002a4e7c0090aae002a4e6c0090aa2002a4e5c0090a8e002a4e4c0050a4a001a4e3c0050a46001a4e2c0050a42001a4e1c0050a3e001a4e0c0010a3a000a4dfc0010a36000a4dec0010a32000a4ddc0010a2e000a4dcc4fb09ee14424dbc4f909ea143a4dac4f709f614324d9c4f509f2142a4d8c4ef001526be276800a935b0ebc00349ab875a001a4d4c3ab000d269e1d48006934b0e9c00349a3874a001a4d0c3a3000d267e1bf8002933b0df4001499b86f6002a4ccc2f9000d265e17b8006932b0bd4003499385e6001a4c8c2f1000d263e16b8002931b0b54001498b8552001a4c4c2a7000d261e1528006930b0a8c00349838542001a4c0c29f000d25fe14e800692fb0a1c001497b850a000a4bcc281000d25de13f800692eb09f4003497384f6001a4b8c279000d25be13b800692db09d4003496b84e6001a4b4c271000d259e128800292cb093c0014963849a000a4b0c007049600124afc007049200124aec007048e00124adc007048a00124acc007048600124abc003048200024aac003047e00024a9c003047a00024a8c003047600024a7c003047200024a6c003046e00024a5c2330011252610a8008928f0594002494582c600124a1c151000125060a78000927f0534000493d8296000249dc149001124e60598004926f02c40024935813e0002499c06f000924c60368004925f01ac002492d80d20012495c067000924a60328004924f018c002492580960002491c049000124860238000923f0114002491d8086001248dc041000924660028021000d245e002801f000d2456002801d000d244e002801b000d24460028019000d243e00080170005243600080150005242e00080130005242600080110005241e000800f00052416000800d0005) (q (ReplayFast.packedGroup 6 0x20225d0c7f910152e7e50487e693c71d844f14b9d8ec6278a5cdc7370e952e6639a874a941b1cdc3a64a0b8e1a1c7a57fcaff0df9280e57f86fa942b28545018638942b18d43254a2791ba289a50ec8dd11c12c4658886e493db2c443714aff96222bfc3734a1994321b32588cb1113da287450a8a0b141a1a5a588ca190da12bce50c86ce944f237c51349d191a62742557c8c3155d2c8e4608b229527229454949f191462a4a4f0c8a113c127fe42d89fe95eb216457a49cd90ae27344f88860939b27344354a098f5a2822508c7ab1421284e3d48a1295f71e9450d4af9943e2be457d87a315e61eca57dcafb0f812be657c87ce93c71dcc4f14a258ee22892511c76f1445272e3b58a20943f2e5c50f89cb0ed22c443bc49cb93961e1a5cbc753172b1cf45c9c72717231c4457ec70313fb1bb4503c6d9141f27bc3634a178cde2bba4f7cad713de285c507868f0cda281a4f7c9ef0d752b5e32c8af78c6a191a500c5cf140127ce2e68a00944f289c4f98af711d127ce4f988f0944f289c56b8af711cd2b5e4f988ee95272a4c45a8ad711592a4e54988bc93c327844598ad71155278654988ba93ff27fc4f8886493ff27344374af595ea27c44314af5939a21b2504ca0915ea2bcc3dd4af595f61f22504caf90fad28465088a0915e61ee2504cafb0f8d284657c87d49427284c5088af30f6d284657d87c494272be43e94a1b9436284c57987b494272bec3e14a1b95f21f424f1c9e314362c443c04a1b93961e3a512ca2514362c443bf4a1b93961e32511ca2314362c443be4a1b93961e2a510ca2114362c443bd4a1b93961e2250cca191436282c3498a12943327bc35f4aef95de28645088a090d212bbe4f786bc940328045778af513fe27844fe8afc971f22bc10788b0926f24dc28049358a0e13ac28181f5018e24d2563c9bd00be2b1a5c6c9c1077e0e741c04a058a0602ec5024b1d836e2c725c5c1b7099a2c725c4c9bd05160a22573c31f15cd2e1e4de804f00992a060758139018a0482566cacd0a112afe28080ab157d27564ea8a80970b08444ea81c704692e0e2818a9b0a72046a545ca8b154129c65388502970327140384b7f869214025bec34b0a012dee1a3850096f327041c049cf939e12da5bbc4810a092dd64e483b096e701dc27e4b7186ca140a5b7c3610a052db64e1828296d726f40264b6980f613f25b3c07309f92d9603a84fc96c701e427e4b619376008a5afc9cf042d2d760fa850696b726fc16c4b5981fe14025abc1010a012d56081850096a712142824b51890e14124e9c9d309e12d3e2608508969b13142844b4b897a14225a4c47d0a092d1e2638508968b130c2844b43897e14225a0c08909fd2cfe08d8502967b04742814b3b857e13fa59cc2c309fd2cde15c84fe966b0b0427f4b33857613fa598c3670a052c0615e84fe93d70d7c2814ad18a0a12ac5688ac09417282c4f586730cea19ac334864509fa025c32a865b0c9218cc58049eb93d61914324863316012cbe06d8b2d82720482595c1bd08a606aa594c6e9064e1baa52eca5d0a092c9e0ea89b2964b26ec1db826b04a5276618f89d895fb2bf42f04aaf955e232a591caaf119127ae4f5866095eb2bd43064aef95de186a590c0e515d52c7e07a853301f12c760de8b1b8722108a58cc7fb031a1ff2575c9bd032a2baa58bc739069a1cea58ac839087e20ea589c32b01b226e44e489b696231ddc4fa8774961f1d1c3a487390e761cb42a28724961b1fec1f987fc96170d142804b0980e613f2583c1db0a0d2b9651f8ae513712c16280810702052c0e28082971495277612b83cc93eb0dcc281813d028214041bb84fe940b140c0948a9a93cb0a5c15c49df85da0c4a4edc0bb153527de4b88979079527a64dd825295ff2bfc4f489f713b6283434c89df13ca18cc502863b0c8a19324f2c64513ca193c33189f50cf527a64f786c295ff1b543698aff13d21b1257fca0d0d2a285450e89ed93de1b02506ca0d13da27ac3318aff13ca19424f6c67913d6197c32a86570cee19ac297866893d72bfc322864c9603280c31b4aff9406281431e4a0394062bfc58089eb13da2bf44ee4b0195ea183a57fcaef0c392bf62ee826f0bbd272e3c189cb0f092bee3de89c90f7d2be63e583b90f9927c64f884ff10ba073442f49f190ba11b442f4ad795ae141445384af11512b5e4538ab511512abe55788c715ae2312557caaf0a112bde47189d311c927ce47589d511d92796502864113ca2bbc4f98620940b281457b8af513e12bde577861e95eb182427e805b0c152bce3d783a10f612bc607e850095df185c528861895db1fd440288070ff61ff43f7854d0fd52bae029804c95d30e3c2114ae785d20c62572c38b07a92b8e44981eb11292b8628284830af6121256fc4ff1306262415d4add8322063c4db4adb8a1212f42c284c495b304142804ad7843a2b56568850495a70dc415c4ad189a2087c2844acf81ba037c4d94acd899a11bc2634acb83ee07fc2894ac9946626dc016807c958f037c0264ac583f208042894ac38722114c20384cd0839260627f82bd13020ae2560c47f0a092a3e2198a8f08512afe0848102926f03f40808937157b042c4db4abb80b201ca55cc893092a225255bc0f30a5203da55ac1fd0a0d2ace197832d0a292ac61dd89b4955f) (ReplayFast.packedGroup 6 0x245c60484fc96ff1fec2a687fc95630ef45584b7d96fa15b45bf4c7b98f613f2652c5010e462c5c651c72d0e85285e27e8645142d2fde6418bf6982b28cc60a4abd82122af255dc4fd036e2aec27e4ca18a0a0b7c5604c9f863e0b9c18d4c9d8a022cec4c88a649497140414a833b1495326e206841113692c3e3a48b0f0e461cb253eca7d09fd2b3626d8acc993307b42894c9785fe2c92536c99116fa29b42164c95990621fa649c0591585324615b82b51369323e22f8428991b0dbc5854b7796ee1412645c0351515322602d84fc990f313c4e189b696ef2ddc2b58b5096b300b462b4b558a022d542958b5895f304c407849a9961a20024bac3d512ea26a44dc493981e224e407a4a17942a285c625865495e728b45fd4bb1855e0c0c13489a697e7271c4dc4b8f971e2fca609cc131761273660989cc93e727cc57949cb9822272a500c9f31822280457c87f0942730445094b9393e628045c9875a942330445084b9f98222e7a4f6c9f313d928664f98a1893df28044f989ee962327cc5884b9193e628045c84a1b940227cc50d4b9593e628045ca4bb5940227cc5c98754940f27cc5008a06941f27cc5008a0e942f27cc5008a16942b27cc5008a1493fb27cc50089fd0e5d282e5018a0a93e32e3c4f84a93971e2a4a4f0cb8f13c1314e6298bb49767314c5d94af598262bd24ffcc1310a227fa642cc5310e5320e6298874990313f404a802b16d131fe06280c7136531f6552874698f72d8c2938b7298f30e7460c4c778812102c4da4c7589ba30ee2668c3a98e70c442b5830a98e31ce4089873a98df142419a84df169531b626f8c6b852210b25c1c503024e2e0a634ca5305c203e259ec503018204dc59e4c679126313c44a4c658a0604e459f4c63940227cc5078b29154d318610180bb18bf15545ae4c5d8782316e22f845098b3016402d841c98af13f45b2852916c52bfe02a810b01f12c6658c87ef0fb21f7a628c3b3076e26d262ac05909f9280e4f98a0318aa1b5c6168c5115fd31564f68afe985b30b43624c538a0e077443849f38d16294c3464b8f971e141a500ca0104b627ca628ca1916212aa60188aa916c1313e25284a3137131361c1839516f1312e33580970cd1268615682b1136926964d289a1086531260138b60988f13f40df809d16e52cee59d896b166d31161cf84909887140c060813f14fd2ad62568ab50a0931065598b6c93630b1c1628514930b26144d84c3f8a0604a405d8a5a97f328fc5fc89b8987b0c7c17389d6981728fc6054c3b88de2d3a615c4db18552ef602f8bbc970f2b545c3804f01f603d252cc503026e296261cc31f137130de26f897f852e10a24c2c98512fe2cca50ac645142930d612d8b66986728fc5f44c318fbe1fba617c893094a225248dcb7312362d9a616c6e901a61baa607cc0f0a0130ae51d8aa3148e0e6414789b8985310f4147842e984f21f44444c2586a226e2611c39309ea05624b6c9df05da25b2610c6e906561baa60fc70f0e2d307639c83510e7526465be89911615306e2118987083930661c28b78982f038c07289b2982b01745c04c1390a6116c42a4c118f3e0e4c3d04c0f852210bc4c58b7c981b10cc4c1842892db25b418d4c0b93722b941c5855f07a526c656f84209337266c4d88514981319ac3348099013626da5adcb5b1369301e06a8b5e980b26e451d83970869300e418883e9803140c09f8a59818229624b4c97112d22cca5fecbfd147610ba5ffca3f13720e5c1f54bfd8ace0a445f34bfb836e06a25fcc38d07a125ce1848973061d28f62558a3c97ef21fc445889697eb07240d34bf393e227844e88b23143a2a0c5134bf192de25e45994bef835a152c0d44bed85f60bfc4da4beb8e2e1cb25f4c3cf0af20f4252fc26d14bd299627f8297085e268c5328b3a97cb13fc2348be497cf28ec4dc839708652f9627f829704da2cda5f1cac1132a2d4259ccb390aca2c024bac3cd12ea0f525b8c503024604cc59f4ad5844a2b525abcb590a6a2d5a4f5c9eb0ae62dc25f0c307060a26d25efc0b913652f762588325062d247e09b8120934f095c4f44abb804e2aea5a9cb53134e2b025c6c4711719247648e891f16c52f6e09380db02412e261468b8897b305b45e84b8d87122e32593c1d3164d2aee27e812d15752f5e09a81450a252f5601380b516c12f4e06780d1136d2f4601480c316c12f3e0ba817713652f36239847513692f2e2398bc987362de25e3c81d105d2f163ff881097871f6c3f64afb8fb61fc24e5c9cb15f52f0639f8754977f1cfc3ad4afd8e261ca25cbc7130e5d281e503870493df27bc3704a1f8d921b8250dc9ef0db5288636486da95f32be45108a1b143e1e9a57ccaf90fb928865ca8a21172e1db25cacb93172a1d5a5c9cb9117261d025c8c9fd17221caa4fec9fd15fa1c524feca0713fa1c1a503ca0f140e1bc2507c9ef141e1b724f7ca1713de1b2a5dec9bd00a203b40264b138652035c5894aaf8a060c1c1b882af06bd2bde0a380a895af08b40ae4aef8462056a50aca150cb62bbc56b8670942f285450b8af70cb92a4e5498aae93e327c45574bbb911e22725dcc89111352ede447889a976b21dc4424bb390ee220a5d8c84f13fd2ebe41a8844975b20dc4214bab906a210a5d4c81710512e9e40c8826974b1fdc4044ba38ff2))) (q (q (ReplayFast.packedGroup 6 0x2e5e3878717172e356a6b6c09716e535ae15a8d6697531c3c5c88d1d1a622ed2589cb130dd1321e4498c8711292846130831699db255c19c8cec973b2e7450849e393c628425cfcb9d173d28764f18b9e93a3274450e4d339a662ea26b4cd33104934de699882293db27b469b4c5398a634da512c75f144934d637a8d349a172a1c6854ca5999201da5e4c3fd179128365068508998b036c6624bb1876e2ec24fdca5313f5357e6af8ca493bf09ac4ef4d6788a6316a645c4ff012a322a541c66b0cd22a0c6044c8d8a020a5c64649cb907e20ac4184ac780a62b1a5dacbb51395265e3a18bbe9abf357c4cb4a23905620b25c9cb93144535960db8a2d17dd358e5538b969ac333a462b4d39900634e26afc7431abb2c5c3924bc19782272a541c9c919d13046608888a978335345e04cfb8ff61ff467d8a82935326a469c4d5b994a2a943a14b058a0204d45824d598eba28926abc89319fe22526aac6f31a692c4e58986ea9aa7200469c4d5181f603e26a7caa70e3135365538afc9a971f843f74d2f900234e440f4aed899a2bb2652c7190e4632943968d2e9a9320b44e64b758eb2288a5cacb9513952ffe51d8bff137228fc2be838b16e9351e1c884cd1835313e4498c4f1129351618f82df06192f4601c8bd09a870aac5c44d41824e2cba5e2cbc317892a2e5198a8a9a7f15b418b4d3d80ba26da635c43d18d534ee6928335153604942814a01838a06c40d54c6387f62ff25e4c38917912b660838ad895db0e4420e4d2b87122f2a4bbc22b044e2d1a4b5c96b12ee0c5a496c45f12592a0e1fb89b896472c8c5414d299a5234ac5764d279a4e18cc6314bc59a522f12588cd270c662c445004b938c66349c5c94ba99a522ea2542cd29150927be31989ee972318cc6938b90943718cc50d4b958c66349c5ca4bb58c66349c5da4a078c66349c5034a0f8c66283a50ac63314292a9e6938aa693fb349c31989fc9417349c5054a039a4e280c386872093a334ac4e84a839a562a0a69ccd29102534de693870a9a6b349c3844d339a522052698caa50e45313e67f89c5189d34be3a2870f15f92efe5df8a229a130e446844d2d96fe1faa695c8cd1996233a694c80d0806203a587c733161d349e37f8d250e0131f628087250e6231f2692c0e90a060cdc07085009a4706e40d44d21992a222a68fc3bf078226d25efc0bd17bd34765e089ca9a371c3c552871719453466070857714b1345e335866905a60b4428a4d15839206aa689c63309fe195c6258a0e9a232ad45ae4c9b936a326c5bc4d0f957a2b6250bc633142d265e38c872d132d343666687f29a1706ac0d3845b082e108a684c4530845341e1018b5c9a0b030448f4d039912016420f4b3b947610942138b3a9a03294c0518ac0971f070c0d981aa93b7140c092850301ce276a5fbca230e861d6256ec7fb15ba1ff2511cb111445272e58889ca944b2c445124b9d96222e724f1cb1113c52e9e28484d307fe2d3a576c7df0fea2bb45d08815174e208c5d58831125220fc5db8cb317ee2e3a60fc747161e2c5c60f4ae5947e2b9412c8be8930f261c20d841912e933fe0f781f1136d33f60ee8506995b09946564cfb8ff60fe43fe4997954a1d0a643c1f1190d25ce4b98997061d2f965f2837509fd33e619189d699ef09941918316990f07bc6434cf580aa01f2523c3231475335651d8cd50522291a679c293166d305602a8c1499db253c4a982fb05ba0bac676493780ba24da678c10d020e144a588c76719921d92629cc53162233bc36f4b1196221bda677c6e90dd614f436b4ced979a2d6a675c12501762cba674c2c9059e26e249dc0f1127603ca673c0f119cb14fc0774ce388a60f5264ec2971939338614b8b3a99bf13f40e0802f16112e0615582af1369249e2148583085524b623581a6925724ac496892717013376060812099b71b5c5104a5b8a0604a4548c5031522296a48fc0db123d336658a883c99af0c7c16f830e952b133454a4cd5947626e41cc843299a7140c0938a9a941b101c5064cd18e72044439d4a0d899a284a5cdcb9b141a1ce439d87310e4a15143914a0988a6101c2284a138a122d0c2ba8b46990713ac54d4c139826320a4ffc9ff19052ece4ff8bb29447288c50949ed93da1bda629cb110df1320e6418c529823320c4404a119422304450487e8999f28443f24ccd94221f8a57ac84d15e9332e271822b0a01332609884fc998f140c0938c17167d331609380c1123d32660e7850698f30ecc63c4c6198c2141a61dcc3b0a112f2e2098bca97a305bc5e84bf389fa06dc5214add87ee2b741fc8bf2992f095c64b4ae3912622545718c9893d727ac2814b8d880a2e32661c39309ea055a50fc9f3143d33062698b44997f137c5a24cbd83b2076c4d94cbb83b632ea63aca6b18e932ee0ee81d9039e075c4d985050a1226ec2668a6b169d32e62668508996f2f345a74cb58a120ffc26d8c3a9967212c57a4b6389fa00a45b14cb187fe137c2174caf87fe1422656c32306312a8601d8aa0995725dc4b5831c9953049c07a492f839206ba494cc131765249e493892901e9273641e8c85990a21244e64933893e22525abcb570a0124b6496893301e924ae495892f01e924de48c89110a0204e449b4c39864630e24cbc9971371305648c891712222af460a4ca79232) (ReplayFast.packedGroup 6 0x135c66581710a0a133444f8213095636a41c88a5d16ee294c1708ab316ba285c17e88470a0a20ac58a8da907221404662874f15661c943878a0b154a2e6425580ad170a05c45c784cd10f2221c10989f318a61c6c39887471ab22e74490803d15522d845ec8bd504b61f643628ccd1b3a346c5ba8d291036068c0d0819d150e11ac672897318e625044a481e7074229e45318457051e26ac61c4d298fb20e4425588871a52224c627849f13ce29d413183f108ae3102490c501154a1c9438789f318a61c6c398874714162e64662874f1ab22e740568a2d13662b3c40d892312422b645ab810d02162b2c56287d90d8a33346ce8d1b16ea34a45718da51aad25064a0812f19cd250667880ef0256250452a4ce599923392559cd99137a2ec46288bcb136925ce21d8505072225cc559496f86460c326d2c12f1b4927de27e81d70a1213ac2bb81cf17eb33f40b881a708d62fd427f850907fe14142668b4f17de06e40de8b8b084e12ac1c88ca1147609644fb83cb12de2cd24bac391099a36344ba8257179a3282635c4e118d536b60b88dac92572af449589b6966b2cd42b48b329b0f14242668d869b53141425582dd08ea29726d6c2fd1b5932fe2848335197d36b66d684fc946f050c51b4dad9b5a36a40eb850907fe2a5426d8d19159a3304282815502a633f40ea81e103c62b6c6928d97156e2af401b8c7909fe2f4451989b300be2a3263cc3ff18f1346628484db042613ac68c8cb503722f6428281550a922c9c67e81e103be078c5d38b8f03562fbc0e38925124224ec6cb8ab701e2042c0868abd025e28a4603851295b304d456c4a959b5a36a40bc8a9509fe2f4427f8143007e084c0e48b41030e017c49e81db1365274e22c89d2928307b40f58512952b36b40eb850917b205fc0bd817902fa36a405683ff0726084c54a8cfd1282073c0ed89b30a0a2e3c5178bef035613342558923124a24840e38b7719422b046d182dd198a2d7c2558509099a0ffc68c84e509d2341c5a784df0456135c5788ab313ea108c59883c317962e025afcc6f12ee2d5c582810d16ce04bc28981eb03ce2d7c4a2891d15792be6159846115f12ace21b8a3b04b22aca57ccab1141133062848333198131e65d88c7914e533966728af8959b14241ff8acc9b5b36b427e49d389ca132c4e94dad9b52075c6d68a95039e2afa6d6cda903ae14241ff8393042636b401f814317ea34540e48947127e067c6118aef0336066402f80911466271c0e78da09b5b36a40eb850907fe36b467e8c6f039e250467e8655142a14241ff83930a0a27ec26684ab1a4a2d1c650822b09b602b457b8ad71986069c5958d0b15de109c2128a3b033609640cc83cb124635bc5f84abf83ae142427583ff19fa31bc27f8143007e114c1c982130a0a13342558b43194225dc0568d25067a0cfc55f8af115622a2c04083cd1b2a096c62b49dd877a277254ac50909d60ffc159846114120ef41dd8a7319fa2a545a14da188b614241ff8505099a12ac58e8d47147e36826d2c1bb123536b66d481d70a1234646d68cfd0a120ffc26f8b4f099a073c2824dad839e27ee4a08cfd0caa285428483ff0726141465a84cd09562d3c65080ad04562bdc6618ad715de069c5958d0b033606644918427084a28ec4928af104b227d44fd4af7833e2fea56bc1c70fb2141467e8393095614242668ac105c233143a78aa50e4a27cc629870f0e361cc43a38d59199a280c5cc8a1d12822e3c52980ad16ee221c43c889f108e0ffc58a882b117e084c40d8cc302be2bbc56b8af70336081c6d6881b038e1f64662874f154a1c944f98c530e1e1c6c39887471ab233345018b99143a076c5c780ad110e21e4423882b117e084c0f98da5015a141425581ed1292252c109820101922b145eb80cd1b562c124a5c20503762fbc0cc8925009e252a6d2c89303ce34a40c28b751a3636743628201025a07e45ea8cf113662b3c6d24dad96ba030c05b8d99159e1b140278b051b3a346c5ba8d2915c604bc0dd8aff1236355a6d2c04f01f1252e4a58da49b5700f45674b85845205145c24da98a02075c28484df066a0ffc6d481cf0a0936a628484cd19fa2d3a6ccc0c31b31278644f89e09b4f2b545bb4ab395660c2a499c93311252fd60b88bf493f72fc41e5492b80aa24aa4c9c99313322dea6d2c50509563694102812f127227ec0784da5825a032c0784d07816e341a6d1ccc916cd368651d8d9f84b20f2a651c71719462dd26ceca1f165235526cdc36f13c92a2e27f8a8b128f25144a381869b2f04246cb49738a0a25744b082df12e62d226ccc0bf1365365e0508ab697b300f45ec4d95872606940bd8d7e98f311dc63c4d938e8628926bacccd1ae9337660b8cdc9a2713f43228d129b2320146994d8f9a3a2c5c5d44d8d87220f32589c39107ad31c63f58b0d1789307660e8c711625362e14b842e9ae328b46b84d8993ea29fa6c3cbcd14253616217857d0859297e2348a5e9abb2efc6ae8b929b0709b44c04d8186e20c145f08b8119e535fe60d897508452bd641e8af49afb140c05d8a5a944f333c3f94b5b97c22d6a4cacab5040607ec5a88ac1132a25d24e8c9d1144d35ee3358ce90cd135e62be8c6a9aa335445b54d77942a28826bac7f31ae7201469b4d71836a06a26b7c9f515e1356e01781b916cd)) (q (ReplayFast.packedGroup 6 0x34d46778a20968701645a14cc19ac62fdc5ba8d19954a339a54acd55185a285252aca211a99323e2088c8e99cf1c8c6a64bd3841a2f4a6d2c72d1b252f265e489b4942b28546aa8d3519de35da562c94119252e865948d4e96b7282c5ad49ef928227ba69bc8071a6d35a64038d689a67201c6994ccf999e2e8256ccccf0fe933366668ba0988333343fa4a258e8a28925bac74516e927b64f6871a9abb27b438e4a0393da280a629cc530e35287e629871c95fb314c5014d279a4e2bf250bca17143d27ce50b89f2942b285450f4bd597aa142264dcd1f193530664ab8c18940f281c6ae4d6b876a35aa5aecb5d0a0d24be0b3892e959b2554566494f88ea253a4d5c2611671316e1da8c5a94c7356c3624b5b97362d6c4f1494982da06aa4a0ca1513e525ce2808725154a25e26c7c5010e462c5c4bc4b57873e2d5a5c8cb911b1d336633582d30cd12b1e0ca8ac6995b12cc6564bb5837205b40d54d8f9b1e2ed25e3cbc719b12af648c8911024e2af402a80db163d34a628483ff09be2a2268dc29708c210a25e1c4170a1127e64858905145a27e269ccd531a7234b45e1492f837224ba581c50106ea0bac58149e589fe11844f24bf989562fe25b0c19719712486520850897ab137c5358b4a99ef33dc2b68cac98c3141c0b68c609aff0d3c087850096bb08245ae4cdd827e33725fac1b902ce345267ac09319e9324e36b8b2912a52d6e60f8d58999733f4665821915112e8e0d181a101e1323e1cf8c8e97432e845d18d2d0fe5288650b8a2099b7285466d49538dbe35524a7c94f12a6255c19e8b5a92cb108c22d8964991332246494d9f817634ec6758500953f140c1b88a9e92f31cc43a349e589fe0dd44f24b958e1e2a945ca4937926e1402580c29708c2268a59ccb3909fd3236280833519192d262558b48930326045808979137133fe23584630359366e27f84691b352b7e27f826d15bd2d0e0db8c3493fb305c6694aa78646097418c4a3584c20c8c51a498389fe09b42348375052e2cca64dc9b50736326a4b1c397124d2cb65968a8101da2f3c5794acd8a1210245664b258a120ffc5664c7b836e31ea600c16d1a45298628484071599259e244888692cb107c6448b6698bb095412f89e89833314460c4be197c2113c64b4be197c2103c22f8c5d0a0e0f044a8894f08a226844b2896709fa13fc259845f073e0fb41f883ef19fa136c2078a6118022e4c5924a6195ce29844dc4c5d8886325a592c21b16952f8615b8be1164a13ac20782b718ba0f041cf845f078e258c25983ec97c325444a68be09af30a4421e84df07fe35e465849b783b6141a63dc4fd146631ec4db498b9316260c5bd495d92be25746258d7b09fd27b64f686e918a62864362853b0dd535460768d50934f2ac44d34d5d9aba2a9a6b5c4011ad5281e50389fc92eb281c4ba4d819b0213fa6b3c3fb1acd366e6cd84fe969b14245a6858716852df65be850095132a242844b35966a13fa514c25b16cd32ae65589b8977f2efc28449a5934a26e24bfc4e112fd2b2e61c89d695f32be42844b5789b610ca5adc2e505b62d6a569c4ff04ce0abc5694d5f810601f2637c9f5187d33760938cdc997f32fc2844d0f9a1e140265fccbf0b1631ba5a8cbcd0a11298622f84db073e103c6064ca1994229845a84b6588aa13f4016809516c925d64fe8b749a13114c28284cd095634246a3897498f7015c63d4b0989fa04b40158b08983f1c5c63e8733183d269e4da89a1134d27f650b89f30dbe355438c89fd1abe2a9a491c48b110d2d760fc8b5c979331445e44d5d972235725dac72517692c1667e81d1169d2e1627f86571896286a5ecc1cf0a0d27ae15589ea98e31f646384dad837a13f26c5c4611b152efe19a8b4a9a63140c0728b82972734945c14c658a06049c06d8c6499bf13f402c812d19bd2e5e32284fd09fe195c6258ba8954f285c4f986df1aaa28845538b970e1e2e445c98d31177d2bc663f8d4094630964639497799a22a0a6c6c4ab1b19274e0b889d2959b14242668acc93a7073c4e94d67876a359a4fbcbb113692b365e68b4293a713f44e98acd09fe2f4428281d70a1213344fb83ff197e1404056814319fa076c0ec8b4712ee2b3c4d98a3115e12be65398b429ab713f40968d5a959b2b3428281d70a1213341ff89f719fa2d0c19e833f15f12b3628281d70a1213341ff89f7197e140456680ad09fa274c6d6821303722f645c28cfd03b607644bb8bef159e26cc5828b8f12462d5c085810d02122b2c5148183005a0e4455e8b7719fe367a559ca851755274e4e984fc9b3f05840f34bd3816e2f4c06649d38a0a12ac4e98453072227744fb83fb19fa075c28484cd1b522d0c19f8a7315622f2a4e9c1d70a120ffc4e981c91a2a2a1c6cf49d38a0a12ac0eb850913a613344fb83ff159a22fc27f8cfd03b2076c5a384d915662fd24e9c36913a52fd62828509099a0ffc6d484ab072233f45fa8ca1067e2fec5f781bd18a235fa570c50505be124c57049f789fa075c28489f7082e13ac0b88bd51242075c2848577039e2d825eac4ff039234545438d9f837206f467e81cf0a0a133425583911716351c5bb8ca1135a26e451f8d9e9b3b285c6ce4b61996a1412490c1d70a1227dc20b8cfd0aee073c28284cd169e250c0ed84eb09d2139445f8ab389be) (ReplayFast.packedGroup 6 0x27d41b68b3e98b70164097822101e934b658c8d2d1ae5365e36b8d9692d713fc130896b16713246229840f1922316a5ffcbff1372302c22c8aaa94df11ac22f8bb4981f303c53749cd98622c345598d75180627324c2c4ff04da360c2218984930713fc4c1837504da0a5c2348cad17ba361460289a3086e10ec191896919ee12d44d8899b135e0c2a5f2c4ff17ca362c61b82fb1341362e20784df09fe260c5f28c3706ea362c6568b01131226825dec0c5018e2bcc5de8bce98e7096c63949b19362279a57ac43d12c929f627f893314fa319a699c82b1ad235bc6998af493ab136425a89d497db11cc5f64a41910e29025b2cd5716ca306a6cbc6c51b2d318e22f8c6294230dd464f8a1093c32ebc4f08ab9110e309a66accf719a92bde1f18af69a1735dc6424a418a0a21ec53b8a929b0713fc2318d829a7f34941ad8a0493cb140427f89e516062682553c323154e097469f4bed89562f345f682571a8925be12c896e995b0dd461e4c8f98ca13fa53dc36b14f52f8617684df08be2f84259839f191e32b45208d0a95eb32cc549c92915252e664168b9915e92ac62038da9156234224a2cc3904b22db25d9c1250176048257acaf5176531d6281812501762a6a548cc7f15212ece5d98a939a42325454949cd996634bc4e64b8d8a122e3463a4a93975e2a4c4a249cd905a27344ff8c11177627c44e88b2316bf2ebc4f08b5f184d2fc66598b759a422eba501c9ed1405339e6ae8a02990b34dc6428ce716e935be58a8c029a172a3c2484b2b8e4a14045528afc934b30344d249d9961a36426b1c7eb1a96358a587cb15161d26a63f589a895cf2b9c2b089d89ac72c346b44bab961a34ba699c82b1a652c4669b8d18983b1c3c60e8a0e9723281c5c887e116212d064828b40985b27cc616891c952b2b144a08a9493c322644f04a93912e2a4a5d7c89713c12b663f08ad893e3227c4f84d339a662eba6c8cd9117552eb66c88bac961f34cc5d64d4f9a9e2c3a69ccd391041354e6a9882097432e846b14c1d97423072593cb270a11338667084fe974327bc5d04cc3973a2cc256bcb5b1661306e44a8c8708f6306a57bc3e1062527ee28484c909ae2d1a4fbcbcb13ed2f7e283820317be317a6d0c509082611cc5444937922224da655c3bf1a5527be4f7891c927f142449f8b4a97a724545e9498993120bac6554aef8a1213346944c238a12136c23784cd07fe2a2254cc1d5153124fe2c58b449637133458d4a5f94be13fa508ca111475309658a89cc9ac72ca46b14b5f94ee21e2511ca2316bd35fe6bf8c2497a724445e94947839e141a660ca2d036a06ba61bc469082630da5dcc50109be29a45368bb89b17103c26f8d8a96072c0c2804a0f8e1e1b1450b8717141e1c3c5948cc096df13ac0e48b6e944b14043928aa514aa265a69ec2fd060229fa636c501131631b253ec28f14f92c0e19c8b0294ab1b5c52a49378a0204e406d8917123224dc29b8d3c98330ff460c4d199b2634645124b27899a2c9a52ac6c51652295260cc39b183126a64d4881e9b1309941768cad14ce0c046c44a6789660bb45334c1d983a2ca46b14abf992a2eec55c888694db257c4ac850109be29a41488c0f0afa29b260ec7230e5a14045fb8c1d198124764f98c9298fb357463e49459646274255bc4df156d33862308ce093cf279c4dc4c2d985a285a4bfc39f12fd30b6616895293df285461689ee9a0f21f46834b318fd62c345d249258a0e24940e785049773268c4dc4c37873630da64acc951771341e64a888c96bf20cc4204baf90622eba5ccc83110812bf657e8b989417282c5cc4b9b95fa2e6a501ca03173527c645f89f0952722fc5494b23917e2c8a49ec4eb0a112d064858af29833255460c4cef82e633ba62fcc5f0a0d35560e78506959b25445664b1996322e9a5dec19517792496492850693df27bc6aa4a85950a2eb2492c1d70a1233f41708924980f0ee41da81a8993713fc2308cf2956f0a542144bd380662f4a499c933156e279c64d4d758fb21fac5868d74950719145c24c2f9126225461781f1150531ee48c8917122231ec27e4ba78fd6289c5d349a98fc21fbc4d4493b8e7635fc39c49258956073c52e4ba7961a35ca593cbcd1a5131e60e78506939f273c24e8c789937224c44a893318ce12844d8495788b606a2647c4e1052a323a5b7c171150d358e6b18c84952b1b7c54a4da3866614226b4cd531ad12c665138b1895b71f7c56d4d379a9e358a6d2c7171b492b6e56c8ada95332f3c54c4bcb87662f2a5e0c5010e4a2a945e04b199ae62c6469b4ca3954a328a642caa517ed2f1e5e38c84951b031c2818301151a14242758da316de255c6488509039e36a24abccfd12ae031c284850309d62a341808da316de0ad44dd83851935368e06385030a1226ec6d18a73077e34aa518c4ab19ae30e451889b89b47073c2824a8d818e140c54683530a1213ac6b34a8d818e140c4dd8a8d0a1213ac6b58a6098ab13f462a81b71b452a360e78504946f28dc2804d8f9b1e1c3c60f4c418fbe31025a4cb490a09343e6d681aa92ff11a44bf4afb8fc22bea5e5c387179534f62808d3d1a1d31e624d89b8956f224c25088949b2f2ca46bb8d4c95b735cc69b8d2d0fdd322e27f81c9191533be0638aa895432a8427f4d35839e141250bca171aaa)))) (q (q (ReplayFast.packedGroup 6 0x211c6b18bad12522edc5918baf1a4232cc4158c0298d3256c4b78a31199231a24e5cb15139536464158d9095cf32bc51a8ae718552a1658a8a849a5f206c6974c139966304c53b4c25905a30925efc50702da2f7a679ccf309fd2dd66b48d6e9b232c546c84a7790f614144438a7716e9325664a8b2c92331b145104ca38a021c946514aff97d6353255ec0db157a2bfc48c8a5315a135364cb8b291a9928963628a1919262ca436b8a211a6e289254fccc9024e2a7a5f8c92917e12dd65db8b7497e32edc5f84b7596ea2c8a5f8cbf116452cb65d78b229903320427e4bbd824e2ef45964b23964629ec4f84d0f88a6343a4afc95f12b625842358be692db25b464f4bbf96422efa5c6ccbd0a0d290e5218b8c96b32d6427e4d9f83ae2c82555caab09f9293e5278502955305cc5544c6b98d6367a654c925195130be61784fc957b249455e4afd95fa2caa6b0c4ff08d2358459a4c1d924a1c3c4f98c52962f1c3c58b4d0b8d8a342a50dc6d714363072591cb2313a12e1e2358445035531fe2818c7f19a52c8e53d8b229a87142419f8d42986730cc2844a2987fe142263bcc770a1130ae615850894bb29742844b9397261422607cc0f0a112c8626f850893ef27dc2844b1b963614225b7cb6f0a112ee65dc8508986f30dc2844a6d94da1422581cb030a112ade55b850897972f2c2844b5796ae1422644cc890a11367e6cf8508929f253c2844ccb99961422646cc8d0a1132ae1ff85089af335e428449fb87fe14225e6c3ff0a1136a66d4850893ab0ffc2844aed95da14225eec3ff0a11351e6a3850899db33b42844a0994121422658ccb10a11292e525850897172e2c2844a6994d21422535ca6b0a1129c65388508954f135c2844b97897214225b2c4bb0a1133e619c850899830cec2844d8d867e1422521c4070a1134262378508995b11d42844be1899e1422558c4e50a112a3627485089a7715dc2844c91867a142266ac4b309c23352697cd2f1a9125f64f9897318a624943874bd994f6308c5ec85049a9320ac58a8d48993b13fc64e8500969712ac6508a738956096453a4cf3970233cc4da4a5d8a0a12ac52e4c0f89fe118428089e509be29ac1ba8261181d317662e89b49aab35545398c6b0a1129ce43c850514e614045a5897d1a4a1124226844f0886111c64886c514320cd426f83310a061d443878b29024e31ac6698b8318a634ec59f8301151a031436b8c9313ea363c5ad8c3d1ab2333c558882b17ca2f844438cad1a12290c6c6808502da33026c6c12716863632684c81b1a12361c2668a0d17fa33e458a8ab316ca0ac41a08b9708522e641ef8aa697331fac5138d2d17312ac60dc81b7156129ce0e78a72973326a45cc4a739696349453982b314b2140c0938c9113b62cfc4fa826d17ba31ac28489d519a603145468c65056225f4224844f0886111c2828bcd13f632ac65e804f0a0a27d40938925036e28b45218b2114522e1c6a88a5114a62ccc16982d10a2a12a46a28b52995713346558ae9130a26d461c898d13ad29ce0eb8a7295d310e45744a7394e6073c2824a73969613fc6328509056e32ac5394b4b9696281c0eb81cf0a0a323c2278c3f0562298261fc1cf191e141422784ff18ca0adc5304a078a02137c0eb85089523140c0938a90991f0ad41568c8e96b302545ac4b4b889e11240eb8cfd169534ee59486d70d8a34ec3a882b309fe195c3228c4b140d34ee59486c51432324c36b8a2119092e664158b15173132466358509081e324428184fd0176334c07180e5179e31ac2848d7d0a02137c69d8c3f13ea318462f8ab503f6141449f84410896296c4fe89bb15762b0c58d8d47072213344c38995132225ec5e64aa9817a2aa26afc0bd004e357c6244d6b8c8a286a648c1d70a1213ac64881cf0a0932462848bcb076a117c5048c911ad60adc19e8b24926324c421f8b1d16e524664888917123224aa5ffc4ff0cae312c4f74a458dae28644a98a21190931de6d48bb118ed320e64185089727137c5c94a4f824e293a5c9ca6b16892efe5a58bbf1725276e18082fd153533e661e8cf918c5296e27e84eb0a0602ec52d850109d6140c26f81d30a0a13344ed8d3f19fa2912607c501081e0a5c6074d05824e341257bc12716cd29ee0eb8506953b340c48d4b5396a633a2635c1d70a0d301e603845b14e930ce6bc8c329a331c3c3628a191652254c68c8a211a6d346638789ed0d8a28645948953183e288468c4b179a6e2c5a64fcc9f14760e7c1768c6b153a29ec57b845d08ce2ffa5dfc50909be2efa4dfcd97132d36962808aa50e4a1c3c4a08c5312e6369248fc9250e1e14046a086551282314c4b98aa50e4a049c6c98beb123e2b125edcb0d1ae52a0606280e319a62a041ae8bda9503049c2808a8109fe03140718cd3137e2f6c1ac8acd17012f6e09380e30a1203142808cd315022f6c4fa84ff08d209b44df8b37052627da65bc509099a31dc65b49079216241c65e4d0b942a1b5c5948d0a93fb27f42814da5942a369249dc93b12ed273e25884a7139d2c5e3878b291a312c46387894118a62b1460f86d70d8a2ca46bb8b10939b1fac4e64a17942e2fac492870e95fb2bf45cd8b170e1e314a6d6c9d30dad320604a802b025a320462b8dad18b127363ec8ba5139932b602a809316e52aae0db8b729817) (q (ReplayFast.packedGroup 6 0x21e40728a4f1a6930ee4f2850715d6030405d89250e1e1c8c52a4d35970a1d444f2892519323344391870f0a0e2bac06086d713da25e46ac80bb0d8a28646498beb17ee244c48b8d351aae2d6c66780c71876221c5e8881b15b234b45428b989a6b34d42834aeb8a0e2bac67e8aaa95d7073c2824a4f89fa27945c28127167e070452789e5149201fc5754a4f8a0e031c65e4c3b92722b542838a290a022c8461d8505149e27942838b851932271c2808b21018236246314a4f949e34945824a4f89fa2e1452784fd12722b544f28a29024e14045908c831816284c5a28cc1124124e64f28c991272141c67e81cf197a14140638aaa927313f4492812701ca24e251fc4fd147e30d45fc895b04ca35b44a249358a0e082c0ec89349273013c49c4c999932141a691c4fd128605a4691492194ce09ac4904c3b945214045908c3b1a4a13f45c28a7f0a0227940938c0b148612cc17f89de97a313f44f281270a022c845e8892f17ea250c5c28d55182e31fc60589db137a33b461e8c631a3e34ac62e4aab89fa32e451489e5024e14045908b4f1556283253fc9e5018204fc53f4c99993213f45c9816d0372279462183c5079232ec09385010a0a32e462681a9128635e451f8c1705ce2f8c6058c6114962fb2626ccbb1899310e6218b931976073c28284fd0a022794093816d03722c4c0d48943182e302c6bc8b2114522ed44af846b13b630f45fe8265128a025c4db8957949226ca589c4fd037227940938453191230d42558b13076e361e2258d8698872e4c5e8c4fd13ca2f446218943170a30025c9c4fd197627945c981d919b92e4e27e89e51976049c2808b9313ea0db4605890b198e03945e7894312ae074c5394b939726343c65d8cb7039e14124abc45312ad2fa651f8be915ca116c61a4cb7945214045908cb7137a0a544c88d8509560e4451d8a3d04b2241c603894313652e4e6878b9309fa325c1db82ff04ae28a44f28501164212ac49f835d186635146378c3c9a1f13f46878b0d0fd62794492870f0dae27b43ec8127165214046928a5719f233046358c0b13b61d4463a8c510d8a30f456b8d8f1ab234346c88a4517962e4a522ca6b04ae325c1358a45186635545338c310956211c4df4d0f839205c468781cf14e713f44f28a29024e1404590850519720e442558a7318b229d412d825716862da44b28d871a8e2bb45198b4b13922d945a889b912f60b7c5be899916912e4e0e785049b0f32e451485011b0e25545c94cbb945214045908905197633f460c4cb7945214045908cb9196e32b45a7490f89fa349452b8c7e921713f4485890f01c631fa626c4fd0a0233b46aa8c97179626d44de8cbc97a313f45e88cdc955734946414bdd99722f7467e8a8899932f3449f4b6d89fa0fc412c895b12b2016417e8265064628c45b68cc9012e2aaa6b8c4fd02da2f444db8d70934b13f4484890f02ea2bca534c39f14d226d449089a507b231324d2c9a5151e2de41ed8c44927b0abc1558cb693cb2794281850119fa2bba4f2cd350a0d25464a884ff04ce27925bac82b1b222dd45f84af195e213f25c2cb85127a359a612cb290e1e1d3c48c8bc0970b13f46aa8506937f35a44df8c129a7313f449e8c64939f0fd44e74bab97562b646968a2295cf35a4587496392c62b9a6a1c9631a852f364b18bcc9867258c6194a2992c628a263bc96318ed30ae4b18c2a94bb258c52e4a8192c62a0265bc963196d2e4e4b18b92981f258c6074b9992c62e625dfc963177d2c864b18b20939b258c4e64a4192c62902699c9631a6527964b189e50a112f964b18be50a112fb64b18bed0a11290e4b18a429527258c54949f792c627da6d0c9631b4124fe4b1893e9637258c58d4aef92c62bba611c963184531b64b18c6d0a112dbe4b18b6e9773258c5dc4c3792c630da536c96314d92c0e4b18b02964f258c5934ab792c62ada695c9631a5614225e5c96317952d5e4b18b569a53258c6944bd592c62f52644c9631911253e4b1894e9997258c6654c8d92c63232655c96319552c964b18b249af3258c6bc4cbf92c632fa57cc96315f12d364b18b4c9513258c54449fb92c627ea6c3c9631b0d36a64b18da893ab258c4ea4aed92c62bb25eec96317b9351e4b18d4699db258c6764cb592c632d2509c963142528364b18a0c9907258c6414a0992c62822658c9631961292e4b18a4a9787258c5e14c3b92c630ea5a8c96316a12e2e4b18b8a9587258c561850894d3258c5344a6b92c629aa538c96314e12a9e4b18aa6972f258c5cb492192c624825b2c96316c933e64b18cf894af258c52b4cc192c633026c6c9631b1932be4b18cae9a13258c6844cad92c632b265cc96319712f864b18be0926b258c49a8508969f258c5a74ab192c62ac2546c963151934ee4b18d3a927b258c49e4b4792c62d1a5a2c963168932464b18c909b47258c6d14b0b9a4a036c5854bc5978a34e24d5c81b15b6272a4dfc82b1add2bfe38785010e4a2a9457f4a83950613f2682c6c5142a1c3c2808725154a34145f589be94fb13fc53e893313552f1e6388bc69b5b36b45c24d399a723092608cc1117762d7c5914c759926286463a86c4957f274c5624d079a0e2afc4f08b2292c7075c283493b9282314c60f8979127627ba6cfc29708d2367c4b14b3d8a06036c59e8506975b) (ReplayFast.packedGroup 6 0x21e44158ab313562a44549892312ce123459e848f1546291c5564d0b98ca19546854ac193a628925d1cb8509fa2b540b889310a0a32e41c8892501b6049c5fd8ba314a633f45604bf595aa13f45c285071262141465c839101b6049c4928c0118c22fd42558ba314a633f45604bf595aa13f45c2881b124a1c3c4e986d713da141c5fa8655152a307c5da846b09fe2754498850514062a9406d8127165221e43628d1913b612ac6d48d77173a34dc4e28bef170a13f42838bf5176a11ac27f89310a0a0dc44fb894d12aa09b46794bef8ea22cfc5fb89f5199e2fbc54888871a1228d45708c2a97df13f45c28ad5124a2a9438789d30dae2fd432a8a9516521b146bb8d370ea22fdc06d812713b606e44ea8ad9178235e4590898317dd271656a84fd1262141425580db1aae313c4e2810b18d12fbe5c28b2117de32ac4a185071262141463f8b6119fa2d1a498c1cf0a0d274e27e8ad50a0e33144e9850295eb13f457a80551aad2bd656a84fd197232bc0968af509fa32e4657812d087e24c45c58b091aad2bd660a8d57190e00ac57a4a0995aa28245b78a1f06e2141c5438ceb1b1a2abc64889f6950f2e14283817103922a1c5f04aaf955e2c926c6cd8d13d5276641589d897c32b543628a1914122dbc5f0870f18a62e6c5528507195e274c65f86d719261c9463e8beb1b262e745c28ad509fa2824611888716de32bc65f881b17c21c3c6d688790a0e05c468a8bf508b62e2c3ec8d47087e333460a8c87144a2b6a5b7cdad141232ac5c284fd17ea141c5b78391197205c468a845b1a8e2e2c5ee8b9716952f865f08da319fa2d326d6c1cf0a0d282628281cf0a0d287e5c28ad509fa141c0ec864517fe195c4a08a1f124a1c3c60f8aa5141221e42828cfd02e22e6c27f81c91b5a32e46118caf15de2bfc66588870e4a2fac6c98949173a333c4d384fd15aa13fc0e48c8b1126355c0f2810b012601745aa8aa1159d269e5488a87103528260e7850698d30154634494989fa2e1462087d90372252269ccb1917e12a466968bf095b72b6c5f8cd55150a272c5f84c7f89fa2b5428180db18fd357e5c284fd134a06dc5e789b31abe2a1a59ec4fd15aa13fc5ec8c649aab211c5c2c507039e2e142258d54970b2b5427e8b851aaa141c59e8a91137a34e4504850509fe09b45e58da9134d2cf627e8ad51aaa2e1428180db024e2cfc4fa8b3d1a72282428284ff04da118c4e08a2919c62b5427e890d1aaa141c5c285031a7213fc4e0850517ca2a044878a09147232246d489a099132b5427e84ab170a140c6448d5501b6049c59f89f51a7213fc13684631b06326c0dc8b67134e30d40c082dd1a8a24d44b78a4c99c712ac67183ef13ca360c64d898115960b944d34a29872214124f2c44f1aa92f9656a84fd170a140c0938d55167a34e45f2490f95aa13f45c285030a0e036c5024a0995aa13f45c28503024e036c1808a9a9aab141c27e83b51aaa282456a84fd170a319423084fe95ab141c4158ad5120a2424280890f13ca28a42808b21197233f45a749e5839e141256ac4fd15aa13fc280829713ca049c1ba8a29124a2c844bf8b851a362c046aa8461121633845328c9d1326255c6928b7b1afe254460789c1133e26744d9804f163e369c654497f9452140456a84ff12fe32346c281d909fa2b5469884ff13fa0c042348ad509fe140414b8a291642249c65889a3185230e41ef8a109b0b323456a84ff0a020a5c5148b211b0a11a44d18b0b12ae0dd45818adf19f62b5427f8501164211a414b8a29191a36144d18b0b12ae28a456a84ff0a020a5c5908469134630dc1ba8d7b15fa33a4599826304d229ac5dc4afd89fa1c8c56a865512822bf44f289250e1e13fc322893b191a1d446ac8b9d166233f44858887108e28a42808b2117e6348c40d8d75162a2acc4e589cd1826286c5078cb9177e34fc5a74d3189fa34c465e495785ce1402691c4fd13ca348c0dc8956961713f44f28ad509fe14041ba8b211616262c5c18cd306022b2a646c9e515aa13fc280837514522c8452b8c8d08d230dc64e835d055e2e044c78bd495ab13f44f2850715aa32640ec8cdc993313f456a89e50a0e32644e38a29024e14046688aeb13ea0db46058d3d1216331c0728bcf128624b466a4aeb95d6140466882ed073e12cc64c89c714522c846368a4b14ce2484132826b188a26e45478a6907b20bec4b64aeb89fa140428389e5024e2b545758d23182e302c5148cd1073e2c845378c0d156e2d5c17684b313b6248456589ad1889334627e89e5124a326466887230e1e1b5c4f6897915aa20ac2838aeb108e282c48b8913152e21e46768bf518c205b465e86c513f2286440d8c93162a2fac6c98b9d16622acc54989cb174e28846a64ced952e14142808ced09562b544f285071932271c2808d79197a13f409389bd009e31445f44a97839e141a56acad5152e141256aca290a0224242838905121e2c8465c8cfd169d2bae2838c99138e2bac56a8ac3039e1412561c45314522b0c58d84ab0722261c4ee8d8695ab13f428389e5170a2b546aa8127167e27d457589391932271c2808059036e088c2828ced192e0ed45e58a6b14da28fa56ac501164228a449c8ad51a4a33f45a74a93910e32cc6ab8a9295d72e143a8850713ca32646688aeb018e30ec68e81cf197a))) (q (q (ReplayFast.packedGroup 6 0x1f6432b894118a625cc5cf8ba509fe312c68586c51b4a28543228d131a1a349c57f8c311ad22c3c4e5cb83126235545528b8515aa34ec41589cb196a32cc44389ff18222f146978d1d158e2694578874e98bf2e2c55284fd1aaa2e3c4928b8312622b546858d7d0e4a282c62f8b29198a318454086d70d8a20ac4f68bd914322c544b9888712a62fac6c98cc31802206c5598b19039e21e45c384fd170a2b5462f81b9176a350404380c7149232f25c3cad5171e2e2c5528b83124a13f44988c5f06ba342c6be8a8102da06e45c38c0110361c945058cc50dae27b44b98b2918c21b1450c895317d6364c6618bd9110e0d5c5468ab10caa29f46828d38963313fc32b8c4b1a0a2c644e58cb313fe30446a489a90c8a2e52600cb8509fa30040dc8059145a00a457b4c5f9afa1d3c62f897d1ab1317e5c78d55170a13f45c58aa512622e0c0b68c5f10362d043a78d7d0e4a282c4f18b311a1634ec5da8a2b134a20ac0ce8b15196a221c5ef86c51b3a328c51389d91ac624945528b8517062e2c27e89a502da2d0469d8d0b17be0bf43628a2b178606e402c874f197235f43928a8d1562309468e86d71ae208345838d9909fe19544d98cfd1a2200a45a7864516c631545538d2719ae19ac4ae8cd91a2e35ec1678a79139d358e6b18d6f196627fc69081cf10f134865c28ad509fa06e45c380591a423254449889503e207bc4998a01039630545718ac892672e0c449889509460bf45468ab109fe09b41b8893314fa2cd41aa828f14612b8e095812f15c5317e5528b8f171624c462f874f1afa1c9450589e316621b146ce8ca3163213f45c78aa517062e2c6aa8d5b0c8a09b45428d7d0e9e1b146ce8ca30372342c3928d3b151a2ac44e58cb51966221c4ff8c111a9226a468e894710f22fc44498895185e24cc2518d270caa2d64627895907e225126adcb8f17162e0c6aa8a851afa1d3c59486c51b3a328c6858d3b139632d4659888713fe30446a489a91a262f0262fc4fd02da080c62f80bd1ab6013c65e491f89fa35643a780bb123d342e4a385049ae7206c6b98bf09afb2e0c63c850519fa2bba5c1c4fd15aa2e2c28187511706141c6628d7d1a152e0e2838b8517162e3c56a893109fa24946aa8b8300b206dc28180db183a049c3a88cc51afa242c6328cd3167e031c5798a2d145e13fc32a8b7113ea04ec5868c75179e33fc5b587d904da2c4456b8a5101f630c45138a5f1666316c58f8887188e21e45718d3297072b5428180db170629642834b8389fa24944988d55171e2e2c56a8b83110e2c54657882b1036140c06d8c1d024e2ca43a886d70a0e35f46328cd3167e0c0463a86c509fe19544fa8ad71aee2c445598b19139632cc4ff8a41182235244d48bc1164235e46cf898315960d0c49f4b8395aa13f428180db024e2e0c6328a9b167e13fc18089f5096611a44b14a5f95aa13f45c78c6514bd2a965528ad49717249438749318fd62e3e5c789310a0614142558b8a971f2b5427e89310a0a2e3c64589091b5226f44fb4909921232f4283490995aa13f449885051376141c484890518fe2e3c6458aaf1a7633bc0db805912362a7c1558b51179133be27e8ad51aaa2e3c2838cef0e9e274c36b890512122fec6ae8b2918fe2aa448c8d4f1ab2339c5ce86c5122624546048a090caa322c3228975199e2abc69d8cab137620ac5868911126221e4282881b124a2c5465a870f17522acc4438aa515b224a46968a911396321c6598d431a0e2c9c697872517212abe55789310a0a12ac5c5c4fd1262141465c8cab024e2e3c1c88b8b126214141c88cb9171e270c21e8cfd19412e2e5c58a9c955f2b5427e8503171e322c1b88d8d126214145578c9113ed2e3e4928b8e97f7274c48e4b8f89fa2e3c3a7870f13a61b5c4f6850717f624c42828503184632bc55f8c1f1ab22d6c4438a1f08d209b440d837110f228246cd8ca3199e2a24620870f17f62e3c49885051aae313c56a84fd1aaa141c4e986d70a06282432a8ca71ad60154415874f13da24c42828caf157e307c6ac8b5b162a2dfc5528cb9103621e46108c850c8a333c55989291b022c843928bc115b22f6c4e58cb31a0e34bc57d8b9114c61f62620ca9118822b6469487d9184a109c5e581b9005e2b4c679894f08723582544cb8f126214142818caf143e09b4504846919720dc45448da1195a33cc4a689f69a5313f449885051972274c36b8c4115b21f646128391025a00bc4b24d9b99722c8452b8d9b1a5232b449e4d81943e11a41368371126214145448da1195a36045c08cf312e22ce255fc503157e282432a497193a625c44b583dd13d12fee492893119fa2fec5298a5c97f72e1456a84fd171e33f4281850702e2287c5fd81a100b20bf41b88d651376339453882ab179135965c284fd0a0e076c6b24bc9926214146d48bc8971f2e1456a84fd1262141465c8391124a036c093850702e22e3c4ea8ba3140a02ec5d98b5d19d6287c1b8813b0416317c6888cfd04022f8c5448d0119e203e40278d03171a2cec4dd82ab06ba0d645924ba395aa13f46aa8507126214142558ba3197224944ea89d30dae34645fa87d90e1e2ca43628a1912a6036c09389db138a33f466684fd15aa24c428289d315822bbc3a88d0a999b310450189ed183e2e7c6668b1507222f8c5bb8abd1036) (ReplayFast.packedGroup 5 0x27b2513c931144d34364988d0c937b0e4463c4965997225925decad5170a2ef427e4c1f9716307a675cceb15a924a66aa8928996735546594c4b989613f267ec02f09f9295e52b8b82999704b427e4cf3837213f25e5cb8318f213fc1b8826d039e2f2c6794caf997231e45c18ad5195e332c0568cfd039e2f2c6d489bd142e32f24decad5170631e44de80df146e27dc27f4cfd98f22e0c67e8aee984731e46118b82997332e463c4bd997b22e0a6a0c4fd170a2b546a080c7177a35ca50cc9251716286269cc931171e34e250cc6c51432314c6498c1f0dae288458b4b9589fa2b5449284ff0cae312c5ca4c7998f2141269cccc31a7128863628a209a9724c45c78d551a9626a45d58cb3178e341a552caa512622e2c5c78b850d8a195c4a08a15144e1c945058a1918a625cc66184ff161a2c54594874f1a262d645e08bac942b2a945c58ad509fa1c943628a1517d6328c4cb874f198a365a5accb8309fa06e45ac82fd1aae313c02a80930646315c6528c72997b2e0c67e8cbd13762be26c6cb8306e236344fb493f97062c8452b893e92832a9456a84fd171625046298a15183e35646c9874f1652331466d8d36942f285c48f8c5f03b6357a62fcb8515aa2a944988b8b1aaa2e0c62f8b0d1afa1c9450587d91a1627cc6298973173e2e9450b891f158e2694578874f1ab234346c88d3b196a221c5e58caf1b4a1b145d88b6d1b3a328c6188d69139629541068d99153221e46d48b75170226d45c48c66923f2e0c6858bcb1b4a0dc413681cf19e72e0c2348bb11b5233ca50bcaa512622e3c6aa8b83171634ec6858cb5110e317c6d28b1510562c346be872514161f644f98c5312e62e7c5d2881b142e247c50e8d75139a19544f78aa512622e2c5c18b8f1a16317c6d28469142e287440d8d7d13e6314c4b9891f1aea34ec65a8887161a1c9450587d9173e2e941b88a8d15620d7453e8bf1039e21e24f7c74f1946191463c89ef10f230bc5f84a1797062e3c6aa8b8b154a2b5427e881b1a76342c65a8887162a20ac6be87251416317c3ec89f318a625cc5cf8b0d0d8a285c6c989cd144a2fdc662874e943b2a945c18931171e35545c58ad5103634ec6858cb5110e2c544158c5f07222c343ec8d7d0e4a282c675874f143a2e944be891f1aea27346518c2d0dae02b463c814310f22f4c57a8bf09b4b2e0c5528ad517162e3c6aa8c5f161a1f646858d7d0e4a282c69d84ff0cae25046298973173e3694675891f0e9e20ac58a8cb5110e076c5ff8ca31abe206c4e64d5f89fa2b540968059158e357a5ffc4fd0c8a2ffa6d2caa51716249449884fd18be2c346be87251416)) (q (ReplayFast.packedGroup 4 0x2b1436b89ed17962e54675874f15ae26f46658a17039e21e467989fb19fa2c5449f8cf512e6328c65c8cdf15062bd44b28bc1087a2b745c24b0d8fb22c34686864515062f345d0893f197224c45e08ae71252352c58a881b170a31ec6ab4b95995e2e545908657124a285c5e58bcd127e28545138c23110e1b5c50189ed158a307c66181cf10f22c345528b591a812a965528c78972b32bc5908657124a285c5e6893f142a289c39286d7140627b45628c1f19862ca436281cf10f21f64586864512622e546b48ae718e224a46a98a23196635546834b2196422f624b9ccaf0dae27b44b98bcb19d61d3c6ac891d144d2c8650b8b2114ae332463c491d995e2f2c675874f123a328a5ecccaf0dae27b44b98bcb1406073c43c8bd9165231dc6d488871b1a24dc09384fc926f24dc6758b2f1432031c4fb8bbd1a86206c5c58c871a7127de63c89f717052cbe5978ad49b1b073c6d48a171b1a31e26a5cd4b18f12d665ac8c78927f24fc63c4af595ea31e2683cd0718f133d667a84fc970b2e145c78bac9a87350c5c14b8b97162892651cb8b194535566aa8d4898ef31dc5c14925924a2c4265cccb91901280e5c58a0295af2e3c5c58ad699872e3c6614931926230c25d0cb8b17422b525e0cb8b1781321e6438c7898e32e3c63849ed9716) (ReplayFast.packedGroup 1 0xa0e32bc5908657158a1b5c4f68bcb172a33ac3a78ad7183e35644de8c4b142e073c43c8c231652221c5868caf1846221c5948b210cae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000a0a0000000a0001000000004000088084000000020000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000a0a0000000a0001000000004000088084000000020000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000a0a0000000a0001000000004000088084000000020000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 86, 91, 99, 103, 122, 156, 173, 175, 205, 207, 213, 215, 234] 0x40000a0a0000000a0001000000004000088084000000020000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
