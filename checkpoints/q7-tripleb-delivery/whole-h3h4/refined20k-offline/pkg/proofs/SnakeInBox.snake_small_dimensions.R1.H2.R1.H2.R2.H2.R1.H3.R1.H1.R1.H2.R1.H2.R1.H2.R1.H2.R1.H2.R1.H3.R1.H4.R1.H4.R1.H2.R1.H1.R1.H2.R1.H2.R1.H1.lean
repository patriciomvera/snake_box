import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ba1742d84d) (leaf 0x139842))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xb5563234)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19623c45883) (leaf 0x148860))) (.fork (.fork (leaf 0xda14426845) (leaf 0xed5d3254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2246)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x107607262)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11f88e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2102202402803004)) (.fork (leaf 0x16625449883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfbdf03de)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e43a869) (leaf 0x146685286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12781e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c4f897)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13583a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023846e8d1)) (.fork (leaf 0xbe16c2781f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x20238460881)) (.fork (leaf 0x15e27c4788b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf4de2258)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3946686d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdbdb035e)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f899) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcd593242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x101dfc260)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x20220438841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe6dc6250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1a233c668cb)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1742681d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb956b236)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf0dda256)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23a472869)) (.fork (leaf 0x1021c434851) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10a60d264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21a433829) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x120890)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf63ea)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe3dc037e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11562326a)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021842c821) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11e88c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5702e)) (.fork (leaf 0x14224447889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf8dea25a)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf21dc2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0x12689c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd159b244)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x103e003fe)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xb155b2b4)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11c63126e)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xba1542681d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11b806)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023f4768bd)) (.fork (leaf 0x15a2444688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeedd63aa)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23a4728c9)) (.fork (leaf 0xde19c2782f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10413f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x17626c4581b) (leaf 0x185703604))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10960b264)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ce19c31847) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc758730c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a626c49883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe2dbe37a)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c578a7)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11462126a)) (leaf 0x1181d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 28 5 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x10aa13) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc05792f0)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x87)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12d8aa)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1121ed)) (.fork (leaf 0xfa1d42a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdcdb2362)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c48821) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x10e615266)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1b43582d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcf597242)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x102dfe3fa)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14624c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239c728e3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xc217c2b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023f478881)) (.fork (leaf 0x19e2444788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12c828)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12581a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1338b6)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0xf61b435863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15222414809)) (.fork (leaf 0x117195) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xffdf83ee)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021f43d875) (leaf 0x1458da))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1288a0)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba354668c5)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x116e2626c)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xd619c31843) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x6a054)) (.fork (leaf 0x16228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfadee25c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xee19c2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdfdb824c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2bc4f88f)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11161b268)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728a9)) (.fork (leaf 0xe21bc3582f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd2d9e33a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22844c889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x105e04262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x112a23)) (.fork (leaf 0x1922a444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeb5cf252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xb355f2bc)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11e635270)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 31 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6789f)) (.fork (leaf 0xc21742a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xb6565234)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x110a1f)) (.fork (leaf 0x1962ac45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xee5d5254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239c64869)) (.fork (leaf 0xde1ac2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd5da4246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xee19c1b827)) (.fork (leaf 0x1b62ec4d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1328b4)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10a163) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc6d8623e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x1a625c49883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfcdf225c)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x144858))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe25bd24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da394568a5)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x113e2026a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1be17c2b84f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbf57723a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x85)) (.fork (leaf 0x13e23c4580f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf5de4258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844f891) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x10de14266)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21b43582d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xce595242)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x151872))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1025fd3f8)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe75c7250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13783e)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xc217c2d84f) (leaf 0x125643274))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba56d236)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023fc78881)) (.fork (leaf 0x13e2444788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf1ddc256)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d239454869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd95ab248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x10ae0e264)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c53867)) (.fork (leaf 0x107169) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xca58d240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12222408809)) (.fork (leaf 0x10e195) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x102a03) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe45c1380)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x17e2ec5b8b3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13683c)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc357f23c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x6604c)) (.fork (leaf 0x16224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12e82c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c6786f)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x107145) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x110619430)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10616d) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1318b2)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1388c0)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1742a81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8569236)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x149862))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12b8a6)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a472869)) (.fork (leaf 0x1021c436851) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4d897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x109e0c264)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3a473867)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x17a2ec568ab)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x114e2226a)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce39471863)) (.fork (leaf 0x1021842e859) (leaf 0x13c848))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4f01e)) (.fork (leaf 0x19e27c4780f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf7de825a)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc678af)) (.fork (leaf 0x103175) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf61cc35863)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x134838)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x122894)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x110197) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x129822)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc738e3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe17c2d857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e460881)) (.fork (leaf 0x19e27c4888f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf3de0258)) (leaf 0x1ba344668cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xde19c27847)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x10ce12266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61bc3582b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x121812)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x150870))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x130830)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x2022043c841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe65c5250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11762744c)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe61ac31843) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc4d82302)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7506a)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x106a0b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe05b9370)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c5788f)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x111e1c268)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x123896)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b627c4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x106605262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13623445883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12a8a4)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb4561234)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11f637270)) (leaf 0x1181dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 13 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 6 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb5d64234)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10ea1b)) (.fork (leaf 0x19626c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xeddd4254)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd55a3246)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10760740c)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x101163) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc658523e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x610a212422843084)) (.fork (leaf 0x16625c49883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfc5f13e0)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43a859) (leaf 0x146685508))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x17e2ec4f89b)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11361f26a)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023846e8a1)) (.fork (leaf 0xbe15c2781f) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11d88a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x5)) (.fork (leaf 0x19e27c4788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf55e3258)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3945686d)) (.fork (leaf 0xea1cc2a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdc5b124a)) (leaf 0x1171bd))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4c821) (leaf 0x2b9))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee39c53867)) (.fork (leaf 0xe21b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xcdd94242)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1025fd260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe6dc638a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba36c6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xc217c2d857) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb9d6c236)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44680d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf15db256)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239464869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd8daa248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10a60d418)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc9d8c240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x18620c21803)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe45c124e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x115623444)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x10218428821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5d03a)) (.fork (leaf 0x1a224447889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de39c678af)) (.fork (leaf 0xee1cc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0x105145) (leaf 0xdedb624c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x110619268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10216d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xee15c1b817)) (.fork (leaf 0x1722644b889) (leaf 0x153876))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x131832)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xb1d5c2b6)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x138840)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb7d68236)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19a2444688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12b826)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4728a9)) (.fork (leaf 0x108a0f) (leaf 0x141852))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15687c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10960b414)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ce1dc33847) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc7d8830e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a62cc49883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe35bf24e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1622bc568ab)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x114621440)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021842f85d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x4e01c)) (.fork (leaf 0x15e27c4780f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf75e725a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x1822844f821) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10e615428)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x122814)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xea1541a815)) (.fork (leaf 0x10d197) (leaf 0x152874))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1035ff260)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18624c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe7dc838e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc728e3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846f8dd)) (.fork (leaf 0xbe16c2b84f) (leaf 0x126645274))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbcd722e2)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e478881)) (.fork (leaf 0x15e27c4888f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12c8a8)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x142854))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12589a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xbe15c27847)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61b43582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcbd9031e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19222424809)) (.fork (leaf 0x13e2644b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1005f93f0)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe5dc4250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da394668c5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11762726c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xd619c31823) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc4581300)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x72064)) (.fork (leaf 0x1a228448889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe05b924c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c4f88f)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11161b434)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c72869)) (.fork (leaf 0xe21bc3384f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x123816)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17627c4d893) (leaf 0x154878))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x11e23445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a824)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11a804)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11ee36270)) (leaf 0x10f1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 5 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xc21742681d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb6d66234)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xee5d53a8)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c54869)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xd5da4346)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x108e0a264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ce1a433863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc758723e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x640a813024043084)) (.fork (leaf 0x16626c49883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfcdf23e2)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3945a8a5)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x113e2043e)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 28 4 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbfd782ee)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12d82a)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0xf21d42a835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdcdb224a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f891) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x10de14426)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1b43584d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xced96242)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb615429813) (leaf 0x102dfe260)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe75c738c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xc217c2b84f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2444788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf25dd256)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd9dac248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10ae0e41a)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c718a7)) (.fork (leaf 0xf61bc3686b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcad8e240)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1322240c809)) (.fork (leaf 0x10f195) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xffdf825e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x104a07) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212422809) (leaf 0x128820)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1368bc)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xe61ac33863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12e8ac)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x109145) (leaf 0xdf5b736c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3345688d)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x110e1a268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd259d338)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722844c889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea15429845) (leaf 0x105603262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeadce252)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb2d5e2ba)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11de34270)) (leaf 0x3b83f0700dd1b43304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 31 3 (by decide))⟩,(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb8d6a236)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2344580d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf05d9256)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021c436831) (leaf 0x13d673282))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21a433829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x120810)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2644a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfedf625e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe3dc024e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec578ab)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x114e22442)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021842c851) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5602c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf85e925a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x108175) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12681c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1348b8)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1da1b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd0d9a244)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbe15c0f817)) (.fork (leaf 0x13225c4a889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x103e00260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1298a2)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb0d5a2b2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11be3026e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846f8a1)) (.fork (leaf 0xbe16c2b81f) (leaf 0x13b846))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbdd742e6)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c460881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf45e1258)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdbdb024a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f899) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10ce12422)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61ac3182b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x121892)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1508f0))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1308b0)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x20220438861) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe65c5388)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c678c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x117e2826c)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe61ac31823) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11f80e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x79072)) (.fork (leaf 0x12e25449883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfbdf025c)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e634c59873)) (.fork (leaf 0x1021e43b859) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe0dba24c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2dc4f897)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x111e1c436)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23a473869)) (.fork (leaf 0xde1ac3382f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd45a1246)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7a0d416825)) (.fork (leaf 0x17627c4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x106e06262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15623c45883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xecdd2254)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb4d62234)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11fe38270)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa22274c79109d113ae096828889d31e3c14441b5836a24c2273c62b139618b2272c7590eb6252a11ecbad047a2eba271c9370e9627843a444e186b20fca26fc6e111b220fa26ec6af0d11136e3c9828886530ca449b44d98cbe24fa263c2ab098d135e2e3893a84b3096449944a1894224fa262c931029611fc169447b85de11ea261c8df118513060a0822c897f24c42eb862a89670efc1dd828a895f06bc49844ad927e234c473849a89571d344ef87508937232449f4499906620d414444918eba1d5c146448f91de24fa246c9350a221d7439b448b8fd21f8c4a5447b85d20a1a22fc5d7106a16d222ec9310c6a2724317445590ee2102229c74f126d11161b38363050d110e204844181020362219c32f066a0a2a218cd9b1b550b5e16b8c0c885f0b5c605442d85ae3022215c2d7180d10a616b8c04820f041c5924427820e2c8a211c107164110860838b1e883f041c58e42b5856a2c5a20cc2b51629104615a8b12880f0ad45884403856a2c3a15bc2b715f1100615b8af687bb0adc57a43db856e2bca1e7c2b715e10f1e1728a9487530b94549439385ca2a421bcc2e5151d0dde0828a7285b70b6c531437585b6298216ec2dd14a90c5e16e8a5285a3291418b82d1146d0dae18b8a32855f248c157405f924e017a1afc371050d0c8e2e88632863b24dc23e831b85960c8218cc5a50b4e252a17dc93b0dba21dc42142df8dba21dc38542d9983e3084166c6f7059a24da16bcc010002300a169c1ab12610b3e49a830b00960c4a15bcaed052a2bba15acb0b161a05362ee814d12610ac657d898115f905e65938b2902df05bc0bc892f0bda24c2083cb1905322c6a005c00b15a62b02005c319020e0b9454b82d515120b7c53c82db14d20adc15a82cf05a60b5c158800b1b52369c4fc400b8016281a158c2b114290b5e16b8a1e85a70b4c51642cf859e28f215ac2b514990ade16c8a5a820f0b9416a810505b60b745558aad15362a545428a8714fa29d45318a5505f60b4415b8a35146e28c4512810714450bee5228a4105f50c665588abe862f0c5c510828f14450c5e15b8a2485f7164449642e595160a5c54642d5820a0b7c53b410585ca0bec16a82d1056e291c5248a41146a28dc5188a25020a288a17dc2dd14ad0b9616d8a6485bf0b7c16e82d914b10b7e16d8a6685bb293c0018a5085b729741498a5e85b30ad416a8a4a856b0b3c15a8a3a859f0b4c1678a2a85a70b5c1698a1c85af0b5c16c8da71b4a27da16cc00b14090b5e1588a1285ab0ad41688a38856b0b3c15a8a28859f0b4c1678a1a85a70b4c16a8da51b4627d216ac00b14050b4e1588a1085a30ad415b8a26856b0b3c15a8a18859f0b3c1688da31b4227ca168c00b14010b3e1588a0e856f0ad450b82b7059e367c6ce89ee859f002c4fe42b78562282a15ac2b5056e36846cf89f0856f002c4ff42b5941a0ac64938a088017248c4fd4009801226d400542ad801226cc00542ab801226c4005429d801226bc005429b801226ac00540078012265c0054005800a256c0034299800a25640034297800a255c0034003800a255400340018002254c00142958002254400142938002253c001428f80022534001428d925224944a3428b924e248c4a24289924a24a44a142879246249c4a042858016248400442838016247c004427f80162474004427d8016245c0044279920e002a13ac8fd001509c647d800a84d31c2400342618e0e001a11fc703000d08be3808006840b1bfc00341f78dfa001a0f8c6fb000d07be37c800683db1b2c00141a98d92000a0d3c6c700050666362800282bf1b04005415d8d7e002a0adc5e5000d05662f0800682af177c00341558b66000a0a9c577000d05462b98006829f15c4003412f8a96000a096c549000504ae2a280028253150c00141278a7a001a08ac53b000d044e29c8006822314dc003410f8a66001a086c531000d042e2818002821313fc001410789fa000a082c4fb0005040e00384f90009040600384f7000903fe00384f5000903f600384f3000903ee00384f1000903e600384ef000903de00184ed000103d600184eb000103ce00184e9000103c600184e7000103be00184e5000103b600184e3000103ae00484e1001503a600484df0015039e26d800881cb136400440d5898a0022069c4c30011034624880088197123c00440c9891a0022063c42f001102f616e800481770b6c00240b985b2001205bc2d7000902d616a800481630b4c00240af859e0012056c29b000102ae14b800081530a4c00040a7851e0022052c28d0011028e0af800481430574002409d82b6001204cc159000902560ab800481270554002408f82a6001203ec151000901de0a7800480eb04bc0004073825a0002038c12b000101be094800080db049c000406b81620012034c0af0009019e056800480cb02ac00240638152001202dc0a500090166051800480af0284002405380ea0012028c073000901360388004809701bc002404980da0012022c06b000900b603480048057019c002402980ca0012013c0630009009601580008047009c0004021804a000200fc023000100760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e0028017000d004600080150005003e00080130005003600080110005) (q (ReplayFast.packedGroup 6 0x20bc461418d852a117a0c5c92f031625fc0c647318d76002445b881712251a26344893281670a5c059462f8c5e24c2361c0070d85188e311892e8e430004366471d908224ea385c0050e151c4e3a489368d171a2c49946878d0e24ca14fc001053d1c2614d88248e0f1cec49a47058e7224d2255c4ab126d1c0e3a989368e031d2c49b46ff8e9a24da37ec295026110d614d843480f30a4c03c430b861624d2017c28f005d0c26184893482c30a640b04493853a124a0d6c1ad126106460c8892e8df7062c4974187830e24ba37cc18d125d063e0c7892e88c3118449e45b5852a16d2148c00705210c4e189893486230c4449a430d861a24d237bc84312751b96422893a8c3f187c49746218c4224ba30dc61b125d1b6e423893a8d9f1cd449a42ad855a2432365c73712690cae195893686430c8449b46c9918a24fa363c8c9127d1b1600489128d83230449f468d8d1a24ca35fc83d12751af6465893e8d6f231c49f468f918624fa2ccc599125916762ce892c8b27164c496459b8b3624b22cac5951259165e34789328a27165c49643dd8d1224ca1c9c6851265010e49d889f094a15da020c043008224d4289892e85bb0f741c98ae315622b045638ab505ba2a640628a9a87270e4c56046b392661a1c4e7868a8313062449746b1927e23c432f85de8d5324c40ba814505a51a8e5ae864116bd137e26f893a864724c431c83228d4324c422e81590c7a0a32341c051051519fe49e89a508c118d631a8a4287270e4c56545f38be635c233cc5f31add02360468a6e8c5718ac53f4677926a00f4029830c8ce331d419b8c768cd72eb433b8bae8cbb33143db8cc68cb324d418580b50619191632281df051a0014145465197ce09ec5f2464d97722eec5d68baf174226545cc464798ea1d7c63b430f861e24d22c6c6af0d0914b62c186848a0f1a5c3434487890e22d449b44d7926a0c4c4af830e86ef14b449641b3836624c21a3c23104550c9e286873484f709ec35b892c84f709ec49942e58ace164a16ac9310bb6155a15bc13b0ab10ad6497813b04ce0622158c327126d05e61478506827704ec26b892e820f1e043be8288820b0ef41dc8948819b31d41a38c7680170ac43238107056a0b6c58482b706ee05e4005810505aa0b945748aeb1562163454c8ad714d603322c6ca73150e193454d8ad914fa1634496464d952a2a0c5498aa915762b04567417982f22a8c5588ab886ef2ac41bb8abb15a2002c575464782e62cca158cb47168a191c59a82b1166d191e16d8b050832109c200c17316610b6e200864707262b4416d83771579191e573839315962b021c9c2db15622ae216ec2d1153d0b6e168817915490b461c986470c9a0b6c16e863505a119360468a708c8f18ac54046358c6a24b451f852d148118d649b8635125a29042958a3e8c6b24c4520805d147d18ce5f9800717e90be66168005185d0bb661d82f918760bb461e42f9926a18cc61d82f9187918ce49b8713187918c64968cf5084a33da316c62d1276353c4508d4c8c5b24d4316893b1a9a228c6a7462d925e35342378d4e8be724ec6b684a51ad50f1e6c582ad1b190ea66c980091b290dde0bc8aa9078e18ac16a8a8482f30ea40bc808d06ed05e63158a82811b29ac0468a6c82e72c9c0b98b2702f224cc2f98b2882e724bc59481731279093e5d6824f175d18ae53d809f14f918766378c83190a31d463b8c69134e317a0d7c35b054a0e420d5c931035601f40d74619851a0a5c1454617927e236c32888c88c1f24fc3bf85ba8c131fcc3f8894a8c0f24dc3a487530a3a181c14687631295181e3b0876705190d561aa86058ebe24d2093c9310c5e0564093828c8bff24ec42189dd108917b60f0894882b324c42ab81590c5d17961ab834d0515178625c85e10ae715cc2f1c097051517860a185748bbf24fc46089e511910d7e1b6835e8bbb129449d45cb8d5e164a2e4c3ab01620ec20b7c16f0be624ca252c8dd094a24fa2e3c1e503ce0a1a2ddc8d9104e232a2d9c46308ce25222d8c96b042516be4978169125e04e40dc818e8b4f08cc09c82148b4b129c11b82108b23079c03c443f8466079409a8214887b10fc21e828688d3119423489488b171dbc3ba828c829f24b42cb814f0b2515e6219830c8aef20fc49d4575846608aa2b9c2230452023c2b8c235051515be34f84090adb022c06c456b9a6a21ec69b45698f821f141464559841e259c10945578c5624c22aac801101a252a120cbad04822eba26dc79509b5154e49985ef0cc61a1a2a8c7150511153e6b984bb1ae9150623e85408a9b24cc356865f0d15152e35786888363260c0d8454989d22302192c325126d14ce40885328a8f2d8c5bc4545975a08e45d74543901e1f822a0c2cb065914fe4dd859c8a7b24cc2f4868e8a771bd445984e28a7321a44ef886c8a6f17bc29ac5bd0b6914ce35d89128a63357414e8d5e8a5f33141e08cc68a33326465645179a020a6c681450b9aee142a288c937090a0c92155c2ab1b01142e1558d7e8a0b21d4439894a884b206421289368a0723ac473894a8a0316644dc859a89ff23ac35a891289fb1b8c49d44fb90ce27b443544f9926e121419344f78ca616d227ac931090a12ba279c63b0c7e252a278c9350e6a278439942ab9af60aac6be44ef8bb62192276c6650cc6) (ReplayFast.packedGroup 6 0x16de2db85b4916f24dc21286ff116b14a449648ad95b22b5c454c11b02420a2a453c5b5051101ee65e8cd080f301ec03c48a5981e0aa4608488780aa059a365c6dd0d9522160b0828a891b227c246488387b20a2a440c10f022a165243fcb8d174114ee294853a90fb1434144415b8aee056c36d47078b3a270428941118d9e0444383476b8e4a1c9c36d47698ed61da44a547fd92761fac3fe486d927611ac49785c511461b92433c6970a79219605f80c1050d218e24384850e251b6636c86cc90b324d4235803f0615215e113898304512126144883702f1211e3e581b28d231a5c2f48690908b24bc32c872f0df5210e3328821103e13b2420c1250246252241fc5f902da0e4a41ec393139a1a2a41dc3710b8e0a1c037820c907308cc0a0822a906f17dc2fa8288905b05ac1434825813e164a411c93b1296141444c86f6824f1c4c37f81f1024d20862f885ef051118fe498845d0c7e18ec281481f8a1a05e240ec0330ad9206e14385c7103116460a386fc80ff02fc03f437186e202fc2c84819826e058c37e4811846a025c113480d853212ca404c15102a61662400c93b11ca1b8438e47ff8bde14d23fec93b0db61b9436e85c305191fee414882b05111fe636a87208f9f20a43e747f78092013406f47f5896a12ec36047f18386072425947ef850e171c09847eb90ee21e414647df84f609dc34547d9925e06f401e818a8fa325ac1c7422b845625cc11641b1926206c425747b789461edc34747b385d603043d947cf8dae1b322b6c2670ad91f2e139828112911f2635386950d111f1e152829e82cf00cc0608167005d1f16164829e88871a6c05f844280ff099c03f80d88f8709ec13b83928f831a9c349868a8f7f06e40de84b284df097c137868a8f7b061c4c381888e5f06e40de828a8e571cac39785768b23026c03f85908f6f129449d47b5925e099c09b81888f6700d40bd802e8f5f0bf417f82868f5320bc41882888ddf20bc37787208817102c3f789348f4f334429747a5926617a434b868c8f4724cc2fb858707250386070896901b51e866508cba8e7f328465a473b98f6324239cc2d918c91cde6278c648c67313c63542ed8c660bb2328cbb3178919165d98bca8c6b141c5ce462d97122e72315cb891745107e20f8b7882e705cc5aa461996762d52214c173169d108e59d8b4e880f0dd43288c7c86eb0b642118c6685b30b641ba84070852305a16cc2d918a10dd62f983750e7e2f722f9c5890e762f1a2c4c5370e722ed229bc5070e6e2e7a283c5070c6a2e2a283c41f0c5a2dea20fc403083e2d92201c17308062d421e7c0c30bee16242c6892c82e70f3c0b98b3c89ef05dc499816902fa141c497434d86ae1d943b6834d0c31135632181d70c8912f649985f70d5e15fc34244738bea20ac14a85d70b7e13da218c2951062198c29b42b3897a0aca18bc4d508e50b461688ac7062e18ac56f43cf85a20f3c2188ac88a6314c42f947438e8617ca3cfcd331a811e766988d408f3734cc69f47839a6234fa3c0cd171a4d1de668b8d248eeb3394216476f9986335a3b3ccc119ad1d8e6618cd48ec3330466a475d993232ba3adcc71190d1d666398c868ea731cc64447518842316a16bcbd105ad1d3e5e982d68e9b2eac5de474b97522ef23a4cbab177d109e5c08b948017002c5b8441980162dba168c41905a22a8220cca9d156d0ea66c183a88803360c6c342db85b62d621b5c2db16ad002e16d800b16b50b761b58b3e85b71d24200842708320b7416d8b068e930dac5a1474786d62d021d4cd8507510aae6bc82aa8be735a42f946799ace19e2298cd4b0a611d0e6a48530885f351c21746319a8a10ba216ccf3085910ae678842a8a2f33bc28b863119f5145e28b8d068ca3318c211c2d91899108660e84228823306c21042f998321042176cc15080d0b6621482ed05f2304c16c8c2285f30be461842ed85da30fa16bcbe305ad0f6e5f083da86f32f7c1bc463397b60dd2214c73f085218cc5ec865117d118ce3198bf68e7f2f0c39dcbb10e732e6c39bcb870c6b2ddc316cb61083f2d34201c17316710f3e56e831682e718ac0b9841f08062bfc56d83ce82e705cc595462b958a10c654e8ab2811b28c404643c7945e02321d4c43107520f1c6c843a987523662218c4310c560f1c6c7462b8752365a298c5311ab618b46a945318a62358a217c42f1ab218b46a8442f8a623582216c42d0c6233fa216c5171a1510ae215863119f910ae28b8d088847108c21582d9185510ae17c8c3888470bb462344218842108c16c8c2888470be461b442185da3112208c41108420b64613442185f230d2208c2ed1885101e203841105b23092208c2f91865101e1768c4085af0b5c203865117e1101e3198bfe87b710bc1ed865117dd0f6e3198bfc86f310b41bc865117d90de63198bfa86eb10ac1ba865117d50dd63198bf886d70dac21182dd160610421b5c173165d0c5e18b8421080e0f6c580431782e62cb2046c3790c5602341ba831706d618d239ac82d12751cce6aa84871aad1096212892c82630a540ba814502611b3600087190de21b32296c9330d5e14b22ddc52d126516c611981390b62169a29ac2950a69164614985908aeb16ec49f4533828215d2004c0090a6514ee29d893689ff002427f42df800a0b7a22fc93f11b6))) (q (q (ReplayFast.packedGroup 6 0x100c20f854703822d2202ec05d0a5624c202bc05700b60842502c47706490abe15482ae940733344a0c96319ba145a446c88d1a6d07465ae81d116bd0196032806b0421018e0318067042123ee31e88fa920f006c00c88ac8f3f24ec68c8d1d1a5e1e7c39982ab120e142c33c89410c611b5e356892c868b31d41a28c7686a31b5c390434198ee31d41a08351134f24dc323893486ab31d44d38c76868b0d541a28936940324cc2f486ab0d1927fe49e846b13fd154638b855093ff118449085f912611bfe49b880f0a521bfa4fec92d101e164a4fdc0bb051527e65d08bb68c3b187448b4241807206f40c9423d848208f44a44571846615c24fbc03f04ce035a40ec3fb018220724fac93b0b8215da3c6c7890f1a0a224f9c0350615266e499828909da16141c942b1926e0ac44cd832493e3252408284a707191406280892c93df23bc2ba47c588721f124f2c2a50629266609b8192917f09b412e845b917e24ca187c935061e266418641dd88b6115c257404b8096014406b41d983b207744a446778cb219dc14549e399c234b421589e192c234824eec92f02d626f244dc69911360ab24e4c8d9139127664cc838c8b2305d42c849c59266161c4e249d582761afa27ec3b113360eba154c2a909fa24d24b4c39112d20e2a4e7c65713712726204808b0719271607880ed138a24ca4e0c9c1127521a643789c910d113d649b8931009e1214192805309e9272e49d88d9104e27024dec92f08d626f24c5c98b1265271634b88210d0d270638e89c50db526fe00183cb051526f601f81888af324d41718578937304d41198558936b17a449749b38de61c82466c8db119926c608e826301ad26be41789a0935704dc133820c934724d4204885893431c543fc499f82de11824cec9330cae1a5c359499784da083234fc69f01ae00ea063c0c7019225224c6c5e9117d23f649d82890f5223f2036c06d0261262e35587a28d37209c47788cc89d704ec37c41ed8d2e1a6c37d410b821607b4275498998be24dc63f8c810c8e312c39b47d191e21b020efc0d900c6036a0ebcb5d16be075c0ef828a835f0d6c15287d1035d261e0c480930df526164968513137e166a04ac20d012a08424c0c935054e0c4a4bec5290a2525e609a813f0df91a461ad82c90f8d0dde357869080bb01741bb893692eb0b4456049718afe17c44b7c523103d25b649d86d500850c2649a830913420c424b3c38713520e2245fc58309b91dd64d284e08e8f1ea43fc42dd917e2d2c498892f166e070416e8b5316cd103e20787748a2f103c28b42ed917e1d1a16cc8a505d9023645f88a5011a0b6463542f9914a0be22c4c8bf011a16245e54411914a10423a8c8a50ea10dae45f836a921322fc16e4173811a22fc0b942db917e0b6a1bac8bf114a02341ba4739811a22fc45287388c6b22fc04686348a6f22fc0468536880f023445f88a5080e3242214c08d117e10a22f9c8bf011a17ca3a1c08d117e16245e2441f917e023420f4403917e023420142d1917e02341684507917e02342838ba2884f002c21347338e661d0a298c7330a6110be399842e8c631ccc318478192121e023bcc9090ef110ae207842a885b103c673842c92c724246894961921234524afc1490df9256e0c48049031d16362c6893284b324cc4bd825892b315145dc486b851a1fac375886a92af249c21a894881bb037c4ae80dc91831bc446049558f0a1e1c144414788fe051c1694953878a254605b828a835b06b44c581b4869b31d41a68c76929f0ffc01a80d8879b24dc29488b30e250f161e283cd1291253649a833500760c424a3c93f0cbe23cc36048e9993a14bc47449458fd6209c29c46858276171410a454d9266197c499854d0d5a27343424943904e1fac37244198f52106414449418ad634ea449cd35112634da49cc08d117e100c2a3841f0d462d2a495c927061924a613380d8924f0cc41998948924b1c6c491c8070fc10b0621982c10655145606d896701bd142628a850902f1248649e846b02d2118248fc085046a085248ec03f081215b248dc14b0365246649983dd0d1a15fc276491798c224dc6418c85122b19c46348c4918a513861fd84e0922731fc640867118921cda488c2ab0cf2142c483490f8e1a1c44144490d88360d641d54905850e04dc10a44199276236436b8576801722fc20c890d1692242c482800a921b0dac005490b83822cd2484cd0d0e6a343a45fcafb02762bf2399c7331279229645288bf1269241e6c483a8920b0b7416d49038b02148440f48958d462cda096c12d0256164a449c89511260a32206c405081a2522480c5810a4205e247fc055125a203c49b48fd8daa15da450c2cb08360ed22bec57d0b020a22365c033005d04362cc810d0b2500c60188047005d1686450893a8b3f0b1c14f44e789ce24c219ec5a10b3e252a0a9c93509221b2c1464091867a0a2a03cc09100f105460a881530b2923ee31c828c839f2d740e78b5e91f31a8c47acb4b084523a665288dd99723332168cab105a10f1e08e8290811b0f1c020808c91a731fc468cc5318d119265ae864916bd011606e804501b107065ae81c116bd0f4666283d1198d23261478286918f347469548c5970a2e322b4ccc50ad2331a460c6d30e41190e5ae864316bd22fe60784fd1821103e674840f19d5) (ReplayFast.packedGroup 6 0x7bc53b893c83df29e4496412f83de2a4c1ef897b151a031409781eb08aa081410989d109ba2a1c434421383de11bc25181ef150a21a437586e9126e20dc49682e1151e1abc5488212840b11541ef897b151a031409781eb03de24fc35e8657150224f408080fd0cce0fe400286eb040a24dc5178a9504da0f74357892c952b11ac2d8837b002626b2333c66710d12a4e541892e94ff1abc49644dd8dd220dc26e892c88df11bc53f4a9184da0f72547c03d066a0c3a542c10101fa199a4d6c03d0af111561ef83f9151a07ac0f7893d099e24fc32b8a8115090f7e546893503de26b449f865703d60f7c547813b08a92a3e5428a83125d2a16045800504ce29ec2d8828b150629fc01c85a115092a364bd893294f3106c53c8529126d04be0978a8d03d6199449f84a112792a3649984d10d792a2e4f08d2c95131c6438d8288830f061c4d6893e950f040407e87eb127527ce20489f2830f061c4d686bc94ff24ec43b86da8e0b1024382482d82e220b253ac5b106f5256e32882d8842700142b88a750425061e0c38657127a134c499470580760c52333c7eb12750dee2b8828b011208520c3c37b0efe0dcc0f581ef0812022c49d8455150621dc09d892f0db6099c53d85b1007e11bc52d8187009a035a1bdc79304c207ac0f7893514fe0dec53f81ef0cce07ac49e8a8304ba022c497816d0b4e24ec22a84b310ee04ec36d80cd12b50dee499865709da24f438b837b0a1a1f34382437b811624bc13385b1096624ec22a803910ee04ec36d820d019a0dec542c187009a035a541c93b10ee2702540c13b08a929fe49a878b06e609840fb893b05be0b343758a7f126d199e333845494ff106c53ec3b312e60ed2130c1f104c221a222ac455127509a65c28545171a27e20fbc1f704d221a253dc267123d29e6212841b126e22cc375886904c21c0253bc9a507e529d608080fd02761c743f5893a94e71cbc538c139032529be56c8ad70b5a16ac4a5472185121e343904a6d926e121417a832094d725d4534ca99018a2a6a11fcb8f17421afa0f7c1ef047e21a2533c80f0ea929964948c6c935b133c49e44a1896a0d7425189ad09411956143809b0755194e3298655051117ae38b85ea94c7159c3d843fd827615da1fac3f507f9038602880e094c324cc32b86b28bcb31d42f28c7694bf0be45db8bc89353027414543ad875626a41d64a5d94ba1b0212cc1e304b10be645282f885b3229416c43db914a0f6a3a7c8a50e9d0b5e45282d686eb22941ba4739914a1ce2203c8a5080d29764e986bc94b70a2c25982a7071d29662ee86bc94af12e452ac097075d294e1ad82bb85760a7a070c03901c1294649985f50a59293e0a5844c8c3b31bc30e44c3927e1dfc2614a4d927e1e2c3604a4b8cba32c2462cbb90c9a19ac46249b78bba236c106412792621c6c093464b96ba192c5af476d98ea1db463b46bf8a8a2eda236c6bf019b11b42d08934812331d463b80cd012118864db8620949304ec41384de948f1a5434e894a86ef195c1bb4a4588fa113251ac5630b25179e07780f30bce16f42ea8a34948720c429a4a41926e10cc27c4a3f846e08c44a4458b98ea162c63b4a3d8bb216d251dc3730d8128e611582330ae522965eb826d17a90b6e45282db13222d4a16dc2db16d526465ae8b5f169626445a44a37991a0dcc6454a358f52229a4f4c9e90aed28ce2ee88d9071928c62d185a9051912562ee84950d8d28be41b81a910d1257e0f2843b12bd28b6045826714570834514c9930415289e05780b1071d289605e80b9071d1106143886508810af615e829e944724ec38e89db0dc928862bd857f051101960df81bb1291018e14585710112015e031806500ae02ca369cb370c3224bc5b38b6903822d2421141078da6041c39049d7999a333c32e8cb10e7d017602e892c8a4b1494291832087fb0ff44a449c99a7210ba4b5c21312d608524cac77f132907160e281cd09650e461c7896b0721265646c880c92c71ab41c9474d89a624f23a4c74d0e922eb45d78ba5132a2e624b0c93b11b615da495c7e70efe1f82472c00d00220d7c162841b0755203649f868f13ae1af23b9c0c3018a1a1a371cc7518ee19c43b98934894b1ff449d87eb094a271c47286f705f61b8c146880d0721211e49a85b312551e060828949094e0e2a3bcc931077a0ee43df8846885b10b43c04379885a1de217cc37905f10dae1b58b6a914b0b6c5b6478192c21e0228bc9611a45108628b8cc919bd104620888a5084231724a1c41118b124a62088c568a2f145c4b1442b99c610aa2e1c0fb0b851d1e07a87469207250c49d4419883224ea038c5dd139101b6038806c8bd717ac481450f8a1a143c494892e91831c3446049af88360b841f9414782ea051a45bc41b116d1b6641486d890cf219c49947c18f8224ca377c78f0ddd1f263e48932918724fc46c88271185167e179859e8d230ba421c8690907b1e4c4d74591887616420d6c1ad12611f3e41e89328efb1df43e7461985da186250fc3591141287647786bc9437237c35b48f391e61ada50cc439142f10ec1434a158cae1a3a509c8d9127d167e21c859e942333842154a0f8a52155a2e1c5c31275283601a80de824f149c0934a0b8ef624fa2e1c7eb0b861c72504c9270625103e2078778940f0d041a289488a57)) (q (ReplayFast.packedGroup 6 0x96a57fc529029d28d635785f5106e288451a4ae5807e2b922a1c5830a852bf6666842a912f225c43986da84b324cc13b82588aaf24c4357855695f7250c6364af98072062a4ddc09f07590b5616a8930934314144a588970ded229e41b88a682d705ac4dd47fb8ff6268414445f38be62bda4afc16b12bd2bde630893718aa24446348c490ce22b0a293c2890ff616fc2bb42d5906e0a2429386ab05a92ae64c3828a880f24d417584069103220455c4af595b228c456b4af385a2108a578cc6d15df320c4fd4aed807e0ffc06c4aeb8946022c1084ae995b2210456b4a9b94a62a6a567cb85171a18ac5674a8f925e099c10489bc950b32fc66841db96ba076c5af49118c662b0c504864718c21cda1a7cb850a6e15144ad424f947e0d3c1a44245975a2ebc127824489ab13545ae474f9a6a21ec69b41078e2a03dc08345e781ee19842f344118e9e104216bc2d708211d463a7875088030b5c3a842ab855610023aec9110eb9294e4888caa93f72444654436b86d627ea16dc2db13f50f6e5e783da936f2da44db4127824e24da4b1c963126527ce542893293a32744499461f8c3e24ba4e7ca8f126926564f989348ccf199c49f44a1894224fa1bbc58306ed170e07f85c2876f0efc25c83590836025c16583b692e3265449f474781e21d1a388c1eb139d196e1518a528c6b1c444b8406d80e601b20a3c1471261176632d882b0bb21ffa02fc05d00bd02f603580bc85b318d416c49238fce248a56fc4a314590ae656c8ad715be22b214fc2b9053d0436356810c82c724bc0b187b48e871d0c16c4ae7811202ca4aecbb70c891626573823e86930d242b842f98276083212dc58905f10966499825b04b11b1608482888d771aec36246518a8e18aa31ac6350a8a19422abc5210aad237646e842a8df3063c4ae86f885bb0b744db46d38da626da504cc8114112b9e5708bb695cb0ffc18a40e581ca034c4a44aa586b20fe41f948d391a62a92248c4910dfd2afe56c8ad7157e22b2571c4131291258e51089628a072b6456b85ab0b5a140a570c66b17312b6e56d82d895bf00145184add832204ec2bb486f90ee1bac437486b820603f4080886a952f06ec54b45178a2e34b256dcaad0ca11db66258935126e3184338873a8a5731d463b876d0a550f3637883cc93132cdc49789311696070455b435594120d544c44ad598d22b0a569cad9024a2b5a36bc6d715a303140618392959f15145db4acd818a095c1c94acb86b204141da4ac9807206421a3c273068d2b1e5e683da958b2d9c4db465586be19524c0c32f1301135626a8b5e958731fc5044abf853228c255ec87510e624b435785290a26053c55dc3190fd52ae628e870086930d2451f4ab78846151a55ac27305211b3e020803f0d9d25fe4c98224841f083c4bf821095672a544964aaf8a8e2e3a2e4c8570b9215c2556c5470c592aae1ac87718966178a371cc7518ee1b8c3b8894a95533154634414d829a089a553cc7f154b2824652421b8432086c1d54815902a2822551ccb91405178e1da83b1057e178a550cbc905f12a7e2a38b8f17412a764888cab0eba2a6e65e876f0f4e103c508878313c234b469d86310a612a66162829e87eb24d417083f48c7304ec0c845f38be60b6230fc6390b82187a54bc2650df52a5651082891527148c0bc4a8d806a00ba543c73b0e7d2a1651089d18d5e16344e883dc950319c4624473b8e6e1cea50ac93f11be285253fc9330cbe280253cc92d1026159c2cc4a69907215ca350cc750ed231da2eac6610b6b17542da4323864624c4146851b0d411d9637587650e01244e5a489131261234e6308937126a312c33888d2922710a44894a378a4e05e24dfc9e1137d10be2178530945f205c402850487970f441458cc50796331a489c547112a0f7a40acc61126e315463489128d8b205436249c980ba06d2116c231045926fe6968d1d1a7634ac4e485308ad3331466383d1137e15a250dc4bb096a15d24afc13712bd09265d68249175d174e3f5886f0a721bac2e9828c937704dc37e49398ba614e23cfc297051914d62ec85348e731ce439d4679926e114c4dd87028a571d94146450b8cf2142a1efc3df14d214aa2a7c54f0f3d22961ef8a6912711cee51b873a811b0f7c53488a50119162653483df0b111d7651b875c8a3328dc28c417394d205ca39cca6907be1ce231aca6907be18d229bca6907be14da214ca69085117ce53483df0be51d0e53483df0e85107e53483df083d100e534840285a329a4168454787be151a283c3df14d2141a213c3df084d002e1ef800b17022e5a155c54f0555142e2a7850a941328dc64a49fb87be2dfa4dbc3df16f9244651b8c968a7f14fc2cc43f587ea2822203c93507fe21621bac3df146e29a41ba873b08aa101a298c54f0a6224424bdc5dd0116259a4bac08b136d1fc61ef8a690852151c485841e848b09144a446458c8a0be20a6c14d0aad1ba649f88db14290d861b0877f071d199e35b89eb14751936496880f12f902f605e80a305151376034805113f504fe0a5822a826704fc09986fc88df24fc3bf8a1a88ab317c1aa8c60849b2e9c32641c58fe207140824249849a092414543df96e607ac5ba421397322e944ac403d807a0c32102c93307ba29fa0f7ca6912e9061e3578918825f0d6409783fb030e) (ReplayFast.packedGroup 6 0x32423a8a911a5202ac4ac806f00e6171c1ff86710a8a2e6458f8b8505da0b6c5c88ba51772109c3a58bc1158e104449d88d719621cd415488d9138221ec2b5824b1a32106c6b2848504da1a7448f82b30cf61064181863506560ac459180af051615c418f88388833312c5398929166a1d6447c82691542314c30e875d15362c0c51785230a26053c55d88af09fd0ace20d821b01921cd426784850bbe1f0c25e8419097620e40d9863505662c9a20cc5df0f8612f425d84f5164d0e061ee827b0d5e20e411586a9046a013c14580b7015e29f21a4c0c9099e24fc6a187870f0a208410d80ab0e6a3594154893516a22554510828f1522171c1438d2900e60aba18fc19b02c10ace0248578855f1f2449a86351732151458f8b85084e1d2c5e08c49080224ec44f88d91a320bb416d8b91174a2ee45638929033a0f7415686b50d5e2d5c5a58aa116a62d0c134419d8a8a2e645c282ed05b62e445d28bb9158e24a4213874b0802318463687531276227c2bb813b1a3209b45958613123e2d7c59a88f904d22a84629891718d21d7454d89111586256c1a08345012218b451f883902c2151c0ce88f48437133c06487350d6107be58b88c3143607ac42b4175927e195c46f8b1c81cb144c0a78aba80af15c402b828a819324b4267893f090a1fc40f586630cca03942f8899f1042033400080c9083204ec098895881cb24ec15484cf127e272c43d882711ae236406487f103d620d420d848506e211d40f78a1b01ca013c10d813b0aee0334230817503460d7c593421b8262086a072c2a9099e24fc4e5893b03de15d44758a1b019211d43f8865706e2134c43a882711ae236433181eb106a106c24285cf055e118426484cb02ea092c1af8001015213b45108a7d0a4a0cb419087c9066a0ccc1988349164e034c072813b100a208a0f7c4cf127e1fc432b84d3178203241b8848512760aa44e5887b02ce34a446b8cb10ad6209c46c8d190ce220d45cc8b85084e15143a58663083635943bf837312aa33640f782b3060a0c0c31a8b3f16890ace1768c4b1a86248416d8401166a2e4447c821304d22b1c550892918a61d6430e875d05662a6c581831f14fa0e02159c47506e2106c24282af08c2092c15241678972290a072c27b0f96209425888e481a7156406980e50f96098c41c8166855f0aa424280cd060215dc196813b01521fba0b3c91f1641032649a84cf127e1fc433181eb106a0aa449d89cb11ae209c44f887b09be04ec09880c9099e24fc4aa828f06e6106c1b88287015229f41c040c993de286c098841b090a0dc410d83210152092c23084c90836173c1588321019202a414382af02ce0aca10dc41b009e01541af8287164e172459280a91306086c0cd809711091fc6267893f0fe217c42f78955118624ea4e1c59b13861652521c2cb149d25661b88475050d1fc626788351732359449f82a9090a24ec4e588d911ae230c41386c719621dfc3c28851148625543a6893b139621445218a2110a634a466c88eb10e621d42b5882711b234645e08b190f922c7c25e869d16562e145588b4b0a062d7c2a2842714d60dac3a582ed17222d4c5d28b4312b209a45638aa10822250c5ab86710eb22b043f8862d12b6315430e875d1a86248454d8b3516252d5e49a8c490c6a1b8c6298c610eb218746348d430f6120d649f86b1106a20cc3a68a210a992d562bd854c875324fc46c83a896a324ec44f85bd1062137a479c93f0cbe23ca262c24b050e01542624b4f838e0a2a5a6c04f06492a460558a168fe709ec54845098a120a32116c27304590ab63f982ac968f046408fc11f05152d1612584609453160c4058551125527be31a88c109d9265e514899691af24fc3bd89ee855b235c1564327926a1c5c19349e98132082a236c9e908d92c861458433009e0cb2125c17b1641091e125824705152d0e47c890b15892d066a1863095cb312449a8ac312220d14572488d911a34d2470c93b0b8221e437b4057810a015a411c93b1046227449d882311c215da59fc0a906552cf605b857094e70b8c01f865914e615e259dc81f167301741584b2f965e256a599c7eb13812aee439887515752cc613680d88ca71a5c3298686965f229431649f9971a27e45504b2d90820a4247cc619158a23e44db4b25803a2c92172c6ad05c902d605a832a8b9f02bc05a832c8b6f173c2db4b2b8c16180c2bb4b278a662c9a594cb230ae52c9e2b98b25816e178a591c04f066a0ac2590c175050d11d602a87b2856711c41598474963f195c34b8b18918320cc4604b1d8d6e27b43474b1b909e19e258cc68713861a3258bc93f104e1ac21edcbb707b5091609c828a847f3184316823f1542314c48b8c690eba2a6c1228910962b18b4535898896270234561424592b62b0c1a0824495e324a45784b0d94d62c3206dc03f07fe036a1fbc3f7082629da243c48712792c46641875c8cd7256c335834e961f191c6254b0d8c322b12585c6e3000e281a39ec6e10e792c26497826713790bc61788a98960f24dc62f86470e752c1604882970b1527f61ff89ae8f631d744fe45658aca1ec2581c93718c219c456a46c98cbe1b224fecac3153522d645a89fc87531ea440642ab85560ea2580c05d10c52b96122895a8ac315842c9453b926e204c29d4ae188d62b9212dc64515c2)))) (q (q (ReplayFast.packedGroup 6 0x1e144108b1f170a2e445d28bb900161d2c5e08ac7082224ec2b580c5196223643388d190dc2227c5a884df150623844aa813b05662bd431a826918c22c8c1d1832b15421d6c2b883330662250c0698c6d03d6320c1e787730eba2d2c595861315362d7c59a85f285e31a3c50a86bd03d612ec17886e1113e27bc26f831f13962c8c1d1813b058a21ec2b8895903de15640398097068e28e4145828102c213240cd82b1124e129a178c5451732134c5e08cd905e234a41ff867106da2b046a1845905590db620d8aa4863f24ec267893f11b21a3c0f5841b015a1214370889f13de137c4e58b2314da0e8c09d887b0ae207bc04b8b211072050418f42f1887610e44ac42ad956229ac17682db170a2e445d28bb900161d2c56384111896101c1858929166a033c3ac88f915ae09a44528aa10c5a314c4ad861d0c661ec2116c9710559081649d80ad099e17ec49f80b5090a106c1ff847508560dc4102894d05e225643f78145026a08b414a877f1186286c3328811051610cc184422d815a0ffc05a84cf127e11d449d842b06e208144a682f10fde256409a8145055e235c20d85fb045a286c408834705160afc26484cb15950c261d183090efa2a24020882107e50bc61b682f0840b24ec413889f0a96137c1b68204845b133c49d80ad0856235c1b8847507fe106c2fd893f016a0dcc54c89af0992132c4ac87ef052a051409a89550a9625341cd82af096225cc116892707860e6431183088737172440883470bc60a2c1cd83c90785188e06789568a9724ec44f854a8787249c2428a7d065618d415780e9078a0f0c590442b87fe24fc15685830e9a1532156c93f09a60ab42a68373085517ee05a847503ca171c1af82f0885703144d743a984ce2bb21d1c32f07450c9e28c8760855f118c19984d6833b24ec2de882b0aed04c6581876d194a1cfc65c8ccd085610844df40ad925a24ec2678935113e1b840ce80ad0fce0c9c08340ad899e24fc0ce893b11b204c439a868f0cca07ac49a86e113821af413a880d0976350c44f89f50aee28545a88d651a32121466c84c909a6132c20d837111ae15ac43d885313de32c469480ad18c231245cc8b85084e15143a58bc10802106c66c81eb126a01cc1a38ac105a20bb416d8b91174a2ee4563892918da1d4c2fd82b304d22a84629891718d21d7454d8ac3160a281c2538710815b0ea4027805515820d7c14382d10b9200040568097144213b4410832b14fa0abc05d85ff82820a2a2fdc0c509c104c60ce893b099e24d444f86e102621f9c19381068263067449a84cf127e24ec46c889f0dc202d41b888c3104e07ac4f78577027604c41d4805506be152a1d4c41b090a0c84162886509c10ab649f854d16aa15fc1d4419d926a24ec44f84cf127e0ab45a888d91aca1b846248d19016a1dfc3bd87870f0a0dcc4aa84d319b232c45108821051e18d45e087c90992132c2a68b1f18c22e645c2854514d60dc421382ed0e960b6c2008b91174a2ee4563892918da1d4c2a587350aee27044fa8d43056609a45508c53122e31a43ae85ab1a5215ac43a887b15362d5c56188eb0d6a2c142ef83dd028207ac0ce45ab8b3e285a2a5c93b153229243f744f58ae20cfc51f4107927e24ec370860f1186272c413884f020e13b2156c69d0559130e000896289171924325828c883324ec2e088790bfd0fce3be8a9487030e0428683370e790e8e15f832a870318d459d434991f618da181ca6b11f10ace17688f916862cd45a985fd0c26152c5a5423f84da265a10dcad90b562b5a10cca470c45081609d87ee81d3249c2d98312816b0bd405a892c819324fc32b84c2816b032439a82a9099e24fc49d88d91382106c10d80ab090a134c43a887b10e602d43bf860f02ea2c7450d88eb109e07ac331866504322564039806f102203a42c1877f0d9a2a2441085430f92122a074cb2301d210cc4dc838481d3204419582b1015e0a2c2b8831f147102d615484cf127e24ec46c80c90e6a086c54189c110f22bd446b8cb110f615ac05583710496134c5e08d19083615145cc8d65090a33641598175163a15d450d8b8503d6214c2138d290e9602d433883ff12b201cc037881115820b4417682db17222e945dc8ac7082211646a18205189603a44948b350eb223e41348aa118a618743ae8a9b158618cc4ad862d1562229210cc9350fce227c19387fa840b24fc50d88d9163a07ac40888d7060627bc102893f11b22c7418189ef16460cac05783a30ae207ba102c32b05622c8c59385c9015e08640cd888481d3099c53940b584362e642a284cf01920acc0ba8b85084e1d2c39a82a9127e24ec46c89c10aea214c6948b1d03d6286c66c88d7196221ec2b580ab06e2092c2698bc11a32106c6b289351892227c4f784010aee31846a184c9099602d406284e0816b0d240398ac105a20bb40ce82db17222e945dc8ac7125231b43a980b50bd217ec2fe8b4b16be2cd447c842304d2151c550862d047e314c48b80e918d22b9454e40b5890a0f74102827b09ea2c9c1118a39074602d21a4c0ab10ca1382159ccd9099e24ec064821b11ae32c439a82a9127e23644e0887b10ea15ac1b884d3083602ac24287870f0a0dcc41084590992132c6a18a6b06920ffc23a895907e6171c14a8073018a25541c0821b09a6133c49f87c906e2) (q (ReplayFast.packedGroup 6 0x2bd449645a185121484424436b86d62d7416d8909166e2cd44c78b5e88e324d42d08470845b08b449b40e985c603a2362c9a11275193e1bf86c48bff1d3449d42f18bfe24c212dc25b05e1149e077864e898b131449845078a4e24ea20fc41f0a0d041e0778106946b28d44964835906a24ea51dc9330d4e0fca339c67312791d0e3a1893083af20a40eb47f190521fc20b3c48902cd0e8e1d1893694732c7c49942e585ca24b250ecb23126d225e44b893a942f0bac57047658eca24da4f3c93f0d8e279c34748cb919624fa0c6c5f50319270e4e1892c910f0bdc44349f5963224ca460c7851181220e4418cc493df2b8c565408981120e2a4ecca1d127d152607880f7127e23bc2a449bf899e24f24d9c0170026073a4d6c01d0032073a4d4c03f0f69058e13d86ad044501fe497816300fe0a1a4cfc2a707760e424cbc04101b125c62ee88db011626aa156c4db05590ece1dd8391015e0eca4b0c4b709620192491c4b314f91dde3bb8922805b0cac01683208f7b1ef449747fd9276209c46d87fc9227209c50e439b873624fa3fcc9130ff12566219832880e701cc49f4957836600ac4d44329926e0ca44b2832a914f2c7449f46c585520df417c857685770a8415d45cd894607a42dcc08b07120e3404a80b700ad061e0c38932892717342dc88a6885f34e46b2842e874328fc234806509250e7e1cf83a1044905560aa86c492a3204c496494f84ee09ec48c892c928b08cc0dc816092570aa41fe4883998e0f44441454795622b044968547114a2d745af8649038e0ae22e0c5c11205172e49685210afe172a493c65711b61b1a48bc04106192446152838891f70bd449b44af827628b206ec04f095d020615489c080d30fec04088fb01ba0e34034895091f70fec040838891f30a8c15e48f5854a167a479c46b061d0d962518365071117fe0d881b3009e17fa169c2a9071d00ae0d9802b05a5238604488df877e0e32451c8a3127d235e0f586570b4d2336432894f050d231634280428c47188c36946539266195c4e28652914723cc4f58946910b1ea449f46c9927e23c43644875881200ec52d48358b8a236c372431d926e106c18e48238112083a1adc35b054a0e3a406c5dd09461b1a402c8a3127505b60b685f91265124649b870f09211fe65a48931125e2cd43518ab68fe31b544d947e7904e24ea3e8c65d19390636331818c8f8724cc32b87a4862b0a9c18a43538cae23321a5c0450965034e15482a50aee034c49d424f846608d4127834b06a60a2a3d8c93508d6004c00a89ac86730ce451f477d95f20a2a3b9c5c512c11b3624c828909b61b323a6ca230db6168439e44df819a137a3a1c1b9028206ca39ec13b0b8a063a37cc169107e24c234dc8db0f161a6a36fc5a108c11aa649988370a590db64988169090a0db233dc9330cae1acc4ce826d130d19ce23f89208c9f175c453455984ce15c402b81390ab11916387892a8c83021c202811901ad18c632785b4871727641c5462385da24c45a58b53168518865c68213174e23120e3c641038e24c2128c26d03d60944343461380ba14a418e4589925e24d401f81df1089141e53582ed16a62b145c785070b120bc22fdc43b087221922f9ca97125d178e49e84cf162e24ea2e4cd3b0a6318c429845ab899e177a2aec1410466089c11281eb0fbd152e1b8895f0f5d13ce4298d2889bf24bc0de803915b910de49e847f086e19fa0abc93b01f621e44a281570e39096e29b825a88572e643a143f58df224ba1f9c57b0f9d0f3e6248b06843324bc27985e90432291c3104219925e17a4279821887930d0c24941d78de21fe20e7cb5d16be075c49786a31262073c5a743c3927e197c3e8439b8cbe1b021c0c93f11de29321b6c1bd009e06c218fc36514750c26478855d0ce50bc653582ed16a62b142118547159e2e1429b85450c8904c66258a6b05da2d4c56284230a8e2b3c550834f18a604c2159c0c501861a22037c2f500dd0abe4108b1e83df24fc46c81ee855b13b43fa422d90720e8c59442058c6a0a220f7c7a90d1d041e24c8a3c81a7227c49a40b592761b7c541406f80de24b2056c7a900e713b4347406f840a1cd449d84cf127e236405680b5090a0ffc11682ad0c1e1dfc06484bb0d1e07ac331866501a60afc162895900e601bc1a381ef127e1dfc2c1893b113e1f9c08385510be20e020f7c2af129a15c451c85590502132422c83f5094d034e267893f040a1cd449d88d9055a1dfc34786650cc607ac0648583015a0ffc11688d7083602d4242831f055e2534159857103de132426583ed08b2025c53e830b09ae2c8402083311072034c13d813512b2000441084ed0a4a05e43eb8824856702d4242832f06110ab6267893b015a081439a83ff045a235c658856b083624fc46c8d651a3202d424282f119b224ec05684cf040a1cd41ff822d09a62f042a28ab114d60bb416d800b17321d2c1b88475127e23646b286711a3202d424283730ef61e1c3c289af0b56132426584591962208456080c51a52350c58f856b170a2e445d28bb9158e104415686e1113e2d4426f836d150623844aa82b3057e0b1457a863504d225642e38c6116462a84039875b0ae2250c1158c6d04f6320c48c875d0c262a6c59a8b2f15ed0db620d83730ef629f42a28b99156229ac17682db0f0e) (ReplayFast.packedGroup 6 0x192e32587728e130d6449143a388360e8a157c41b055d151e21185468e0f12cc52a8a5a8ddb197c36346a78bba022c1c440e581ca24b2329c297029e10cc59c461d827627544f586f689f721e42e884fa8a3b12ec25a86c680cf05040dc80668827104c53e4261926e24b407e851d01d21c020fbc6ed03ee098416f41b7809e06f40db443d887a24fa2e4c9350b6211ac3d889810515043e08787028b1f209c437456f8242035a2aec14510310a7e151829e89af0a242a8871a858324dc2198489169a0b020fdc32f03f5130649f86630701125636d89c70ded0f86383892c871708cc260407d80fa064a1bfc41b15550abe49b82e112b107e625d849483e7255c11541d589660e2a0e1ca0f1261046e08d808701ad06b60e282f0831f027c0c4c92d0d5e160c45a4131926a11ac17189ce822b021c46f40e9829e144c08a828c808f1e4c3ca89331042194a01bc2a912761fac413871c804729ac4c4401f855e24ca006c93b126a07940f3847b001a0a1c152801f001a0794222893503ce0a1c1fc81eb104e07a40e9802318962f042a289330b0615345cc818916960dac49a81e903ce07940068287054a07545c28b91174a2ee4563892907f211140f581d3133e06bc1df81cf07820ef41dc818f193a209c1c08cb10d2234a42b5852f00161d2c20087cf04f6000423d8d650f2a1f343ed87d510421a1c558808b080e08fc5358b351a321774254880d03f22a84629861d18de27ec3a98cbd0a321dbc66883790f0600dc4738d1912661a742b586a70d6a2f0449a84310b7a214442f885b0dca033444c8ac109ae291c28181310ed2299c2c78708806f136c01b8931126a010443a8179152a050402e8937035a132c0e180e8806f0fc42b740238f6e2444045401f925e268a006c1891262079c0f289330b0624d4006801f06e61dfc3ca8793006e2084128808b1199007e0c48931104e24d40f281e703d207ac00f88ff0f65007e49a89330d1e23641fc8359133e177424f83c30d8212ec498817b08f6160c0f980470046007c14582690ade157404f8359126a0fe4498817b0b06017402380550046007c2c989c3051609ec14c814100e2132426581c50366121c22b830f06161d941bf8a31141907ce49a89310f6500de0bd892f08d600dc3ec81f3096609a6497846b0372062a0fecd2d0f3617220fdc2a7062107e63118269159e07f45cc41f383f21ef40fa81f3071507e60fc81fb071507fe5a5836b0c462e4c1268213171e07f62a6898883ab07ac49981d30c7a0dcc0ff81fd071210220e9c77f1185063e0fc81fb12cd06261f0893303d614b42f48935125e11ac2c186b304da12f452884db0bf207940f3847b03d2063c01b8807031207ec49d88c3093d063e0f481e503ce0fb426584c9126a24cc0f5852d0bd224bc23585830d6609b425e8a5109b617e423d8287031e230c49d418f926a0a94167839109660a941c8892f0272063c0ea81d30209201e4978935006e212433b86fa8f3f10944078a768f1b24b440982e48eef26a449746e9925a160c407814e893b127415484068c7b24fc41386e888db2014236422581da154451e41239262146c31e845c814f048c05389c91385019e49881b312ca06d202cc05900ce08923b9c6490f3e073a3aac2c307760eba396c92f02d22c2238dc78d0fe117361ae868e83df24fc3c281ee8b83227c24e448388f2120c4a444978bb60d221a5c34b07190d962ee84970d8d0cde04f8567044d0b06160828a82131e2c403871b06ca04243f041dd935a0d320c0c5c10519042608488271275042649e84d3066e22cc4988365030224d438d8109127a0bac07780ed0816201c0788933125a148c54a80410b9a077407780ed0e36042449980f1152a148c1f88365100e01042e6840b0a2a00a439641dd81160fc428a80d90e5a09b4028804d129e0774186472d8f1623bc49d8109127a102c07884cf01161b0446583ed14662cc40f5894f107212ca19bc3370a4624b219bc365030224d438d8109127a0bac20586f5100e23bc3c58179066e010449d846308ce133c04588cb09960fc41f680d91466098c0824109927a04242698932821324ec49e84cf11de183c08445cd92660b9224fc35911c1088e4bf8222866f24d4389875502f20cdc48b449d8ee624ea21ec8ef13b2274c36043658b0e24cc269893c86a7250418fc52f199906060c0893309a624f20c0c93b03021c6c2c387770f16249441388ef06a6022c49e810908160a3c133831f03d6083409d843d011603c407680ef06ca22f415485770e5a2aca21ec9d914860fc4022431f899e1b020c0c92f0c6a24b2084c78b0b0e2494205871b0dea201c477828f01e203b441b8821021224c4497893d02d2218c1f8818112761cd41a9808b0ada099c01c831f0e6a0d4c13381eb14861af424e85cc863f1edc360831f087a127c04a8068830319fc49d882706a615b41338181041a07ac26786c0841b022c106897509461af2521c2670bba25c422285b8947b17c440f4a15812e2b9a30dc92f1042186a4d0c4b90ca912fe4988529116612fa129c26d04a61a2227fc8af09fd19164078644931f133c49f481794a2136a27fc81709fd246e498847f123523ee26d893e914b24fc4aa8a14863b23ec18e47f994d61fe21efc8a507be24ba424c92f006e261a3a6c10101fe))) (q (q (ReplayFast.packedGroup 6 0x24b2012c37903f90086012802101160fec598410f926e1bc4087422984f61aac11449a79312229a4bfc907039d20fe629883e905324ec414871c8c67315431944ef91e213ba433c9330cae219a18fc97f063d07ee0fd89348fb3028c4f446ef8c5a2ab448384d482fb1b54377416d82de05f4497816d12611796497816908d61f622c5cd35112234da295c58b0a5624d43388936812302442f289a694bb2c44524875c94b3186446f8b3694ab1a8c529caf31559208e11a882293032d244c04a518c962ab2526caef124e292622a8c68948718b44ad432392621abc2f48322936f0dc4143456d87f615b24c8c8271275186630c8ac5136e26442114a3d96962bca4dfc827137e24fa1dac931090a106c16283b5035b06b44984a1d8ca2151452f4a1589d22762507cac51216274a21ec4e90879282620d8017057e1c220d6c3bf077606b23f2c41b05c22a923f0c8030fca1f8212ccaad121618b20b2c16504b10e8e49b82e10745263e0de81b906fd1b763e7892e8aaf1b7414644f5926217dc2ab4343904e263c49e433986720d0c2b84339867213d24fdc7b50425276e49985f713a1275e2118aac93ab2e841ed49d385a22b144db899115e5271e59a8af2930327245a989b711be2cdc5794943925e2cd43518b0c8d871e245578b370d461b0c59a48bd884e22f2494c62b0f6a1d2410989d48ca7194c49b4173939205ca493cc8513f5244e6428a528ebb32143ae48e39906294a3a9c9430ea5226e4a18c6e90bf24a43a9483f925231ba1b5c36b172120061b58b9280170dac00542db85b62e423dac2db172518ae16d800a87bf0f7c315462d87be18b23c4c3df171d1866535861885db29ac17642d185a2186224bc5e9092d1b46368828888db11b449d40a7814a029a0abc0ff02ad16864008a2284c303ec130441f9442168212dc41f04b5149e07b85268d4b1a9449946d389a624ca364c913127d1a9e42f893e8cf7133c49e4661924e24fa311c8d90d4d17064c089348abb238c44d42258b8224ea0f7c0f503dd03be077822483a7074c49f41078cc2041a29fc53f1259146e52e893e892720c424942d783ca1572129c0c504a5093628d83e0840f008c49f84cf127907fe38a87890fe1008e16b8bc1040e008c4968ac105a207fc062824d166a2472126cb4b06d62b04168824d0c46275a2a3c8270d910b5e269893c83ff2d2c1b58623138e2f040ff89d485430d8c141424d94d6151a011cb4b06d60b744e38bc105ae2b1c011824c840f276c49982070bd228e44964207840e29ac3694207927a2cdc48482db13b62f044e382d7158e274c1268a09156224cc06286ab125e099c235803f0cae20fc33d89bd0f6a2a3c1038b3707fe219456083df115a0a842f18966941324bc48e49db89a624f245ec7491179275e12689c713ab2b1c16b48bd917a0b5a4e9cb930425273e5cc85450e95272616882ec849b2e4c5c7824c8f672e642a287b2938f002c5c98748928f13a44a349c386d62e140058b910e9126d6413851c9353133c49e499580ca1bea12fc26d04be27d229bc9310bea14da352c5f50b1914de49884bf8d5e12fa215c53708550f3e1e789348b5b2b642d68ad68cd7175c218427d8d4a09f2215c66b085501a603483fb0089263604589aa9313133c49e497f8f42275a24bc8b30d56125a16ac93111660b52257c4af125d25f642c892e8aab24dc27285550e0525ee42886e492d3133c0ba496584f609dc3e7495986b2267a086c92d144204324abc2a90dc2101a322c5830c8903f620d877481f303f407c86ab0bb60d22451c92f054e11ac55c48978a8a256a18fcc9d0f420c7a3fec937126a191c62f8c49125231b4641875d1962314c6348ac31535170e49d88db104e1ff414689db0b851cde49685210d5e0f82087c10f0e251b0e0e0893086ab2c0c1aa8ac28c7708d41df8a1483af1c3c3c981d6850b2b0c50484550e6d0a0e204891084ff24fc3c888a284fb0a14141827f04fa18ec52386c28e1723dc53146dd8dba1c2c1e04801927616f44e086d5051106d649d88d9112d06ce49881b5160206ca237c2670b4d032649f80c913da11ba30dc08b0b49143649d85bf100103b649780f101da227c286861a84af031412b839292971cd438e492598c224dc3a9875b150224a20fec9e103f9248e115857106770cec19c431b926e106c18d491789a224ca47fc935007e11ac1ff82eb0cb10c8649984ed0d510bce49b82c505e60c8246fc93116921a8c44548bd8c422b1a116c937083608b2044c4b301120a2a3fcc7f90c59019e03389308eb30b8c50e47538ea61d6422a8c6c916b25f44964899926e14a445985f5106e24dc40786f115121c4a211ca6b0845223e49e846b08c11afe35f8aa0815f02bc05b83b4879b0f3449b488b96a62b122b0c92d144215841444495892a24ea43ac10512d1124e07780f301ee198c249486f931a24ca431c08b04222bac52c485f904e0e02177c93505de265242dc8db104e1472157c93700360074157414d90ae0532424c94910f6131a40cc4090ec9201e26983928e431c3c2a146e7818a099c4da82528a7b24cc357853c8da31b9c36887208f672e945dc47739116223c4a5406b926e317c3238ad480b7016c03583b0869317a41a4461d8c3a24ea3b2c8d912f51c6e20b83b914f9199e1b9835d0ccd) (ReplayFast.packedGroup 6 0x94528893b0cae236c49e892f03fa11ac4da803f127a24bc0b4898f0315009649b8c5f1182191c3ad85ff1aca20a42aa8d4316962bcc4ea8afb004a315455882d883fb07f452884e1127615ac496893509ee24dc31a864718be14bc64e8d43189234a432b8bc1127a32c42678af91472359431e85ef0bd2136c5a58cd90c4a10043ad8ac10a320b443b08a0f1002084c5638af1197a3344508842d0f0614c469d8d2d1a32278216fc6eb0eae0b7a27bc4e1125a29440fe8697126a195c49e86290a7a24ec169ca51104e236c49e84850cae259427b85cd099613240d682d28c53160c38744e183fa24d44968a51127a01bc27046258016273a270c9371182007c267882885030b3438441fd8502336459b89090c56312449a892d1a52294432b8bc1196217443da8749080224ec2b581fd193a14bc68c84e1126e317c323875b0a321d84207878313121c3456e89fb158e2bc465e8cd1142227846968d3b1a8614c207dc82715e6100c5a58ad915ae1d342c688b30c4a03ea270cd19050224f40fe8ac10a5e327449d856b14a2209c5e08c49166e24243158657125a17443da87490802336449781c1126a34a465884cf08360bd457c8d65152e13844fd88e711d61f04563885f0a321d8420787830d522d2c2c68a611562350c31286290d3214c43718d3b1a5a27845088cd1197a293457789d514ca100c6308ad915ae1d3407d46a99a5224ec2b58d19050233640fe852f196232745e08c49166e24243158a510cae24b42e887b50e92100449e8af913f62b1c42f85190ec2103c3c184cf1aca2b0449781c115e627545268cbd19a228444f08d2d1a76350c29840fb90d603ec51841fd927615ac5e08c49166e24243158a510cae24b42e887b50e9210041408cd9125e070449a8d29135227ec563885f1a3207f449b88c10fda1c3451084731a862d2c35447ed94a224d40fe8937118224ec68c8bc118922cdc484862b0cae24b42e887b50e9210044d489fb158e217c140856b19b224bc0e08d291a8617fc6b288290ffa15544ea8b4b084517fe267893c83fb24b449e841b05ea138452886571276236c4138a73125a24d437081b511d6239c3e086090aba140c49e828112d21e1426788290aaa2d2c6b284851a322f046248b37121218ac2e887b50e9210044d489fb158e217c5cc89b50ad633644978169038234a4658898f00ce2b040d8827b15e601741378ab113aa17fc16c8d4318a62bdc44d81fc8e1f031407e46a988462ada2aac8370b190a0649a892d14a2195c2c187c112761aa42aa893b126a0a0449745558e7a12b6387880f09fe1fb441388db0cae18f454b84ad09ca12ac29184db0b7e288c439884b109e155239ec4cf12791aa649a892f127624dc140c93d090a294446d8657104e24b42c180c90b9a26d43f68169022a223431e8a970f2a1e4c3ea88eb0d52019c0d8827b04e60a0402e826f104a039427e8a2307720ef4234873c911b133c49e40c98cae133c064426984d202222c5c88d0b160c644484af1989224d449b8c5f0c8e2bc257cc4cf15b9294649e84cf127d23f662588d091c7121417181ad08c20e3c154846c8f4f29444ad47a598a601aa2e8c7a505b9009649b864700d632c458888e30f4e32f45088767004916a649d889f0bde17c447e431d897224dc18e82cb0836015432a406786b2106c1b680670ee10d262e88348894b2b6456b874d0b52048425247a799621e9a524c41b110e195202dc09700b6215a3d3c7a7197a238c524891293d31d4c1e2851913d12bde51780e4955f1c9c25547298e5212aa1e2cc5f126e2bec57042bf812e0efc27e42af857e0aba08ac3fb06b2263c0de81b903f204541e244e18b060314270436f86de0dcc0ba45618d5a1582422c41b09c117361b485cc8e732e843c48acf155d17ce062826e86ab315463483548b132c3c39c43c594120a2a1d8c92f0df606fc2f988450b12025c1e283e507612bb65728ae7157d2bae5d7823917592b9e00e801b01212b9608081030a552b8e009801501210b4e1fd808b05a60892570caef161e29322a3c547127d2b7649f88f1152d2b6e44b83ce8fdb1fb42ae4ad592b62afc31648919a6a34dc446889311220cf2567c9ad0571225e2118aad112d2b2e4328078957725944974ab99582274a529c92f166a19245294ab793aa1ff211dc23b05212ace3288a1c8b870a1465240fb81f6170a555cb53141d298e32b893e93ab2e644ea449d95e6127459b460189a61a2a24ecaf3166a180424e469b8cae1a6a3e3cac312250b9e17387c694bb2bec5334a4d98a629324eacaaf14c52056557865087b30f640e7476f971a27520fecc6118aa205452e8c69122632f43b787a703f9293644d8a4c954324fc4aa8174953b24f450c867290531e1c0ba41a7834e20a254dc67115e12a5e49f88270cc11ffe41587fe894307a425045c38206170a386c9891ac915ce25d85330ae505f6386817c952311ac1fc89e491e723cc49a41dd8c5a256c62589350e7607741ba48b58d5e22d24d4c9a9162d1e9635787a5166e1862168c9c905a22d4c59b8b4b0d5e1e92539c9a90bbd01f609c807c94d72e642a28ada94cf2bbc48a892693f315144fc4a63974228762a28a5e93d332f43b18cd103fb103c50881fc863f2e1450e417f863e2502010c17f02da00840bd893108b6)) (q (ReplayFast.packedGroup 6 0x179414541d586b207522e2c931169617122e8c2c9149d0eae658852f00f50c7e18f81c10a19088625c8221075517160e089d68b3f24fc2cf86c08b8314bc57e43c3878624fa2dfc4b908fa0b2c01687708abf05042af45a9927e23bc41388d90ef6232a2cfc9eb0d6d16261b1859e848f2b9c1234587936626b43844581825e126a1a9ca030fa20d4a2bdccb10a5e23721a9c7a106a515862978a848abf04e44a2455d841e0e3459e83888aab1584496454f80ba0f8229ec879127114c6009801b1022260c534427784ee078c41c424795c6091c50345278cca1e44360443d970a2e642a2843d12b5122648381fc879312e440841cd839a0f2217bc9370912015417b831a8a1b2e1459a81fd0a8a297a285c1cf14d5141e12181048a03157c280450395de299c5738ae30492297a277cb4909de24c227bcc5f126e2b1c5328ae115d6297a277c92f166a1a8c4eb41b7836e32921e1c827078513ae50e8ab3112a07f2273cc5f126e16241ba44e18ad60ed224cc6f1093222cc27744ad9262176c45985290d72139a252c2ed14b1117e49f879308bd084e4008212885f34ec68e8d2b076a10ba1c7c087077e0e3a1aac3350e0906de1aa81b687af2d745af81d1039e072c1eb44a1872e0e32245c0050915127654383de81bb071406e84b2881b0414206838e86330c6414643b18762186221ecaad12fe096214ecae9053a29ba21bc58112dd0f5e1e983d71291109e39f83de8763242c445417393a6242c0b9401f803e24ea0bbcd1d076105be0bb816f13e9108662f89370eb62c3c42f406b926a312403543df999a10821dac9e10f350ec64f08d2e875f32f43b3436f884e1d2a1abc62b0e91002e00587488677359439943399aca142a197caf712590c762aa893285d30ba45484315928e24fa188ca15127d0b9e21e893e85a722d449642d186760ce2157c01d141103ce079852685270abc49b426986c60b9a11dc4a1127d05960b2893283fb07f41ef41ef81e207ba077c58701dd041e0798106844b29741e241fd8c321e220ddc3570c09045e0dd826504e6045c11d401f803e24f20b9c173158906fe28c8762836f24d462487a4803f007c267893f0cae236c4df89e6836b0cbc18a406b98a601ac65241a78b061ab43e74115900a118207dc64903b903261548769062102f62678a9680cf102452d401f803e134c49e402595ea18b200fc06714a224b405e89351276171441388db127a009423f8a3902de133c31e8a9710a6069c38e886d003e0aa433f829305de286205ec93b00ce227c52880250cf6209c54b88531069019e1fd8359127a24bc0b48a511276236c012847f099e269454b885301922f045288657125a174459b89090f6a24f449d8af904262b1c01284cf152e217443088531aca26946a180670a5e327449781690382209c46d847f1962288c09d80fb134a13242658359125e05a40a584b908fe0b2c20d81150c52287c486871b07ea0ef404f845908ca11a452287790f9609943578613036e167405e8b2c81f724dc07d876b0cf21c7c391849481f731245788cbd19a203ec2c187c1095903ee2978c9d178224244948c5f126e191c3ad85190ec20fec1ac8d1919b2103c5608a1113c2153c4a088e900d6314c4ea8af3169614a455884e308061e7c25285fb0dbd032649a840708d600fc44782a90892252c27581b90f7e295c33b4067925e24f449d895702d2294441388db004a12e423f865714e60dbc429886110ba1c7424a813b0b7e03341fa81bd037206fc0dd892d0cfe10dc21d84390892229418e8a49051e148c50c89a10136109420e83af09c6101c2648952808f12a42538948804b294449d88270cae019c46d856b004a17140238c5f03fa14bc64e892d147217c42f78d43040e34a45e0893d1962133c57c8d650c7a2a5c26d8cd9158227241688a0f0f6a084c5638d1913d203ec2d48a3b019103ee68c89c90f6a084c56385e91696312c532885f0a321d8420787830a6234ec69689e11422334465e8aef15ca2b9c325849d13a9032641385c511b624dc112872b14461c9438f855d145e213c4258702808f294449d88db0cae26d403388270b9a0afc012808b0b8a24b449e86290a9a1a5c3ef81fd05c612142048a390bd205bc26782d30c7a011c07e84cb08ea132405f88e3076a0a1c22c814500ea17040f94067804a29444968a390be217bc49e84cf154100960338a510cae24ec46d8827004a17340fe892f127a23fc497803f02d22a3c2f2826880cf07f4497803f00ce03142b6406783fa009449e8a511276195c0648ac119b2019c49b8b37121224b42e887b50a5e32742b5892f0382081c6948bc11962133c57c8d65042634645638d4313d2275455880fa8193019c4968a510cae160c3e08937125a24ec528873d0959019e49d8a5111b6195c4da8025104e07f4497803f127a11ac0b4892d0c5204540f687df14c2019a012c02514a224ec46d81fd125e00fc49e846b02d2195c4da89a706e60ffc17584cb0992099c1d8402594a224ec41388db127a07f4496865701921b8401280c50af615fc4c485ab06de07bc55089fd0a0e1434393872310962c6a012c1fd127a2944496892f019224ec41386e1036a336468c856b166e24240e082071a52195c5e085d10f8226a453987b51732084c47388eb158e1824560855d0a06) (ReplayFast.packedGroup 6 0xa2a047c08f127d171649f89710d91141e2a28b99170a272416d87b30b890ab649f882709b60fec15686bd0db21d92263caef124e1154387439b8c421922047c8f10dd901de047807712d5095649e839b11e2197c12a81390d1628b212ac507126224bc2f486ab0cbe201c12a80c501f9114622884c687370e6c413893a87370e6c267893c873723c430b893a84ab0954413893a86ef09b413385cc84ab23c432f880d0a0e24c404583770736097412a80948737141c498837711e2197c406839b0bd224bc09c8a2c8737197c283893113160ddc04588f1101a1aac34689890736136c2ea813b047d0dde32f88f10ed20ddc28d898b0d8e1e4c3ca84db0cde20dc3184683811e01dc1054507925a197c00f808b0a0e1ab42c1809d11e21a0c345c7e710191a0e11982110416078c09c81a7125d141e49e83fb003e022c356865f11e203f41ac84d3099e031426584c9013a1f3c49785af0272264423286b1101a141c1c6409d84da09743454093812602722f9c9850e4a16722e6ca01125d17164e9876e8a0f141c10545bb88120a9c4cf87650b9916b61fd89668afb0a242be8a92813b0274105458589ee14fa0bdcab1069d00c617f817b006115be386873c88bf143432e89ad1159077e30c887f153e2e1422f842281b7036c0ef868289ef00e42b744bf8bd212fa279c9330dae247225fc5f91611086e10d85ad14de1dcc4448af4891324bc1338935007e11ac3bb89870d7e062a22fc01f169107f659b81fd125d0be6511808b05f1110e028879a87a3022c13584a90421007e3b4801f12650dde267893c86a72aa412f42e7844a1154577425f8f8e2a04142423b8d6e245435441759692122449840ad86b202b2093c3530e7902b649e8935015a049c3b48933003e24c4267893f0cae24b44ed86a51541049e1ff87691266007c49880c5099e24fc0ba87870f0a1dec4968a21106e12fc49b40b38ed224cc00f8b49166e2b04579898112622f0405940e1926217dc09340ad815a24f2059cb990b8902b611d87691266007c49880ad016624b4357893505c6102432b8207125e00fc3d889a3127623cc1528473104e133c05e84bd01c20b9c25d85f9057e1f942f987708477133c49f42078ed224cc00f87c3126102ce11d8769126602b449d82070cae216c15f80b31259081e3b4893304761a6c49d40b38ed224cc2c1801f12621abc49a82e30812195c1bb85bb14c224bc2fc826d007e1ec445189a2815b24f411d80ad099e24d41758cd90ed224cc32b8c9d040e312c00f8b4912622f0449d8d190ad6209c46d8a9715ba279c5cc8cb1125a2b04357898115621f0c109892f166e2b1c01f840708d623cc21180b310be0aa415280e107a213dc2fc840f075628441da833b05560ce43618a8b09e60ad438e40ad9276262405640e1925e00fc3b48933003e24c4357840913ea2b4412f844303be038441688a2815b1da4499801f12620fc4056892f123a24d2056c9330cae117c46d899d138a16143ee80ac8f3700a419647899552170c5408aa68ef70dcc3bf89ae8ee324d4203803f11451da6269893c891b123449a476790a61b6a3b1c2a9008513ae64e8aa709d51d860ef86768ebb06dc39e4319867a0c62280c92d0b161404449474b819a0c2a26ac56309ad12264978b3514a907f652f848914be197426a81fc8e6715ac36146bf88f619da321caf30cb9171605986be89ab1d3426a43d596922bcc3fc874d0b8902ce3998643153d021e04383d501651d26496880f15fd02ce08c80b28e7b32c42978aa284b310a412c440d811621d4253840c8e732b0459a8af314a60962121c243048d1cce56089d30e7224b212ccac1125a2ab456782588e170f0438545178a5e32c43e383ab142210b455385168e2f317c57d87168e472a9c377cae715ca09243d345179972280c28b879d06761bbc155442f9a5210ba004c8eb00111bbe19c86c30dde1c8c463442f8a2e24ec68c856b085d1cae508872795161b0a392c42513751c8e2b58d1a80170dac005471f9002002a38dc7031001197640a8a1c84932b9c57182488b8332c429787170ce21ada275c7a10ac217021c5c07b0ac21974275422382820e2c11181eb13691c5e62f89370d521adc387cb0f11a11a5e62f893715521c3a1ecc385193908f635486b711a20d041a2823d14bd0f4628c8327149a331466383d107b227522e1c6330b850ebe34b8a4b075d06de62f81b68e1f1f1c58782848e1b19e4587867a8e0b2a9c58785c289d7327455344998a5e1a5a01ec571049e00f212dcb8509d5023612d842b18aa023207ac0f101ea12621d8c2ed07621292381c98113922aaa377cd3d16811b0e69d8b408d73315444d433b9a860cea1d7c75d075d146628c83ae8d6f2c443b046a98eba1d8234bc75d0ec50a1614289128cf70a1465346799586329a328c26d04ba1a1a06ec0dd126113ae32884ea8b8b1bbc2e2431f8ca20c7a293c527127d10de38b8436834f069c499425984b21fe2328c1730d8518ae0b98b4b08521b0c3158930884310442104649958e22f4210462b8ca2242c0fe45ed905a223a114cb5d16be076c2f6414d8452053207dcc5f01f624da102c17d0409079e20d85408113256404440838106079c2ae4629927e1e3c41788ca81f703ec2734609854a1622302c04f148105ce0b984a48bff))))) (q (q (q (ReplayFast.packedGroup 6 0x130426b85510a1e2402028c935080e23fc235803f054a0c3c2e3828700a204dc53a4063807a24c44968063015e134c26f40af899e24fa031c03d1262001c095809f00c6133c49f4063925a1abc3ed87dd0faa0dcc3bf87930f16198c276841f07f6022c290804104ce235c289856d023613dc1f483b30515001e01e8931099e24fc003866300c61f542e584da80c7133c49f80070cae099c332866303d600f44988189126e24b42d880af01aa28a420388ff0262018a06ac4cf127e001c49d80af11b2346432b84c90cbe07ac13385b10c360fec56089c9007a26044fd8b490e3e15145cc8b8510fe0f6c208893103122494332866318c224dc49683ef19620abc06a841b06b214bc26988ad0b7e2f046948a5f104e15ac2ba8a1b15f608ec0b8837f0b9202440ed8a6b15520d4c1d583790f060cec15583390d862a2c2bd86790e7631242358355070a0be44278851109613d43fd4063870a018a0edcab1085102be00384cf127e346449d86570cbe07ac13385b11582272401e898113f62d2438f854517322e1443f83db082224c40c4892518c224dc1f78c9d03b6001c267893f1276195c0f5826707f6199401e8931031224dc49683ef1016172c27687a913b207fc2ee80ae83b732c4157841b06b214bc26988ad0b7e0c9c5e08d2914be15ac11283ab06f21e0c19d82ab06721b0c545857b0f12256c55887f882e30afc11a84bb10c503561578b5d16be26cc0ed81cf03c20dfc2b88097010e12dc4a440af90461722003c03d126224b4267893f000e134c26f400789a600f4267893f126224b40c4893701aa12ec2c186af04de1acc0b8868f11de0914267893f007a24c40c4892d0b061abc37c893701aa12ec35981710d1e23bc475827904e217743e78803015e11dc240821506e224ec04588d9047e16b409d82a907f60d6415f84c91466122408280070d8902be267893f007a24c44968189126e03541f781710d1e23bc25d841b015e00b4162893b07f61774357858304de236c0458a2d026e082a057c03d1262062449b8359057e0fec267893f125a160c359893b11b602ba122c599042a1774045823f02720fec27b837e842b24c42c1868f0cda1aca105c865008905c64f6893e81ab167c49d40af8bba022c35f8245047d029e0b880c10d9500f601e84cf127d00c6060803080d307ac0f488a6807b00f4133808b07f60fc4022403d865600f403483ed003e20744968267011613241fd80a70b4e03542598391055202bc33186650d9a082c1fd801f0116099c2ae837104060f9c107420b94ea082c51384128417132c00f826702d208543b882310c6a18c2057c03d07da0fec00f80690116099c05385a709660e442ae893b104e1a2c0fc864105160f9c0574109877a0e32075c1bd04ce119423487cb147e0f1a054c017002a047a053c06907da042440e892d0656203c01e893b104e13241fd84cb09a6171c054801f132607ac2c18267011624ec0b487bf077a0ee425981390282082c2ee87b709be03ac23c84830f960a44111809f014d03ae0a0813907720ef40b487790e8603ac4b2863081530e4405483e714f90cae01e806907da007c40e8371125a099c045893b104e13241fd84cb07de134c0b48937090a106c1578511009e15c410781eb0b8e0b143848a7d065604e40a0855f04161edc26f80d10ef1144649b8485003e144417982d10b8e241226fc6af0f46205a107c2150b4e04dc2598709050e02a41c8403d80d2007c49682671276209c26583ef09a605a44ab88d90d9e17fc00981bd007a191449b806f09bd00f626483fb011624d4203800d08d600f41c2820e8bff007c03485ff04ce022c49d813911ae2b7c0e945ff925a1b3c3bf893b14361ddc1bf85fe8eef007c2698267080e1dc400683850272015a26fc4df0ee51b3e47f82af0bff191449b4109899e24b432f88f11276167c3ed87cd0bfe04241fd808b07da1b3c32f88f10d151b3e47085ad071a0aa405b87bf0ee6033436783f10ad91dce13381690b5e1df22ffc65f0ed2069a084c65f11e21dfc267859f127501a649d806903d207ac353406980d2133c49d86f5127e1a9c3c581090cc6199427687fb0db2101a27cc26702d224d427c8139137913e649a88ff0bfd01a60348773127501a649d801f04ce022c2d384f9099e02fc2d4836700d113e600f8937110e022c4d5826705ea0a1c26785a907f611142dc8389009e012c05484f88ee71774267869b8d3624fa00dc0130032006c02b4771926a00fc47f80ad04ce11ac269816903261cbc48f81e90edf003449f46318c6224ba3acc5bd008518c603286308e4b24dc24287588e1f24d4171894c8ddb24d449b864718be31246588a650d6e14ba374cb510c6a255236bc4d312791afe51980b70c450026458800881ab129c10880d507191ac6467893e8ccf1e2c49f435d86ba24fc345866707191aa649f865f011e199c519469b8f161b221aec4a306ba0e32337c93b104e2a0a044c3f9135a26cc1ac80888c9324fc35e868f03d6190625d88f10a6117563518930880b2e142ea411f880a190408f80d68c6311a41fa461795d6297a117c22f13810c8e49888b3125a14a435786e90645096656082588c0b21f420f45d5954e1bbc3c441fd96922cdc579898112622e142a281fc892f1c0c0b98b4b0e9a14a424b45cd8c0a) (q (ReplayFast.packedGroup 6 0x25ea0ddc6030c6d062613d86af14d224c2081c4d3127903fe07f8103069105e61dc83bd01d61dca0acc4cf127902ee56582868163173c1fd8387017602c419641578fb2113203ec07d000e1b720a9c92d09fe28bc55e40d3852a16f40698864826317a42c6412189f224ba06ec30316922f04211865c819310cc15840a99266197c355839280db23bc45886ba80cf12340a9401d83d607a4353400d925a04c42698933001a198c3328a89003a1dfc49d806709da1ea4378835080cf001c497811b0262134c1f78933099e003433186651512203c00e877f0c8a150c20587e30fd201bc2f8852302f21f24020893b09fe15d4255850511ce03244e5401d86b20fec0ac84d3126604c400686630cca2a240f5811b000e24bc49d801d052e127c1c785310c82177415484b9104e1b3433781570be2142200ec93b06b2007c04583fb101e134c4998131001a198c3328a8903d6132c1b883ef0236001c497801d0312177468c893b0a5e007c1fd8c9d101e056426989330262003433186651512133c0038b3512122e1416d87b306ae2f0456384110a8a2e6408d892f09fe209c2b5869b1962019c25d84b9055a34a42f886350a4605e449a8c4b12b2217c30c81cf064e21fc52f8a4d07560de43c1833b05560ce43618a8b0af6170c5358423169621bc34e86110c2a2af43724067927604c40ac84d31266001c49784a9003a0d6404583fb101e00343318665151207ac265837107de046c033806d02b2134c003892f0262005c00a84a9094e022c1fd880f126600343318665151207ac26583ef02361e4c26d88210c6a148c0bc8935008226c40908857049e0804186811f0b6501b603684a9094e0d6404583fb0cc6199454483ef0462080405484ed03ae1b6449a82cf08c61032036c85701ba00040eb86d9050e24d41c882cf00da0ee423183470f01037627688210a4605e4020812080cf0fec407815909a624cc098800d0cc607ac08d8007125e019c26d86350a4624d44ac857101ba29a2033c131104e177400e83fb101e00340f584cf02b2134c499811b000e24bc46581bb0262056425484a706b2022c1fd800d03d6132c1b883ef0002075c36c8287126a0e44036895900ce0ee40e283470ae204d43c081610b66034418941bb89da18d4291893512b215c406e857283130e341c483bd07760ee415486cd0be218d42918179126a0104488828713720a2c4d885b30af20c3c0dd84aa81530fec08d8007125e17c431a852302f224d40258041061a02a42d9412187f6046c04f859b02420fc428a40dd90ae09ec412401d86b20fec0ac84d3126604c400686630cca07ac267828f00621ea427684db003a177425384a91196075c36c893507220bbc4ac83b908c61f2c2b9401d81161b641c4400d899e00340e9893a801b04c449d8827099e007c0ac84d3070232c42978c9d0262001c497811b12ca2cd44848b8505b61ecc1ab8bc1158e10442a28b9901ba00744d68839060621fc52f8753064e15145e08b85000e2cd4497830310fe297c0f2893b0ad624cc68c8381196214bc1ac808b07f6327408d87cf06e224b4560800d0d5e06243238b4b07822ac444b82df0d722afc173808d07562a9c1bc857b19720ed419d82ab06721b0c54581771a520f7c39f837509ce312447a84c481bb13241f8801f02b2134c4998007125e34642678381196214bc04583fb193a04c408d89650f9e2cd44848b8505b61ecc1ab8bc1158e10442658b99125a2b04357818913a62d2c1df83d710fe2bcc0488a6b143a1ae43a982e70d6e0eac1bc83bb115a0efc04883d7038a12cc1dc83bd169632c4297801f011615145c28b35125e2ac4022808d04da098c553816f090615ec65c80dd123610bc2738426831324ec1ac893307220e341ae8a3305521edc4e087db0f261e54428882108621a1c2be86150c2215da0acc131000e24bc496815909a2245c32f81a682b31b4c098892d127623c408d8007125e197c35681a70b3e027406187db0f261e541fd808b1042265c2ec8a948263133c49f412b8686106208dc92d0b06134c49940e189da24fa03ec07d0b0624b203ec4d31265018e12e8376807b23442024007800e134c4994007807a038449a83ff0f6202b4267893f00c624ec413811b007a038449a83ff0f6202b447f84cf00c624fc49d83c30ae2209c133803f08d6001c04f81eb0ab2177434d86bd09760dc44728227105a01f41bf411b914e230c2ee808b0252075201ec3f1007902be2ee8623015620ea01ec93b099e24fc413808b125a001c01e893107f6046c26084d50bee02ba08dc063099e24fc04588270c7a04a41fd826701c20abc095811b0ae200e406c412b81c20fec133804506fd04a6133813911ae1edc516411b89761fd40f5886281c324b401e8931126e14a440786af0b06193403180070236099c070812902620a640ac818909c61c84166840b011613dc1f3812a831300f449885e9125a1abc2c186f904ce0fbc49a846b07fe00fc0c583f10ec104c6496803d12621abc2c1811b126e1d242488935007e0fc42b640e1807a24c449686af0b0624dc3a4880f02360384267893f0262046c496803d126224dc29486af11320562098c0e90e32134c19040e9925a24dc294880f0dfe1c4c0f880e88257158c384411b926e00f4459893081ab198c35240af8ac6) (ReplayFast.packedGroup 6 0x279a326c345119519161a289d8831b0d140c64107868a041a184c345061224fa27cc34509f1190e1a288a68c830d1458b43df868a0f7a1ebc34507ad13a61a284e8878f0d141e341f9868a07e21e1c345078501c61a2807087830d141e043b3868a0eca1c7c345071d0e1e1a2838687030d141c04377868a0dda1bac34506e90d461a2835086930d141a44347868a0d1a1a1c345068518fe1a288c28c630d14442460f868a183a2efc3450bbd0cb61a2832c8c5f0d1447d432b868a0caa190c345064103861a280e086270d14189430f868a0c3a181c34506050be61a282f885df0d14177462b868a199a16fc34505bd0b3e1a282ce855b0d141564271868a09c2137c34504dd093e1a2824e848b0d1412244d9868a136211fc345047d188e1a28a0a84770d1411d461d868a1ac210ac3450429082e1a2820a84030d141004617868a284a0ffc34503fd18561a286c68c230d1436041f1868a07c2305c34514c5180e179824a8be7134c5e041278e76049a28dc4c70a35162e361856113c50ebe1d785728a0324dc63085f2849b24b4280858b049917fe1e7817e824f19ec0934417882e2d1c21a45f3926a312c54d45ed98be24dc49a8c490c8e23441c541578d06055a074c937116624b42c1852901fe03a2288c92f0e5e1442281ca65170a205428183aa849318645c2887f075632c430b88d106a60e2c5738ae504922b522f3c17f09c305dc270873302b1090e1218090850b2e143e386ef050914ce5a58703125e2cdc2f344cf925a28843c641e183c22d221a2c4cf12790d061a0834501221f2c29945e792622d2c0e086428bab2d2c1d845cf8aca0fe212cc25912b5032600a8029019103e645980f8807b2e1432e803c8b9b09b434240dd8baa03722e4c0c5075116fe44389b68b7732c41e5807a8b67284c0ed45b1949a06fa2d6c931003e2e145a5856515821c0a2cdcb370a99166643280d88b1f24dc1e7870d0e79126e62f88d1093624da2becd19142215de1bc85148aeb1a8c5cc8bc103be297a28acd29127634642b585148a3324c429486af08b90fe665883c5075614641fc40bd8ed224cc13780bc80471da45e0840100463122093ccb9024d0e2e3e3838a876b001c66c432f803e24c43b48933076a298c2ba80c50d661a4c34c8937015a24b429486af081624ec0ff89bf065e19a45114575926e007c49888b3127a1da449983b514c602b449685290d5e14dc25e83fb06b21e7c27186f1051204b431e893a876b133c49e433b876a0cea2b9cc9d0a5e06fa2b7cb35084515965cc89f88a9321fc2a44043811608cc04a86850085158e014802701ad154e09c84b3078e24ac1c842a385460e422a6caf314d5152652f86d71781150e259828b078e192213bc277012a1fcc41c40c9926e0b8c0644535925e099c09b89dc89371cec2b7427592761ac4347849b059e09d42d0453191ee15920dec267037a2b2228fc2311569146e37683ab07f3103c1fc45158f0614521fcc78307f11456393815889b724bc1338169007e11ac4ca44c78f8e131c4688c9d00de317a1fcc72b02b1057626d893d0a2a24c44598523051e15fc35785f70816134c317868904da0d6449a82eb07f202b404583710a3624ec10a815d0c161a74301832f0dca1bdc15484128a3724bc01f805101ad1456269893286771b0c0ac4129811604a449f42ab926e0b8c2e641598556056419d420d8a36083449f41898d5a0622289c3e10be5060649d8181127d14463b9892e89df17b449e4207840e24fa1eac3d509dd10f600f843c8a13124c2b944ff81161afc49f412b825624ea06ac93301aa24fa251c4a30d1624fa18fc82b0a69096e18f825a896b12d44da893e89ab078c3b743698ed227ca17fc36909a9029e17f80a687170e2c1d5448d8ed2123227dc2ef0a9113e63b487c3127d13b63b489d089d31da4530893e89cf1da43e0435386a61a5a26fc789036d008e011893e89b7133c49e44d585521e641c840f98a3e03e219ccab10c55096e5a489310852096a155c339055513465a58931003e270a262cb4b1262007c5c2836a8673056419c415382a624fa260c66f127d12de374893e84ab095449f40a9815224fa036c06d127d124e478893e892316ec49f4009801224fa102c205127d03d607a893e82fb05f449f448d90ce24fa244c66b127d11de30e893e88631d9449f442f903224fa213c493127d106627d893e806f00dc49f44138c4624fa206c58f127d0d961b2893e881713fc49f43f192e224fa1f6c94f127d061e0c3893e87d3235c49f418d831a24fa083c107127d0f9e460893e87bf29fc49f43d792ea24fa1b0c361127d0f1e519893e83f307e449f43c38bce24fa038c071127d0f064e5893e876720f449f438f8e8e24fa1c3c99b127d0e06388893e86ef255449f43758a9a24fa1a8c919127d0d26481893e868f18fc49f4343908624fa196c553127d0cae477893e864313a449f431391ce24fa187c78f127d0c0e3c9893e85f320bc49f42ef906624fa16fc787127d0b3e3ca893e855b1e4449f427191da24fa137c8eb127d093e45d893e848b22e449f423f8cca24fa11dc785127d0856413893e8417235449f4201906224fa0ffc8db127d07c6331893e83d30bb44fd87b3094a0b6c0f0c01f1709076e49f86650f0e229a0ebc43f1199075649d87ff0b7a))) (q (q (ReplayFast.packedGroup 6 0x24b424284cb09a6046c49d8215035600640c0819d0ca216344b282f1035a12a404941ab811612cc2a1838d05fe1d64317419d9276007c0f580e1107209dc4b6827b0b9a0f720c0c93d000e24bc02189351276227c0068215126e01bc1ac83fb0116106c53e8391078e0b34154819d076618bc0394111834e014c49e800d126e001c497835907f6022c20d848509960dc41f784d30236010c49a82b114da0bcc1668111127a003449b841b14da0b34003892f06b20fec242811b127617bc2f8862f0bd2022c0298043126a08541d9854301c206aa088c93b042a227c1d98111125a007c0a0818104da09ac12883ed1245060621f8287051e03842c681aa822312cc145854305fe0f1c14b87cd0fb604442608180835725940d5405383a624dc20d82c1127a001c49781d3126e0bd449684d30236013c242893b008624d45368325059a014c1d981b10d5e17a42f580d5070d0b060e98937009e24f4149c937090a0dc420d860283a7003449e41a783a6136449e892d09a6069a0e9c93d000e24ba03ac075131907262bd873d09c1068e35c869705ce01bc64e40439276007c0e984d9170a2b044e482db0f6624b42a28b9906de07c411f893d09aa141c4e984110086124464e81a3193a072400f8b85127a1d4c2f98564839310dc2b941a3996214bc193800d1249010e29784d50346124456089d303a6136400f8507127a3274160893d0c56001c49781d309b22b044e9801f170a24f42698bc10aca141c1ff81c9125a07c411f81eb001a0a4c49b8c61042a19c40378afb193a299c04583590ac2150c55384df008623f2160c4510755068e0d18ac1125a074c26c8b9903e208fc0f5801f0a8a2e1449e8a1115fa0ed4269892f166a2f044e9856505820bdc5a5892f127a24b42f488bf059e01bc31581d307fe07240f5801f06b20d6c2dc42f7803e24bc49e82cf00de022c64e86710c56074c26c8ac1166a274c5c284d31782159428383ff039207c411f8af305ee15445448c4b0a020c6c63088d1000a13ac3b68a6b06b226b410a854285ef2b0459a892f127a0b3c496862b03a613644e9801f170a134c5e085650b062e642a282f70686074c26c8ac1003e2cd428389d3170a24f42698bc10aca24bc167806f193a08fc0f882f718c20894579862b01e20be436887f106350d0e1a1895b15621ce21a1c0e118c201bc64e848505d6137c3d0876d08360d641a186670a4a0e7403842c1996200341498cb9126e318410a867100de327455384df11a2256c6258043115a2ac431641a3885a24f428f85150346074c49e82eb039211d430482c10c56199c2ee838106e20a1a160c00d076e18ac1ff828b05820f8c27f86668a3f003449b44d5966a001c49e4491892224dc49e806f000e24ba248c00d1279114600f8b8509a600345e08c610aca089221bc01f170a24f400384d3125e2f042b283a3844a29341b3c36718c1010e2a88b85135a29ac5798b4b0bd222fc30286d500850d6e2ee86668637318433883ff170a312c46884eb0eda29ac4ac864a85ef003449e42cf927a003449b422d97822e140db8aa712b62b9c5728abf156218b20d1c14b127a11fc17581c903a613640f5800d06e20c6c1e484b9045a24dc17b83a303460b2c20d8a19051609a44bc86548557129c2284223826a16420eac017002a24b407885f10a460d441f088a90d3d072649e800d0e4a24f208ec2630392047428f41d3892224f4358892d0b061acc4b286bb03a61a9c1458725001a24f20e9c6bb12761ac449685830d66259449e848505c6074c204808b042a12440f184d5034e227c35e8001058a0d6c15284310c86185416781d50aa22084317881f086e1494155839504451af6358893d08ea171a35dc93b0cca1ac40e9840901160efc04b835d09760d6427e46b392761994358893d03a610240458491125e1cb42f28139051612cc04b835d09760d6427e46b1927a003449b46a9875615f2248c93b03a608542484509803e156455d85088d4f095441c46a5896606ba34dc7050d720b9c2b046938f8e0eba1b3c2051895020e1b380828d1f15842be468b970a1c8c26f45b3868a16ca0edc34503b5123e1a2848e8aa70d142a940bd868a02f2011c34500450f9e1a283e688ef0d1423b4543868a150a0a9c34502a513061a284c0896f0d1425b4129868a04a212ac34504a919261a286488d0f0d1434d408f868a023a341c3450d3513fe1a284fe81ab0d1406a40a9868a02a2036c34500d917161a285c48cf70d1435440af868a02bc49f4493868a124a248c3450921081e1a2820680130d140044517868a145a0c0c3450301088e1a28223127d08161a282048c530d143144581868a16022cfc3450b3d16a61a285a88a4f0d1429340f5868a03d22a3c3450a8d19be1a28aa08a130d142844315868a0c52336c345152d05f61a2817c891b0d142464311868a0c42244c345091109fe1a2827e8cd70d1423b4431868a10c2217c345085d109e1a284268ccf0d143644665868a1a9a330c3450cc110661a28418806f0d1401b4413868a104a26ac34509a910361a2840c86cb0d141b2463d868a18f2331c345114907be1a281ee841b0d14106465f868a209c49f440b868a102a0e9c34503a50fc61a283f089f70d1427d43ed868a0fb20c3c345030d0fa61a283e880e70d140394657868a) (ReplayFast.packedGroup 6 0x18740c0418f8a7a15f4295807b15e22bbc53283650d1a312c4b3830716610606537842a824b2e14092848b0cb905d6003811b126624f426c8425159a1dd20b7c007126624f426c8acd0ee904be49d80f9025224dc10a811b127a124c496816f0dea25442b3812f125a220449b412f8ba604bc03e416f8222046c5e0832f170a24ec07c84c5169624f40948ac10e061884563839b0a5e085464e8cb1064e05bc097893a82df14cc03e83c5075615f2097c11b126624f409483fb09b20d64496831f126e102c0458215092618543088ad10d1a0e4c251896304f21874085879f04da1a541a581a90532181a089c14b06e224cc26c881d1432130c40d407d9262052c23f808b07f624cc249892f02d2132433d807d08ca1de207cc937042a04a408d893309b2124c2ed88b3025e24b40b789371166176c26c892d0a5218dc19782150926000c07c8113125e05d41fd808b10f6157c259835c82eb14e443884b9059a1bc4289800d144105be3f588710dd61bc4146842712c504be45985db038624b2094c11b126624f426c8493127608542d54125970a117a08dc4d31279044666c8007927a001c36940ef851622a431d40ed878e12d427e40e98ece15f2073c8530af9032639d80c7993a2a9c27585e681632bd412c40a58d722bba04ec06b0ac1004e00980170a21026e035873c80fb1364249859f06e601f2049c7ab05c901f623f808b07f624bc133867f0b5e1cd42fd880d069501de64e83c5075624cc0038cd90af9015e4068631127501561d581b70391014e4998007125a0bd442280c506e9006e0458235118a006a01dc26d04ba0f7201bc08b0812128c4884021864e1aa2006c493078616d440684ae8013027404587b70252025400c892e800f0034498893d001217a4003892e801324f4496800d12620024269852c801324b4006893100a624bc2f481f1047e07ac49d8583117e00842a886050bd6227c18182f90daa0ecc3f08009006e091442785a0806f0834326813b0cd618741058873043100860068b4909b218943058b8506d61ecc2a28b9900a624bc59a890911be21fc1ed84111896217c49a89310bd222fc0f58d191276022c01b80950bba2b040ba895d107e008425d84b9042a1a0c30785810b823274191850111a60eac2bd857680431364305800d1262014c49785e9117e07ac01b8077046608ac01d8935011610fc04a85dd12761a141e88299081216943578583127a089c04f809b031e24dc02a8935127a11ec00689310d5e160c0008287004200d402b80a5024a039c42340578b3a01744328a8c80ab038414785210b960a1c2ce88030d22085409185a314620d242c0889d068d00ee30584d900a624bc0068935006e08cc04589310bd222fc0f58077012a177414c80550c160034029892f126a00dc04589310bd222fc21f81f1047e027c01d8041006a026c143800101c2107c3eb85ca80ab089c25d84b90c1600344988053125e17a445f86af0b0607c411f81eb127608540918863025e00ec181862f051a010420f85210fa6053a01dc4090116035a01bc055127a24d41718409007607ec305808b001a24c4029892f0bd222fc357858303d624ec0048123006e004c387857905520334231846700ae177430e820b07ae084433582390fd621cc19e827d0a0a0a6c4018a3f0902194c00689310012160c49d8abc80af24f42338463019a0aa419a8013001a24c43578053125e17a4091893b042a10240f5860b117e022c2c189c108da193c3f58685082e28fc24087490192133434f845a806f24d4204837b0516015c09d82970bba00dc3a58348807724d402a893b007601f415382af085e1a1a03ec00d12621abc029892f0bd2048c49d82150812182c04588bf03d60dec145805702760a5c2ee80370d0612cc03e834506c101f61ac817080ab00344988937047e07c45448053125e1abc0744053800e24f2021c92f0bd202a449786a3170a2f042b78a6a807b097c34b401d99621d4c1938afb1552145a00cc1eb03c61f3a006c93b127a00340218935125a001c4978055001a1a1c021893d001a24d449684d3003e001c497801d0116160c31580530bba00f42ee800d008624d449e8007125e01bc1fd82f5090a007400f808b00a603bc02e80190ae213fc1f180b0807b00f41fd835909fd00f62b8821104da0cb401e823f09ad015649b817d0c6a0384332403d8a12167a00cc211056e09b4076400d9962069c5cc801f170a15141b78043189224d449e8007023600342698371125e2cd449b8c61178201bc484892d0802327416d852f0f662b1c42f8327003205b4149824b0f9201740ca81a5000224ec68c80ef15822d745a580e1042a274c579807d02de00f41a28274807b140c535803d0d6a1a741bc857b19721b8c24e84e0803332c449e800d126e001c497806f193a14bc0218c49034e2e6400f8b850a8a0dbc2698bc108022cd448482db0f662b1c42f8327055e31841f78053126a044402e805501de2b044e9856508a223441d580190bd217bc5a5862f15e610142bd842d1276060428a8093042a010c49a85dd00e6193428a871510c20e3a049c4b3077a007c045893708361214265837109720b2c50c832908c2055c2648263018d00660218935127a001c497800d126e069c03782af022201740778053003e15c41ac83fb0116)) (q (ReplayFast.packedGroup 6 0x312400f893b005a2b044e48b8505b60d5c2008169090a24d40458165125a0704443826703d613640f883e90f662b1c42f80b7110601e400080e101f216a464e800f02ca24ec2d4800114420d8c1fd873709660a8c077400f9696003c3818ad30aca03ac5588106801f0bd403c84cb003e132413381eb0c3601940b2800101c2003c04583e9005a221c49d84d3016e220c00d8c4917822b044e48b8505b60d5c20084d90f662b1c42f848516961c0c2b280df09a62f0400f8b8513920b6c3d98ac7003631245a587030aca20fc24282f50996132403283570802217c49a893b02ca24b40e0888718c2115431a8b3715e629ac319869300fe02ec34d40df81be03ac03f410782222e144e482db0f662b1c3818565149a10a453585c30ac215f207cc363001e0bd41338a190b1223e436f82a90ab229d42ee83fc81d702ec2d840df8036312400f816509b2134c5e08b85127600b456087030aca234403c8363110e02dc4e482db0f662b1c045826707d207ac49a83fb01be2bcc59b806f113e32745268561154e154c53d809081bf007c2698bc1170a159441f81c114d60d4c067c5610b52327426f40bb8b52327203fc11102d215f450c891b08c211943e5407982ca00b403f8165110e24ec01680b704ce07ac04583e907f60c3c2e28445050e219403c828b09fe199a03fc0e10b7e001c00f8165110e24ec05b826703d6186c264848505ea006c49a808b07f624b409b82d70b8a29d44b583730c46132c5138a2505a202ec20a83d30652116421a863514ee033c03f40bb84620e8205bc1eb01160fec496826706da00e40578001061e171422040af83e2288407084f70e6d00b60b4848505ea007c045826702ca0abc01681eb015e0fa420d83fb058a1c24221803901ad02be2df813705ae29d422c8240805b132c44383590836007c49d82af099205a424282f5003624d404583fb04ce00b425889730a3a07e40768431015e28b41dc839905521b7c09c870908ee0474075887b039a2522016c00701fa0594062841b090a0bd404583fb125a099c05b8137027216fc1bf82c511ca0db4016809f0d5e161205bc00706b20afc00f816501fa0314265841b099205a4269848505ea24b44438267145a02dc0b484d302ca24b41b68131037902de53a85c7058a239453e821d06fa06b454c86af08b21f3c288401b92760fec443826705c200fc00d81eb03ca171c22282a5082624f40b4846b0cbe0d5432b86150976263c538837e8037007c045846f003624f400f82670c36132421983310666045c2658948803700fc4438267016e24f401f82e111e60fec17a803f08d606d40b4801f1276197c443826705d2285c154801b0e5e266422040b7927a05a41748a170a6a179445184450175024e11f83f2811307c411f84df06ce170a040c3ab0af901f653581e105b100161fd811b126624f426c849312760854002807d018a0fac30a866d15a21f3c2ee808b08260f1c0b6808080fb001c49e82f51089001649d8215023624cc26c849306ca001203bc70313a62d2c2f48b36805324b419085230125009e2b8820e800b046c499893700fa04a44968359065e2e1456089c905b624f4002816d011624ec10a83fb193a2f041c4838d093e02dc0e78081095a17a42f88b4b0e060e6c3108ac7004e00a443d87eb0abe2cd4579865d078a15cc49b835907f624cc49e84d90926184418a837500ee0314510810b109a1e7c0874029822224dc256814117820cbc5c289c905b624cc2f48b4b0e061884563839b127a132c4e685f1077a0aa42978359081605b4045893b042a34641fd84d90926270430e820b099218043088315038a0a740628a21021632c4558879f0de206cc193842904b6087c20783c508de0eac59a8a11069e1d742704027823624cc002893d025224ec49b832f02da24b41ac808b07f60e241c68081139a17a425684b3023a132c1dc83bd07f624cc26c84c90c02071424180c5036200a401380de81030ee41de82a9125e099c2648a2d027212cc00180390fd611dc06686fb0996076203ec129126e24b41ac832f011624ec10a83fb023624cc49e84d90926176429b892f0992132c1b28615145a0e3427f8139038a12cc24f8178800b0cbc49d8215023624cc26c8493000a1764083892f02760d945164005811204bc49d80f90252022c10a83fb023624f41ac8005109a01f40b7839707220f1c0404005811224b42b3811b126624dc0ba812f090e24ec07c8931011608541fd893d092614f4092816904ce044c49a817d1442133c0868a7900ba0a3427b81b1000a06e40774125822224ec10a8937092614f4295811b17820cbc5c280f9098a2d2c56087030c422b1c1cd8089125a159c0ba812f13be22ac4578c5f0252327449984d9125e2cd42118ab1024a0f142b9857d0ac22a9c4688c4b02fa0814510810d055a14c42cb828d0f721eec5234113926613642794089822224dc09788ab115e24ec07c84c5169604a4197808b170a317c10a8d1907f6327408d8933127a13645e08493196214bc4968ac10e060e6c3108327158e02241f28007023624cc49e84d9159a1dd2044c18f022232742978cb117820cbc5c284c516961c0c1cd8327081e1884563893112661364249807d1562044c59a8423024a0f141d58a1109c21cf403581b706ca1854346808904f2) (ReplayFast.packedGroup 6 0x24f417a8045126624b400789310d5e007423e803b000e24f401680c501f900ee20d80fd06b20b2c25c86130e120eb405f80c50bf6219426588a10992050c04f83bd089a167422780a1014627bc420803b125e20b40998265043a0a4201dc0c5125a003c49886af0bd212340458253087d00b649d804512660124026800f126200b449686af0076022c00e83fb127a010c21d8149087e0edc1ac82cb097212cc1458a450b5202e41c84043800e002449e886501f900b6003893d008a24cc00e800f126217a4497895f0012219407e401d801201241fd893d008a24cc496800f12621abc49d801d0b52123c036804d0a4e022c01685e90bea17dc41b892f062213ec37985dd0c3a082c0f5868110d2020c4d5887310f221dc14383190a9e029a016c02d000e24f406280fc805b001c007893b008a24cc024801d009a022c247852700120fec49e892d12621abc06a8393007607ac01183e901fa0d642598865078e17140328310804704440078b49170a002c1b5893101521ecc5e08ac7082224cc49686af0726035449d85a9193a24bc59a804301ba0e8c04487530ae61a3a00ec007001201241fd893d008a24cc496800f12621abc49d82af01fa0d640628865005a001c08880451266003c49885e9166e24bc2fb8b49127a03f456087030e3e24b406280d50992132c0048865018214bc1578d2900921abc5e0893b011604dc2e385710dce14d41eb8a75042e24d404780230c16198405e84e709d2198c33484a703f2288c5cc821315620c4c34c8c9d06fe054c10d8ac701662c2c4d68c6105b20072016c4ed04ae094c0f5808b0ae225ac108843f026e177414584b3125e0a5c0b882ff02462cca004c007009224f40228933125a003c49886af17822d241b18ac10e061c6c029802d170a188445e8ac70012011400783630092014c016800107f624cc49689310d5e24ec2d4848f0a4e20dc1a8826d009e03541c9828903d616e42ee80650c89002620d80fd0a5e0b143848a7d018a095406a85650ea600240038111001e24c4499892d0d5e24f407e86e7018a14bc658808b169207ac1f4809500860e0c35c8c9d00410026566800902222f040078b490e061c6c3108ac7117a15943a98cb1127a24cc49885e90bee24bc1bb8139193a12fc1938c490afa29341d5402185ce0082032c7ab0f5a172a016c1111782003c5a4893d06c62b043818931126624b435782070c1600b41098ac71732000449d847314422cdc38f8023015a132c026863d0cc2139c274831d19620b7c558826f06261a6420d852f058a327405986e314fa161c2648753077a0c9c14e857d05b202941d540538002012449e82f5008a24cc496893b001e24c423e84390c12162449a82a900a611cc336836910a605b436f849480a724f41b180450c12162449a82f508720a7c1638001009215c40298933125a003c49886af091e149c41b835104da013c06a8393051207ac431896b049e04ec511884d10aa13d2029c007011611f40228933125a003c49886af083603f425c870914fa1b9c1be8156809f09b4045867d1442128c0c6813b1455013630581ff0cad012610a893a808b134c49e402d800a176c33a8308803f162c0ac401b809a1fdc02486e701ad003e49e80070222006c496800f166a242400f8b8505b60d5c49784d312662f0449d806f042a32741fd80fd06b214bc02981e915822b1c4e984110aca1d4c0168065000e0444007892f09a624cc037801b005a2f044968053003e07a45638b3512122e1416d835708220fec56089d30aca1d4c29780fd193a24ec10a8959008a007c2698bc1170a2cd456089d30aca2e6449980c5011624bc2a281a3044a256c6308ab10c6a1ce43168b4b115a17a42c68233033901160df857d000e003c49784d3126601bc1fd801f12b200b40298bc1170a2cd456089d30aca03f40628c9d1276006c49683ab0ac2123c0228b4b15e601e4027808880f3001c007892f09a624cc03784c901fa03141ac808b07f624ec265848506e2259401b835d049606b2032cc49149a16c42be83ab0ac2123c293807915ce0eec27f8aa707222344069806480f304445e08b351582274c2b28a4d0a5e16c42be85610b860eac5cc80c5127624bc03c8045147a1bba03cc11117822cd456089d30aca2e64297893b042a24cc4978545149a16c42be83ab0ac2123c29385c3154e256c4688ab118c21ce41028489169501961028c60809f2ac421e4045891e2e6410a8bc112661a8c2f4858d03ee2ac40448abf080601f2016c11109a62f04007892f125a24cc0378053003e07a45638b3512122e1416d835708220fec56089d30aca1d4c2978c9d1276006c49a8c4b12b229342d8857d18962f0459a8ac113a615945cc85450756158424788d30b86256c55887390c5a2d2c55f88b30819006e022893b0836003c497893d042a0bd403784cb0036059c1fd808b06b20edc43d8a250992013c00384c901fa03041ac801f01160fec0b384cb12760dc4007892f0132113c3f78589055227042ee83c7005a28aa027c28b009e04742a0833f01a227c2022c93309a624f2016c2630209006e00385fb01f9003e49e893b042a007c49d808b07f6221c016800f0cae17745168137027211141e384b301160fec0b2892d04ce0db427b80450d5e0314568862707c1003e2698bc10036)))) (q (q (ReplayFast.packedGroup 6 0x312c2b988d1081e08b43c1801e8097006459a89d30aca134c5e04049801209c439840458036002435780930409010e00d849309b2167a01ec01b00121abc29480930c6a010c144402d803600241b98073051e18d429a835e803b006400d80171562250c2b2850d09b2018c0eb82b8802b005c00d80090032000c0078111008a1a4401e85e9125a134c3578ab101261a8c56089c905b60d5c294852f01162f041b88cb1116603fc0168ac70842012c00c801b002e003c088800300122b044e482db06ae24b4357803d09a62ac40168bc1158e108420588b30a5203fc022869101261a8c297808b06e232c407b80f10de20bbc00a826d0d3a1a54466893b12be10fc59a8d19069a0ae428684030e2e2bec20780491896243c2718453145e139430e85a0802b006c0048017001e000c08880190a8a0bbc37883ff06b22b044e482db06ae24b4357803d0bd2134c558802d17822b1c21088b30a5203fc02286a30a5e022c65882b313ea0f7c3cf83a91732132426584e3079a2cd4625819903be15d45328249047a2844216893b1a32138400e801515c60ae4521849a803b00240038545001e006c269803d0bd20ffc1ac892d0d5e022c1d48b350aea23440f582eb154a1e7c459852901fe1a4425c8ab106e2013400d893b173207ac560892d09a62f0465881490876013c1198381026a088c2ee801d02c221ec4e0404f8012003c08880190a8a0d3415c8a43024d01361438a0d009a24ec496809f072a165403884c1146101363aa85710299012e1a8826d0086233451082891276257c21f83750c6a2cd44a18d19069a0ae42b28c4b08061c5c57d840f0093003c00181110032006c65888d107162844270873d09362a9c53586411939011600d80090032000c0078111002e00f42f483ff06b224b426986af15622b044e482db06ae14a42978bc1196222cc07f802d158e108402280490de203d45cc804b04ce094c59a89430f3e1594271871715f6312c124857c8097005c00c80030222003c0048ab10a5e022c1b88cb1119a10fc1a682b902e6159438b8afb0afa0eac1c5822511a232741f38c4a8093006400d80090006003c00b8111008a2b044e482db06ae24b4357803d0bd2134c558802d17822b1c21088b30a5203fc049852f01160dc4658835104da010c4668a21051210fc1ba863505722e6462580390a1a299459a8717049215f2022c0030036002400780191582272416d8357125a1abc01e85e909a62ac40168bc1158e1084049852906e200041a8804314420a241ba86351732312c01c8a65166a250c02285650b81011600d8009001e005c0888ab109a624b40498ac117820a2431a8c4b049215f2021c009003622cc2f485d70376063201ec0190222003c004801b00060ffc56089c905b624b4294852f0116134c5e08cb105d624bc59b85351276099c2e4846b007e274c01d80d50b320e6c0008691054a279442c84310ebe22cc10a808f0aca1c5c2be83ab044a32740ed831d121e0fa422988b700960a0201dc01913920b6c4e98621158e134c5e04025801e00242a280191276008c206802512b500e600b82eb01160fec13389f7103a0142016c019003600244e482db0f66188424b81010009008600d8009125a14a435580050bb60544184401b9266134c49e4019970a005e001832e801f000c62f4009926e000e49e84d30012003c498892d12661abc00184f9125e00e42b6800f1262002449689330d5e000c27c892f04ce00e4305893d002e00544bb80c509d21be400c8003001e24c4062892d01aa24cc30584bd0cdd006604583590036047c4d884cb03da064423482090211000e0458019125e002401c800f126224b402189330d5e1b9c4bb893d05ea106c001847d0596110c06b400382220d64297808b178200b40078b4910022e143108ac7117a00244d980431582006459b8af30cba1d4c497803b126224cc49686af0dce03144bb893b004216cc64e84f7007a08fc004892d001e24c43578003127614a4459853f05a60f8404f855b0e8a1d0407687eb0832155a01ecc6115f6089401181bf14d615f413f83aa804304442978bc1005a003c5a48801170a188456388bd001226cc5608019166e2bcc32e8753125e00ec49d80211582003c5a48019166e00245c28bc1002a005c45689b3156210aa010c6b90046318401e83e702fa32746588020807b04440078933126200244968043018a035401e8b9901162f040168b4910022e143108ac7117a26cc5608019166e2bcc32e8753125e1abc37389770a8a005400b88ad15c60c740578ab11962023435b838b0af900f649880f505a9008e088893b06a62aa424c857d019e0eaa00cc00f126200244968043018a24cc35786e712ee24f417a8015002e17a400c82b3004600e4306808b0c3613240258563023e26c420d84cb12921464502402382222f04016800f169220045c28621158e00244968043018a0dd42b2854515822e6400a8017115a24c455887f912b61ae457188bd0ea626cc59a808d0d2600f449986af0dce25dc49e82f50116012c2b180450012010c4bb892d001e24c449986af0dce158c02580c5012617a449e82f503ce008a022c3ab083615042be4043800e24f407e403b927a002449a83ff0f6100b600784a4803b04f40f2893102d61bf449785f9038e1172004c0070012) (q (ReplayFast.packedGroup 6 0x12e41ac893d0bf61884563892d018a030405f808b07f624bc133895f0a96219432d80010592013c29486af01aa17dc02685650aaa144c21284f70442009a027c01b0006006449e802b125e257c4328c9d01862f0456089c905b6007c03b839b0a5e32c41938621158e14cc026402b87f624f4015804f002a24c402880030036044400c800f005632740618bc11582272416d801f00ee0e6c2978cb1064e1884563892d018a0dd42be8565044a0eaa028c92f0a6a1cb42f2886502721a92027c01b02220064001802b01862f0456089c905b6007c03b8621158e327457883ab073614bc65883270af900ae004800f0032006c0888003009e030c5e08ac113920b6c00f80770c422b1c1cd892d193a123c29d8931169624ec10a817d0a4e20844978b370a6607045798afb044a008c535857309b215f4015809c809f006c0888003003224d469480c317822b044e482db003e01dc3108ac7073624b4062893d193a013c00c800f003624f449a82eb18962b0400f807701862f041fd802b09b208fc2b288d100a2003c00c81110036005c001854501862f0456089c905b6007c03b839b193a1884563802b09b215941128573173207c40f5892d127a24ec29a85f1064217142be8b35045a1582028c86500020a94410897c809f24ec68c856b042a013c15288650a6a0dd42e7404f8032006c0888003126a346449d8359127a0bac0618bc11582272416d801f00ee1884563839b07f632742098859011e012c1fc40498a8a0064560856514be00143a683388057006c247801f127a13ec251802b10ca24ec29a82150a4e2082015c08b0541007e00c800f002e000c2a2801b02222b044e482db125a030c5e083fb127a327400f86af0d5a2d2c5cc87b30e062b1c1cd8565044a15cc02482fd00a6003c00c80030222006c00480c317822b044e482db125a007c3578b4b0e060e6c64e86ad0f662b1c2b282250ae624c468c840f127609ec49e814b08fe013c49a8c490c8e234402889b3005605a459a8af314d60f3c063405180360144496801f0d5a1abc0248363127a0bf42fd88f9126224ec13d808b07f615c402a801b00920d8c49e82fd0bf623e42b8892d003e1ab43578931029609ec1cf4055871a0cac09f821503d60d92029c053001e04440018009127608541b18001193a089404583fb0afa01342b08813091e01ac15282830826193415683650036002400181f101c2243c54a85230e51014e49a8c4b054a234442c8b35045a15842be4051801e000c00c801b009224b400f86af01862f0456089c905b62d2c381839b193a1ab43d98ac70aca08942b9804c809f0124348893c80932ac400f801b000624b4357893110ca051449e80bf049603042e386ad04f60fec02785fb12be11fc0a3891b0cfe00ac02f80cb0992018418b804908e1013e00781110a8a006400180170036002414a892d0d5e24ec0618bc11582272416d8b4b0e060e6c64e86ad0f662b1c2b282250ae62bec5cc808b07f624f4011857d042a256c1d58561162a1ce4247806b04ce169c09b846b0a4e0bac01f8a7b0326081433b404992b2178200fc01b0006006406280c30d122b044e482db06ae24b45e0893d193a2b4426c893b0f662b1c210804910ca000400f8cb10a5e0c9c026856513a61c0c59b8b4b007a005449a404d801e04440018d19081e24ec49e8c9d044a0eac508857d09c21a4404d4049802e006c00c800f000604440458253087e2b044e482db06ae2b4426c87b301862f0456384211a3224ec49683fb127a327400f8cb10a5e0c9c2078045002a25644988b4b115a1c0c55885650852089421e8054808b006408880031a3232744e482db06ae1ecc210852f19620c9c207893b127a2bc41d58a110afa13844af873d009601aa00fc01b0012005c4098ad103e213640f580c501861a2412980c101160fec02682d30092007c0af85dd0416187404a86a1008a13dc1f884450ab901160018111001e002400d854500322ac42948ac113920b6c1ab87b301862f0456384211732327449e892f166a012c0228225189615cc4688d19081e031c39d88b301fe256c15c862c803f000c00d8ad103e208fc26c81eb018a030c3448253009e002400d8003018a204c294814f009224f400f85350d3a22cc37a821501fe03941308701045e0a3200fc01b001224f417580c5102614a42c980c10186022c1fd8865088a00041528d1905120e4400f801701160fec01f89f70b4e1374174401f925e007c02281d51a5217ec15e815d04d215c40a5844b066d013e29d8934809b006c00b80090222003c001854500322b044e482db06ae13643d980c317822b1c2108b9903e208fc64e8b4b0e0615941128573009a000c0078019003600240618bc11582272416d84d90f662b1c5a587030aca2bec4988357084207c411f80c1017e24f40e08d19009e0bac54e802314d62bcc59b82050071013e00d800f0222002400180191582272416d835709b21ecc0618bc1158e108464e87030aca08942b9840f173207c411f89351892191c10288d1166e2b6c063404d925e2cd41028ab118961ce44688d1912b608b4207869b142213840bf873b15da03ea00fc0190012003c00d801700061514088804910262b044e482db06ae1ecc0618bc1158e10845cc80c5193a24f44978b3500961a740228225049a) (ReplayFast.packedGroup 6 0x145cc836f00022b044e482db0f6600345e08ac7084224b41fd83590eea10741b8808b193a0074049827b0d5e24c45a587030aca08942b9840f003e01341d58287049628442be84e10972246c39e81c5071a01ac00d893d000224b435789310062022c1fd8959006a06240fa80d8803b001c008893b042a24f4000877506e20fec00e802500420e5c2ee81af11920c42012c545003204440018017001e00740088d19127624f44d2800517320dbc0008ac113920b6c3d9800d17822b1c21083590a5e0dc404583fb193a32c400a832712622d2c20787030aca089402683ab050e092c508857d051e00c454684e1097211fc144805d0e7a06dc01280030012006400b86f107f6256449d8215001a2f0449e8001125a0d643cf8ac1000a227c48786d509c612ac42687570ed619ac32585dd14d628b44e34025989623443458af3166a13bc22384490abe1c1a00fc01b091e149a00ec5450036002408880190006346449d800517320dbc49e80011582272416d87b3001a2f045638421125a0fec1ac879f193a24d45788635040a243c2b982890756103c1e68a1116961384381873d0aca01aa008c0190036002449d8215000a2b044e482db0f6600345e08ac7125a0a540138029000e000c00c854500360024007801f03ca00440028b9906de24f40008ac113920b6c3d9800d17822b1c210892d0eea0dc404586af0a5222cc07f8ab10056247400a801d166a00841d283a7091e2bec42b802504061642015c0190006001456089c905b61ecc0068bc1158e24b449a853b008900a65a5801f028a079414a893b07f6256401480070012006c1fd8959042a003449e8001125a1dd4002808b00420e941d3848f0bba215c0b18629062215c451081d48053151400781110006006464e8005127a2b044e482db0f6600345e08ac70e06159411283ab142234645cc836f084215cc20781e5127615f4270895f07921cf459a81cf0a9a06da013c935008a123c2938204803f006414a893b042a001449e8ac113920b6c3d9800d17822b1c498801f00060024498892d004214ec2ee815d0621007e00a8044801b134c49e4005927a00142698bc0800b001c1fd893d0002003449d800500860dcc53b84c9083a009c1fb84a7045100360038005135a26cc5af8b5d0002022c1fd893d125e1a8c49881d103960d643ba841d07ee12cc023838c800b0034002801f0041003600d800909b2000404583fb127a24ec014892f166a00ac03185e90786010c269800d015200540858ab1125a265c49a8a211582227c36a84030c3e1d34033402b966a2d2c5798ac08053006c26c84930946009a006c01b002e010c35584d9061e09fc41b8393125a15fc510863100190086003800101160fec49e835909421dd200fc0050012006c49d84d9092624b413f880d008618c4100857f00510016003801b0012007c68c893b0952129c49e8001125a1ab43ba842506b20fdc560841d0a5e32c400284d90926022c1fd880d0086080417c8a21004200542948935025a155448788370a1e28da010c003003204444e482db127a32744988b4b09a61c0c3e786210736197426d8ac7064e103c027401f8042006400780030222346449e8ac113920b6c2978cb1000a327400f8b350076274c1cd865d064e08940db840f07561cf450881770675009e00b83fb01160d640008267145a04e41a5401f802e0fec04583590002099c516813906950016003893d00021dd42128005002e000404583fb166a2cdc00f8267145a060c06c40218e9e24ea00fc01b001224f4000892d0d5a1364249808b07f62cd459b826701b2134c01f8093126a18d402b40058036005c26c892d158200843568b4b000a1d340bd40018012006400d808b07f624f40618bc1125a2b0400f802b004e204c0248b4b0dea123c49d8215000224bc59a85ef0be20fac57983210c9a0f1c0288053136626b425940538e1629aa028c0030032006c007811107f6007c49e802b0bf6009c024893108fe000449783eb1276085424785ef0be20c84326841302da19fc68c80c317822b044e482db00ee0e6c64e8621158e01441128573081e2aa402783050602312c63a80c88003003c00181110036006449e801f0056009c02489311a32030c5e08ac113920b6c03b839b193a188456380c500a208942b9840f12760854247847f02962d2c2fd80c1017e257c0e0881b0f5e00044ff804f0a4e014c004801b125a204c26c86ad0f1a00140aa88090611014e410859a809f003c004800302222aa40db869b142217fc27040498012006c49688130a5217a451a892f0002257c432402780362b0400f807701862f0401385e900a2006c007811100060064060804f0006006400d801f004e17a464e80c317822b044e482db00ee0e6c2978cb1064e1884563892d00920132027c5c7003e009c2f48b4b1582013c59a8af3193a030c5e089c905b601dc1cd852f19620c9c4988d19081e24ec01584b906b21884563892d018a0fec11283ab1422138439e806b036e25641f2837500b6142a028c019003624b4024c5650d5a0122027c01b002e24f400f816d004e00ac2fd85e9126211fc33f893b02960d6406080bf0bfa152c54e881b030a1f1449a82150ec628b2013c0030012006400d8017193a030c5e08ac113920b6c00f8077073614bc65883270056))) (q (q (ReplayFast.packedGroup 6 0x18d4496400d803215140018111000224ec2d48371000e2e641b784d3178207a45638421000a003449d80090036000431f84b7125900364978b37001a00fc01986ed143215f430c8013801e00640018c4914ca32c42b285ec80231514000893b0012006400780030222134c5e0800703d22b1c16e892f166e2e645a5801115f6070432385a906de108400285fb15822bcc5358aa90d2e1a4c040400d800a11642a2800112760074088800f0032000c00287350c2a16a449781690382099c59b8cb1000e2e641b784d3178207a4563842100260ad42d78a230796214c56089d30aca2bec38b857d0b760d4c53585ed002a28f2003c01b0002001439a849309b216aa002c93b003600043208001003a24ec26584c9000e24d417580270006003c49d80010a8a00640888009000e24d456083711896134c5e081e9158e29945cc836f0842001400380391269001659a804b000a23440a0814b004616a400a895b196217045a58a530afa0d341c540058006151400c8017001e044449d80010036001c49a8ac10116312c2698bc103d22b1c5328b9906de108449683ff13a61594468800d04f6024c01280150b822d2c5798285075615f4348802903d607942e381ef10ca00d441080048053005c00185450032003c088893b003a000426484cb001a09cc00389351896134c5e081e9158e299456089d30aca2e641b78421004a1704468801516962bcc14283ab0afa11fc1b88691049619fc231810505d6045468c840f1422138439e84b9125a204410a80b5025600a4048834104860aaa014c00f003215140048af51582312c468867915620772013c92f0bca1cb4090895702d2248401f846b11fe101c2b8813b022e0efc04b808708f208540c583850e3a25844244025927616a4000400d801e0064004893b0002006c2698bc1000e2b044e985650996132462581e9158e299401280030a8a0064007893b002e00740008111000e312c2698bc1126a2b044e9856511a214bc0f48ac714ca2e641b7842103d6003465880150b822d2c579821500d20a1430a879900f6039c1e04025845608c412384c70b52000c2a2893b001e044400c8d19000e312c2698bc103d22b1c53289351582274c2b288d117320dbc21084cb099208ac11882470d26103c11a823706e232c400a83ab169628442be8af309c211fc25c8691024e092c53581f303a20b0c4f7400d927616a40004007925a24ec00180090002006400d800f000e16a400a84d116960bac2698bc10c8207a4563842115821c0c2b28afb001a12dc4978b37038219cc5798a6b00450036000893b003a006c0048215000e0f9c016837105d61924039828f0c6a24bc29a846b050e0aec28840078012006c000893b0222000c0078019000e24bc1338b370c8e31242698bc105da0b6c1ab84010eb60034311802708fe00a406685af002619040f48ac714ca1bb42be85bb0f8e23440124029927600040138007001a1b8400e80091276000410a892f07fa099c22b87bd008213c43cb40278036007449d80030002002400c800f0222001c0068215125e0b5c31183710f5e32c40b48b370c8e31242698bc105da0b6c1ab84010eb61b8436f85e302b61b6c0f4887b158e157c53286ed0ad2009c49d80010036006400e8111001e000c6248a65042a188c658823b125e099c2698bc1051e029c019837701c22b0401481a5033e18e407940298c2a14cc07485ec804f0a1c30c856511a21f1c03d857d09721742006c00900360074088893b0002000c0078019000e24bc16b8169166e191c62484d317820bb416d835708021d6c2d482150a8e32c432681e906e22b1c3d78a650dda00342be802710f621e42af856900f61f1c4688024804f0064004800300360004088893b003a003c2d486471892134c5e082ed05b60d5c200875b0a8e07a456386ed000e24bc0b482150c9a0b5c1b887af001a15f453282670dc21c7436d813b019a1b7c0de83f50b5e16ec0d087c70b5a2342012c56515710036000893b003a0854370847f10a61b7c36d4007801224ec000801b003a1b8449684b7000e08541e088530c99001e000893b003a0064007801b0012000c088856b0b5234a43238c4909a62f0417682db06ae10043ad8d19000e12dc5a585d50a8e00342b28ac715f6146a003c001127616a400a80071269008649d8001126216a400a89351262001c496401f83e20dda00ec93b0c2e0002008c0190a8a1522006c01907621882003c0090002040c1f3801b007a17a40c3400596620d42000c00107f6022c008892f04ce001401f80d8800b1514003800f0222000c00c8c9d000a24f40008ac113920b6c3d9800d17822b1c0088b3713a61594112806b0ac2284449a8d1917320dbc2108573081e24bc49d84c9125a0d641fb8775083a013c270873d004214ec2538b4b04521532008c0030036003c0888545003224ec10a8d19000a2e641b78ac113920b6c3d9800d17822b1c210892d193a00740f885ef091216f42db8b4b0e062ac42b282250ae6103c00f801b001e000c00c8545000a2e641b78ac113920b6c3d9800d17822b1c2108c9d127600742448b4b0e0615941128573125a17bc0f889f504da00441ac83710116233401b848f0099007e49a889f05f602c4027401d800e151400c800f0222006c00180111276085468c893d0992) (ReplayFast.packedGroup 4 0x76088840e802b04445084013801e1d6a008c6470011003600085a91275001e000893b000a24c42d48014800b151449d80010032044400180171a32134c5e08005000e2e640f4836f158e10842d4856b06e2003449a80151696004c50c8d2915821c0c0088565080e0fe405583d900ea0a1a008c00300321514000893b001e005c0888b35000a16a41b88013143200440068935002a2d2c2698bc1000e07a45638c4b14ca2e641b7842100962bcc4688285075e0202009c0030a8a0064007893b002e044400e801b000200442d4800d126a00545a584d31782001c0f48ac71896299417583ff17320dbc21080050e6a0a3c060803515821164381865906160c342b282a911a20f0443d801307fe099c2af80da80272cd45798285075e0eac2be88530bbe007c3264011801a24d417583ff06e2001c002892f024214d41338169080e00fc23580850156062c432828701c600bc26481190336065c4b08058801b00642a2893b0002006c0048003022216a41b8800717320dbc2698bc103d22b1c210800507ce0034070828f1432008c59b80131276006c000801d0012000c01183e7001a0384147823f03e2243c37085a9000a1cd41ff80150e5a14d4008892d07fa0d7c3cf8523155d004e376857d0c32004a011c001003600241f3800d01c2)) (q (ReplayFast.packedGroup 2 0xbc0048ab1002e07f2000c00f0f8e0eac00a802d0006008400c893b0002190400d4019803e2cdc5cc8ab100320f52017c043127500b6270893a805700642b24003800604442c740098002006c25b80088053000c376400b8032002a007c00f11a1009e00c836a804b003c53240238032188200fc54512b5) (ReplayFast.packedGroup 1 0x24f400084d31781000600680051692002c0138ac11302008c0038c490ea224d400880131a322b1c0128029003a00040038935000a2b044c0892d0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004800000000000000000100000000800001008a0000000a0000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004800000000000000000100000000800001008a0000000a0000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004800000000000000000100000000800001008a0000000a0000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 55, 85, 87, 91, 100, 123, 156, 231, 234, 250] 0x40004800000000000000000100000000800001008a0000000a0000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)
