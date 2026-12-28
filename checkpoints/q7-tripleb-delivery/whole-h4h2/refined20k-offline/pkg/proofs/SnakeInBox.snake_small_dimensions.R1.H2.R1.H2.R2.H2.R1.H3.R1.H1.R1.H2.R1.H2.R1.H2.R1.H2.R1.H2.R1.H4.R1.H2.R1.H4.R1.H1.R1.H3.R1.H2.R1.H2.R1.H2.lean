import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xee17c2c857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e434839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f47a8ed)) (.fork (leaf 0x17e2844f897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a228448889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235469855)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc1a833)) (.fork (leaf 0x10d1a7) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19623c45883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c658c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e821) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1a432863) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622b45288d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239c54869)) (.fork (leaf 0x14622c41803) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19231c62889)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x6d05a)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2ec598ab)) (.fork (leaf 0xce19431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742d855) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1a433847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae15c29847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3785f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a432849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x85)) (.fork (leaf 0x1be27c4d897) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1722dc4c839)) (.fork (leaf 0x10aa13) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0x108a0f) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x1d22c454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec59893)) (.fork (leaf 0xb614c2581b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227448821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742a84d) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678af)) (.fork (leaf 0x12223c46889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43a85d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc5a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13625c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2984b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744688b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822f45689d)) (.fork (leaf 0xea19431845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2c45682d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e22c456891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18628c41803) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xd619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2dc598a7)) (.fork (leaf 0xba16c2a81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x15a29416825)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x112a23)) (.fork (leaf 0x17a2744a88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822c457831)) (.fork (leaf 0xee17c2b817) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043f861) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a432829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5702e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc568ab) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x16a2cc52835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e2444788b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1da2f45682d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13623445883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e899) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc217c2d857) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4768e9)) (.fork (leaf 0x14224446889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae17c2c857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4b81f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642a849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219431825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b45282d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822c456891)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14624c41803) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b232463889)) (.fork (leaf 0x105169) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x79072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2644b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb215c2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722dc59897)) (.fork (leaf 0xba16c2a84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d416825)) (.fork (leaf 0x10e1a5) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae15c29817) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x87)) (.fork (leaf 0x13e26c4781f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842f851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3544a855)) (.fork (leaf 0x10c16f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe15c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722d459835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x10f18d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b43284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee15c1b817)) (.fork (leaf 0x16629c51883) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2b45288d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d638c6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12620c09803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16224447889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x15e2ac4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae17c2b853) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219c32829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f460881)) (.fork (leaf 0x1be2844f81f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722dc54839)) (.fork (leaf 0xbe15c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a895)) (.fork (leaf 0x10416f) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x20230440841)) (.fork (leaf 0x1d22a452889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744888d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1b432825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b23544c859)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622b44682d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431843) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x16e2cc53837)) (.fork (leaf 0xba16c2681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac678af)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde19c31847) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc33857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1be35c678c7)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a473869)) (.fork (leaf 0x20220430841) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10d1c7)) (.fork (leaf 0x1d21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6704e)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c32863) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437831) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17a2e45a835)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13623c45883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b45582d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a224446889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1bc33847) (leaf 0x129822))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021e43a869) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ce31c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce19c23827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1be2844f897) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a22c448889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba35469855)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642b819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be3446784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f891) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219431845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a232463889)) (.fork (leaf 0x102169) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x72064)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17a2ec5983b)) (.fork (leaf 0xce19431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744a815) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc31833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1722dc598a7)) (.fork (leaf 0xc21742d84d) (leaf 0x120890))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x14227c1081f)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1a433827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a432829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1021842f85d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1aa3144a855)) (.fork (leaf 0x10a16f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722d4598a5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10e18d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1942682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629451883) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762744d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2b45282d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11620c05803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c6786f)) (.fork (leaf 0x14224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678cb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae1642b817) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021f42e83d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32849) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f478881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822e45b899)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16625c49883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462855)) (.fork (leaf 0x10116f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622a452889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2981b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2344580d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2d45689d)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646a859)) (.fork (leaf 0xea1cc32835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1da2c45688d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13224444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61ac32863) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16e2cc53897)) (.fork (leaf 0xfa1742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19e27c4780f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2022043e879) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21e434865) (leaf 0x12b826))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x5b036)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f22e45a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744c895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437851) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc35867) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1942a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2b44682d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762d459893)) (.fork (leaf 0x1b21842c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19623445883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c64859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x102151) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc217c2d84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4768d1)) (.fork (leaf 0x16224446889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x106a0b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622bc568a9)) (.fork (leaf 0xee1642b847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x104a07) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19e324638c3)) (.fork (leaf 0xe21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16625449883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x105603262))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1722d41c835)) (.fork (leaf 0x1722a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762dc59893)) (.fork (leaf 0xbe1742d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e899) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822f45a89d)) (.fork (leaf 0xea1b432863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2f4588ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822c456831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63b47586b)) (.fork (leaf 0x18624c41803) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4781f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5989b)) (.fork (leaf 0xd619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfa1742d855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xda19416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1a433827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2844e81d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822c457891)) (.fork (leaf 0xee17c2b847) (leaf 0xb6565234))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23a473869)) (.fork (leaf 0x2022043f871) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf21a432849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5602c)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1021842e859) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c43786d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c27847)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2d459835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x10e1ed)) (.fork (leaf 0x13e2444788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba16c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1d432835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2b44682d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c5586b)) (.fork (leaf 0x11e23445883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742681d) (leaf 0xce595242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a224447889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x19631c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xee15c29847) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f22e45b899)) (.fork (leaf 0x1be17c2b84f) (leaf 0x123896))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba35462855)) (.fork (leaf 0x10616f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba15426845)) (.fork (leaf 0x1722c454889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe16c2581b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23746a89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1101b1)) (.fork (leaf 0xc21642b855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1762cc5583b)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1ba1742d84d) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10d18f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde19c31827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1de39c678c7)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c457831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1d239c64869)) (.fork (leaf 0x12622c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1111c7)) (.fork (leaf 0x1d21a432829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x6a054)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xe619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b45582b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a29451825) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1762d459833)) (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d632c5586b)) (.fork (leaf 0x15623c45883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1121cb)) (.fork (leaf 0xfa1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f89d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda1a432863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x134838))) (.fork (.fork (leaf 0xae15429843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xbe16c2b84f) (leaf 0x122894))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x16228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x110a1f)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021e43a859) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1f63cc758e3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xccc70f447d86663872239c3331c3511a61998e1885e30bc469a444985e234ca20fc2f11a6110761788d2e88370bc469642f585ea349a20bc2f51a49104617a8d22881f0bd4690440d85ea347a17cc2f91a11102e17c8d0688030be468243f585f2340a1f8c2f91a010f860058cf8879f0cb465343cd865a32921e5c32d19450f0e1968ca087770bec6424319863231d21dcc31918e50c9e1938c66865f0c9c63242f798ae0cbc17b8c48873b0cbc6224391962a246a1c7cb110ca1024e587809280b32c4c02c438588de2c82189c31316450da656286a110c10d9656e835d922e28121adc46508a90cfe1ea82d286731dbc400433786460e42038c07105a50cd67198e35064b24641928b1c866738540008e16836b06d458c432993e627d416a404186da01041ba42ff94c6283a17ecc7d18fe02463518091163d0be667e82e119fd0bd668d8d1d026f1dec58c813685e7342c5b48d0c82c734dc69c816285e334a41728d2a829333ac6748b61198103b60768cd48017002c6728cd505de002c195832d19ca052464b8ca71972002c19682fb19ca05246738ccd199e330465a8ca506663252177ccab16be32b20a4ccd5191a2d4c647400b866a05241968ca90656326c1948c8b063231ec17982f105ea0be417e82ef00163fc47f78c0a8017002c60c42ef85de309a17ec2fd18610be617c8c3e85eb0bd462742f185e2317a179c2ff18d90526196832b05f60c641938cbd197e32b46538c971932323c6438c7518ce0cdc17b82f3188e31246218c37029230d219bcc570e1e314a19ac32d06560bec6688cd319820cc465c8ca719320cce6428c7d169631fa198ccc119562d64656432f865e30cc16e8c34865f0bcc61b432d993a0b8c64f432b85f60ca464442fb86560cb417d82f705e6316462d8c53188e31246218c37028e30d2196c32718d10cae18c8c7686530ca419382ff18d50ca618c8c78864f31840018c62863331bc16f8c7085ff0bc417d8c5c85e30bd41788c4c85eb0be417a8c3c85f30bf417c8c2e85fb0bf417f8fef1fda302217fc00b182d0bf61778c2485f70bc417b8c4a85e30bd41788c3a85eb0be417a8c2c85f30be417d8fed1fd6301a17dc00b18290be61778c2285ef0bc41798c3885e30bd41788c2a85eb0bd417b8feb1fd2301217bc00b18250bd61778c2085e70bc461482f305ea3f9c7f28c0085eb002c60742f385de3072178c2f105e63fa47f38c0285e7002c60842f1983e0bbe5898c1a80172c3c606400980122ef400542ed80122eec00542eb80122ee400542e980122edc00542e780122eb4005400780122e340054005800a2d0400342e5800a2cfc00342e3800a2cf40034003800a2cec003400180022ce400142e180022cdc00142df80022cd400142dd80022ccc00142db962a2c4459642d796262c3c59542d596222c5459442d3961e2c4c59342c780162c3400442b780162c2c00442b1960a002a154cb0300150a86580800a850f2bac005427f9502002a13eca7d001509ee53d800a84f329e4005427793c6002a13ac933000d09ce498800684e324bc003426d925a001a134c92b000d093e4948006849b249c003424b924a001a11cc923000d089e4908006844323ec001421f91f2000a108c8f70005083647a8002841723cc001420991e2000a102c791000d080e3c4800684031e1400341df8eaa000a0e9c6c7000d07463628006839f1b0c00341cd8d82001a0e5c6bd000d06ee35c800683731adc00341b78d1a000a0d8c68b000506963438002833b1a0c00341998d02001a0cac67f000d064e33e8006830319ec003417f8cf2001a0bdc677000d05de33a800682e319cc003416f8ce2001a0a6c6410005052e31d8002829318e400141478c6e000a0a2c0070c6a00120a1c0070c6600120a0c0070c62001209fc0070c5e001209ec0070c5a001209dc0070c56001209cc0030c520002098c0030c4e0002095c0030c4a0002093c0030c460002091c0030c420002087c0030c3e0002086c0090c3a002a084c0090c36002a083c0090c2e002a082c6130011040e30880088203183c00440ff8c12002207ec601001103ee2ff800881f317f400440f78b3a0022079c59b001103c62cc800881df165c00440e989320022071c4970011038624a800881bf0cdc00240cb866a0012063c333000903061988004817f0cbc00240bd865a001205cc32b000902de1948004816b0c9c00240b385fa0002058c2fb000102be17c8000815b0bdc00040ab85ea0002054c2f300110286178800881370bb4004408f85d60022044c14d0009020e0a5800480ff0524002407d828e001203dc143000901e60a0800480ef04fc0024075827a0012039c109000101c6083800080df0414000406d82060002035c0ff000101a605c800480cf02d4002406581660012030c0b10009017e057800480bb02b4002405b8156001202ac0a90009012e03e8000808f01ec000404580ee0002021c073000901060378004807301b4002403780d20012019c067000900ae0328004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c623aac3bd08b11d4e22c8b9d08a51d46536866f14811bf65368b1c8dbb2c8c18885db09a1194e4da89b11661190e591830d0a1613522dcc25f04b111ee590846108f61172222c16105560a7a0abc57302ae14da1f0c7a30f520b521e6cafd0ca50eee1598298872f16e4592433196321de431b432d82c20a62195cb1914ca13ca17dc44513722c7a17cc39716390bd63dc87bb05a90bce16e864285e31ed43d682d481db10cc2178b2e80170bcc3a882f105ea0c6468c82f9079a0eec00582fb06560cb467c8ce919f632ac19880ed195a33ac36e8c7e81db321464c80ed195a33ac37e8c8e81db329c64a8ca5197633340768ce087770eec65a83e1029233221e6c3e102920f346668ce3001633ea3a8c1631a850bce6ab8d550ea20bcc6a347518632345420b84490817058c6a0431988161d441e58ce306320f34667475199ee0f2c66e8cd519ea33ac5b18ce887970c646658cc906620c9e17b8cb086330bdc1dd8cb685ef0f2c3a8875306320c9c3a582f68ea70bf464147518e4a324a3a5c74b18a219ac629474b963a1d2c629866918a11d2e58c8c5300ae31423a2ce07000e38223a1ce41000a390a396ce4f1ca20d2459047299e26123c78a45cd96463e1c2aa8f888b372c8c2cd8fb30b9a3ec22cdc59b16491c9e7e982ed1fa90f3e7ed80091fb90f361dd8cbb079e1c941958c9687770f3439382fd07751c9e64a8725991a029c64747239d023a5474b8e871d1239ec5d18e708e3f022c040471d85b61c5617182d68e230c6c1a783008e1b1dbc3ff46fb80020d0c37d470395e2294452146fb860e0c02311ca4917e6290a237c46f08ca188c37a45159ece14547b446ef8cfe1afa376c6cd0c92190a373c9770d2e1a3a372c7010de91b8e09b80a710e2094236fc67d0d8f1b2c36682d48d8b2c7c34e86cd1336082416a46c3963a2c6453684f30d86244c36046c38cde2542360c4f305a91afe49d84548d7b1a7416f89770d4a16b20cecb190ffa1ad40ce82da8d772c7c35b8bf7133d1ae60e581d10e591ade4cb8b1e8d6b2c6431b82010ff91ac61db83ad05ad1aae58c88e50ee618da351cb1911ca18dc2c4876d0d4e0b6a34cc5f50d321a7e03c869b813a0b5a34cc12d0c8d1a3676c8edb0c16272c58f468b919a0aa4281468983ba0612343cb25155e2fdc55b433f87a20cfa2e6c5cd164516d62da8b248d072c9456e89e7155d02e621080b9084d1a060b08549031119fe2368b208cfb1cbc0dd867b8e760b6a22bcb2101ae121c22b453b84be098413282d7075214ec59741e983ce07a4169467986ea010459184d909a2032c03e82d6816f02dc16b467788da0e1437b4675969a08ca339c261023208d229dc53b07560dd2338c1e9010119be49b893905a919b65918543094e134225ec50b0a1a0b5a25dc4bd09760b4a2a3c53d0a8e2cba0ddc72f03761caa32bc29905462e2c45d465193322c7a323c26104b101e6128825700f2190613182d68c7f294c591831106d918f63a48b308c77132c2118639938e273416d46378ff22c6231acb230a1a046c26a45998be21662319c07705ad18c640685e28c5f3ee42fc8fba8b373ec47d9859b158e2c7a316c9bd13760b6a2fbc8e10bed18ae2ed83f28c5324342e2862794262864598462593d627a416a46238d3a2c7a1cac395163918866b98d8884cf36fc1338dc08c3f1cf439f85e28c3b2f0c39a456d93422c7a0e7cad30ad907360e781cd0ddd186e5048bef141918663ba8a048c2f1bfc38786f28c271bfc38786f88c233e6c1748f9c8c1f2e0c14c453f859614fa305ced9086e3b6a304cf671ed2287c51082da8c0f2acc5f58ab88c072c8422b8ba708a518067558ec08bff3c841738f228bd33ef42f445b38b66172c59145fd96420f4c229420d9226083450545f791861b3c57d87a70b2222ea2cac5e30b290bae1758fc68bd30bac7e245a98b522c7a247c9e1091e2c7227cc7970eea13e22f1cad715a22cc22dcc5b9170216ba2ecc5d90e61177614d8b7f052d17665e087328ba72bdc56b88e3161117165038bfd1415170e3d38afb149116fe23f8b1c8b7b278433385888b5b1b2c347445588aa2c822d5c1eb0b6916a61fb8b9307f1169e40488008b47291c5ff8a448b3b20244068b308a1f3d9c2878f688b373ec42ee8fb28b3307ac2dd42eb9f820bac7e145978ef228122caca05049a28322bac6670ae91646428884f05a914ae4be852a8b1b2bd458445898e562f3c396457591c21b3c395456d95b62cc22adc84d10960b522a5cba908a914fe0fe82968a671e74526452b92f60b520dfc1bf163114a60f882988a231fe45ed87fa8a0b114c59045038de22f3c377450188ae2c8227ec4d51726135a1cccb1d06822e5c1ca434187322c72090c12116450cee1a0833b05a513e617088410eba1d5a27bcb2510822b1455844f5855a07c414e44f396321dd43fc44e9886a10c416b44e792aa2fbc4ac44d393de27c416a44cd963a24ec5318950899726cc26543df964211b422a83dd87ba0f7c16944cb936e0b6a264c77513e21d5a263cb1910062f5c3fe44bf8be212ce051825089632e1c43044ab8be216ba1ecc3db07b20b4a24cc957163909a658f899904d2267224bcb19144620021e2c3c9078a0b4a24acb21068a0d6a249c39f074a0b5a245cfe31fe50cce1998e208913) (ReplayFast.packedGroup 6 0x124404a40638922018a292c5fb0a49148e302852283c718140f142f785ee21c2197c2f719b20cbc3938cf087e30bdc1f8861119b5166e2e6859a90cf219c2cd486b8b9a21aa46cc86710d5235e7b28f7691a73d8c7bb48d19eca3dd2464cf631ee922de79e8f52915b3cf47a848ab9dfe122244dced71dd9226676a8eec912f3b5c77548959daa3baa449ceab1d8522467568ec0911b3a0c74c488b9d0a3a62444ce851d35221e20f8e6c8667379419948819bce0cca43ecdbd1ba121ee6dd8dd090f336f46e948779b22369243acd931b4d002e0058d8090e7002c6bf487199b20fc217bc87105ee32ca438ccaf198d0f3e7e583ce88933f241e744179f963f3a205cfc91f9d03160628d68873b03146b3400b818a002c6b54319873a353a062c8710816112420b80c50632345a438c39d1aa521b61ce8d50879f3f341e742eb9f7e0baa2cdcfaf0b3521ae7d6859a8f533eac3d448699f521ea22e6cf850b99219e7c185cc8e4b3e0439247299efe1c92376cf7b0dd91226788848888fb3c3c23e45ff9e1a17fc3948f1a8bff17fc794477d9cea1d0e19a8e5e883f38c420f441d9c5e1072208ce2d08211cb6714840e866b11a439687431c4e0cd471b47438e863912396c72d1ca50cce6fb833287eb37d41fa43c39be60f0a3a2cdef077111a643284690e8a37b43be8dfc8e8b1d1470548659bae218e6e188619b5a217e6cb87719b0e1d2e6b8841b9aba10360b18d4887e333bc19741638e4e058c20d840d1a1e33b41f8416382c634ea393ccd70c2332bc66142fd98860bf2245cc4105f90f3e24583cf0e4e3f621e7c3cf1fc1122e24586110e4e3f5a308c3cf1fbd17363088f990b9a3e3a308c6111f451c963928f970b9a3e32392c6111f411bb63768f950b9a3e2a376c6111f3d122624487291e3d12262ff8f2c88fb11f43948f1c88fb17fc795447388e61ca478c44738bfe3c9a20fc41f08e60cd471f44738e86393220fc72d1cb5107620e841f066a38f220fc7431c9510763968e588823104420e83351c7510763a18e4888231cb472b440f881e104419a8e3888231d0c723440f8e5a3952199c333081e1df4702440f8e8a384a1fac48907ea1df470143f58e8a38421e1c47d07861df470043c38e8a383a1dcc47307721df46ff43b98e8a38321cec39d083e03146898410873b058c69f432f865e107420783f51a210cbe0b18d3c85fb0f0c39282fd07720cbc1ce874a86033c141c28f02816f00041ba8041016e0c020b4c3e10cde0b5433186ec82170b840b4812f02151a4e155811f04651a3676c8edb0d1a1dc2347c2df0d261a3a386cb19100e1c3242ecb2107ae120c3a9485b85da2bc4583408185be021c0404755964211943aa4459891e1162388c0010e21216617084a3022a042a173c2e71d5e3ac44c089cf13c91b9e16f86e68ceb0b7c36586e68ce7098408c86750ce5215e16e86ec8d1300ec344485385be028c040467185be19c2323c1290c8d1636000830709420c02004c0090b19211624785fc907f0b7c2d645d38012174a41dca4f14b2291a17fc31f06360c8417f8b1c89930b8426446158ade002424286148c1b1bcc5e486f88a8b0a645bb829c89ab11ac17685450c1902fe59180bf019613520c4c18916ca062a41ac8ed001229d44ef8b0889fb13f459144f993e213e205dc2e301751ff63fe8b189007200c58c45b78b6e2c922d7c5af164920ce00388ee8fff1ffc58c480190022c621f9c3f3163d20c6000890290570ba4541482992a22c72413c2ed0c19117622e8b2088b7116c590482588b22c82364c2e30d91208e4cf8b1e9043266c58f477f826e2c543bf47fb80020c023fcc99d163d1a1600186848fef0b9c4f244e789ce2c723fac95b16391fce4a98b1c8fe3255458e44d189a22c8a3f7c2e102150fde1fb8b1e87f70fec58f449b85ce126a1fcc3f9163d1fb616f80808fd70b7401644d989b22c8a267c4cf16451fa626a8b2289af135c591414f85ca053a2cfc2e90b3d1d5e170875687270e4c58e47e785da2c1a1cdc39b16391f965598b248fc72adc59247e180122c223efcaaf16491e9655c8b248b632ad4592440195622c921e5c5b116490c9e16f868e85df002430a40c5880203146798ce90e8233aa062c7a50796335417783cb19aa1e940628327198e32bc1e1872505fa0ee4197874b073a31045a28c4285df330466282ef064d031665580c519591f760f2862d859a0a8a1aaced90c5a3b6a1a7c34f06aa0b4a3eccb2515be212434340d181aa034416940938122024a3ebcd6d101e35ba3e9c3bd09d20ff23e5c4a905a51f1e004861486732c6440383388f7b2c6426386b510160b6a3d9c9c113922cc23a5c74b18a90f2e1e58cdc8b37166c7db47a98b363ed23d2c3cb19bd0bf617e8c808e4b1c94648479f8392207c58c453b84c6098416b830d0a760dd237ec34506920cf437e8a408f2f029416c82508f2b1fec58c4793963a296c525827b09311e461188b6b04691e3e2bb8561165d1e367c88a671f251e2e08e808904651e2674383a71d111c7e16f83c90e3d1e1e6df88891b811e1676c89b91db51e0e40e81dd05b6001416b477d9bf60b446fc477b9b9a373c6df8dc11b662e246d5477193862cc23b4cb2108a62d5c22e476586ea2d0c1b84763963e13a43afcb1f077a11941fd41bd837a))) (q (ReplayFast.packedGroup 6 0x1c963c687248e531e3439448b794ce22da456ca67115911f6180847c89130c04780848895d7299c79c4ae994ce3cea369c6d30daa0b52573c1330fdd2b8e4608ab495b7061c01c818c82d7059c0b582d295ab1b343da82f295a705cc0ba82d2959f1edc3a84acb907a0b2c14f4ac98aa6061c01e803f0a052ade324864b0a862ada563c2671b992b0e09f865b0cf92afe23f8504957329fc24d8b2e956f05840c34ab591c21ec445d4ab393a21f9a558c97512ee0b5247ac03d057623d22d4cb1f077a13a42d44aaf9d0e18447444aab963a199c5388828954f0b444728256954b10e421f8b2e953f29945244a9d86860d1c1694a9796322c74536817b12d9151615685448b572c942f885aa951f056c1dd4a8b95f624b23a9c75316411d06675874119d12a2665586d119590bde58f8eb10c160bda542c0a70d5a17e412b4a8382da2a06165829e94ff0e841d18b2e87df0c4c1f780910ca129f601e8553032129ee58e87891d2929e63c48e9091af1e347b089fb11ae21ac3948a7785d621a42f48a6094eb033c156854494e72c841a28a6988da152e2a5850090e711fc1de84208017122c439800b1ab22712005c39d0015299e79789ed1e61122e68581211a190bf6245803f05f929867e883ce94bf058452dc5690a6d01263eb8d46806300c42a1811f030d00be024802f0fd523fe0e088fe945728ac5064a59864611fc2154a578e76064c37b4a53978e1bca521c73d0e7e2cc251bcb1f06261a84328456d979215b251ac271049e208232ec2db0cba19f2519cb1d163229b433382f103a5274e39c86a70e612576356883e8ecf11fc58e8a6d13351c3e39e88c70df11bfe58e8a6d0cce20a230bc6ff0e1e257430b475b85aa0bc43b3875a863b0c743fd447588ea274c58f4a2f806a1faa288c511163128b63b78794945709345024a2788fe1da2511cb19100e1db44014a1981060b5a509cea7130f3afc76889868bdf17bc2dd49938596264a508c80705b5281e40487fc93ff3d8446b897313f73dc47b9850f1eaa3d6a4f7c347068626b24f2c90510610ede1db836a8bab175c413454f8a9e0cbe2ea882685ef3ae47668ee282930bdc0a4832e93c70d1c1a189aa93c33a444ebce651cf50da63b088cb06d1272e51e8a37080127166b681c91add270e76c84431db51d6e194875a937f2c643b78a0d040a20024decf491eb526764ce8b189377102c224417796320cc43bc8176937335b440e8d6e936b36546ce49b18cce18da31cc11f04590d4e2e585ba83973b6431c8eda8373072c0dc87f8869b0d4c1a682d2935b07e40fd82d2935707b40f782d293432c743f88bed093114266b688151add141e28485068eb31d643ab499f8b622ffc3f2499d8ef22994198817782ee20024c3c89b10e222ac77d88ad08fa261a4cdcb1d091e199c3f8475b85aa1d6c3ab49999da23b9a0bdc13f027605ec0ce49979c460c4c712499382da0a5a4c5c0f1165d26265278a511661261e4648f3b12e626067a689799ebe3dc217dc2fb05ad25ce46c872905d621a420585e90891141e2838b2e910b221416d4971964220945cf845492db2c7432f8a6d0931257e4ed86b30cce1caa4aecbc70ded256e14b8b75053925662a1815692af1abc19349558aba14da4a9c6a111961bc24a8c7b70775251e46189468bbf177c591494d826e281209ac5f5026a1e5a237c96912ca2cc2066c46d0e7211ba064c0c9019a0b4a4a5c549007a0db24a4c25516da095a3d7c2d50f5e0bca45fc8bf128f1e6445d4943963e0c3c21883fa927705cc0ba833e8dcb1a5c372883e926b0984094825a8f5f1ebc3d582d4926705741694931814e0294395483385960a8a0e9c8290fe208e40ce41d183a2074c41943218ff61c4419088288947128c25082d2925f0b4c0f4892e8ce30f540648670925f044c0a887ee925b1ec45368a4092570dbc5c883729253098c04e8254924f0b9427449258d3a1ce437a49238f4e22ea490c5f10bf21f7a48fc1f90215246e16981e902151a3e352868e92332c7c591831109a2136403e8762920f071401d818884b709645aa825a8f97129c3e549039646047c2a983110dba2ebc2674901863e1fea47fc11b031923f601a88f091f70c243fd48f9825e1fba47bc4b9096e0b4a47ac553023e06145b9818691e707040e282d691e30c442a9836c91df12bc475c5c90b7519c605180870ce123a601d81c50315239e15d8113030d0d6636b832686af0d5c1ac82d290e33b9c774860b1d9a3abc75c48659e8a3d5a239cf351e1211ca431cedf1de5218675a8ece90bf3ad4764482f9d1a3a8a19ac3351ced1e0e7308e768e8b398473e472d8e8a1cb23becdc51bb11dc66e28dde8e97106c6d747439b3236ba393cd991b6910362068d8880a301446b2471d9a96359236fc0511abd11a66a58d5e881f0ee43be8e8e87730cd43a18e78866b0cd41dc840f08d238aa19ac3351cc50ee636283b910ca37c2362c6c510c6376a362c6b910c2371a35cc41b10be36c220dc41b0ee2366a20dc40d0e96362a10fc14302821ae433e86cb0dbe087c362440d82c6106c6ba416380a210346b0405187e2058c6a6402d801e003416e8051067600b2308c3b712c225ac1d6871c8c0b20540ec87828b5b25f434a82df10861abc2d645fb95d2247a2e6caff105d124657e8a56812b) (q (ReplayFast.packedGroup 6 0x288441c4bff8cbe202c3fe466b907a19aa5fdc54116452fd6130823280fb01f426c472b8d5e1caa5f9c6611739243e4878a0e81330b341284079813201e25f7c26504be2cba5f6c84110860b525f4c57f0a4e29225f2c5df0b921f8a2aac55516452efe12d82610d3d2dee5c48bbf12491d36052848308411d1e3a3874d0c11265e6f582bf1bd103164cb80c5168a358a062c0c51af52d166b68d6f1ab62dec6ac4ae79d3e2eb474e48399ece20e47b4457f8afe298c58e46d98556035c0b087dc813708b404d822e8b43177c2d087e2896b079c25a8ae684572df411546d785a20a8c0f241c7860e0db205dc6d70db20b52033c1c703862cba02ac2d70c8202340338b4500aa02ea5eeca4b17ba29025f0c465062201025efcd770fae2f625edcb21077a11fc5cf4bd99a8e1c746bb8d79138a35642344a0194023d525ebc0cf05660a6a307cb1905a2199c3fe429b8c1e0a6a5eac3850ff12f4e5908487069a180a5cfcb21067a2e7a5e8c2ab13560a6229ec53d12a9076608c81d903192f3e58c82f10c6d2f2e58c8667173920ce0f2883292472bec46f86cf12452f1e57d82f511be2f1636788ba977b3b8c77287851d8a217a5ddca6d0a652ee658c8a650a212ede3bc8a6514092ed601f82f2975b0f5c5904857824e215a5d5c66f0f352e9e2358b2e97470ab40678298973f119422e4b9d963223941984b9b819e29ca5c4c69d0e721bda5a6c233169a08d242bc3e110ad0fe658f83f9169a0fea43ecb250b9616da43cc87d10f236fc6e08db71b562e225ccc011002e0cfc18d847f08412e5e592840117d21e92574c6d70db20ca245bccd515120522456cb2107a22afa01ccb230fd206340c380390979122624488b68823122445643c3878610421cec39d1af5265e0628d7c916f2ba445b441f95d23d3a20ec41d132e107c7374b95883a39aa5b1c41d1cd111f677e847c965b03645b148178c162c7c0e5881b102e1a322bfca650afe2c6218ec01506392cae09c89f30cde0c4c418434f869e0b4c3e58b2c95c71b3c5714a6b855a033c0b688328edb11fc590406d94d61db2035c06d00d52b0e09e8ac2919f2304467815f0535266e23f899a92a31ec44a84b098cc22caa51ac9610d6225ac50948398a3e2c221dfc4a7077e0c24388456d83f603641ea88528a9f093c58f82710ada28d2238c4710a9d128625083d1063e1bea3d0c8390eba1e843ab471d90da1c725c9cadd0f492e3e06b8824971b03cc5974b8b907a10022aec55d0ade2da25c3c0db08a92e1606d89ac97033bec23e4b7f964a27d427b4b778cce18da5bac9ed13ce0f2a5b9cb1914ca1ad25b8c0530fd52db62ab882696d30abc1528b2e863b23dc18e4b67963223740e94b6381b60b4a5b0c64f06d92d7e4f38b248c972b54325836c96b719ec37b4ad58cc22b525acca2b05b52b3653f837492232c6458e89110dfd267e4cf8b249223244451947e7959a1f9a5abc90f133a0b6a2f7c1fd0bdd2d4e25684af05a52d4647588ef095a0b4a5a7c64505e52d2e06c87ec915722ac45646699cba3992118c3b1076a2cba02dc163081a18844e28d5880af015c3348b1880ab015402d823095d73b8c2ffcaeb1dee17fa5a2c06500d208c2033c05f00ce08c203cc02100320b3403c4b438dea2efc37b4a11901628421dace87076a3a221d8ce8907623a1a5a0c3611d0d218e7438ba31d1111ce43184728b6f2c941e58bab0b6d1fc633387f0967f2c7448b84cc831f063c5a3818c967b1eb453289eb14910d76531835c9677056c0af82d29673299459bc2f114812cd606382d680c308b40308232966736cc6e44a7b81b20d5a4c0cae913011c8e3918a7a900f07140c8476d91da0022320c2610c810e5658c88070eda200217ccb1d05f22e541ca4b2d86360efc47d479b8cca1e6c32482f296571e6c42b4b2986e22e3c1b74b0589a62c12584c51d05ae287c5844b279df63d7c23e8b1b95d23d324a6c94d0fdd2c5e34e82da962b109c5ca84248c67063456d863296270c3c16b4b11825e0942504ca0f17ae2822587c8c10d421bc2586c83d158a2aea585c003087a0b5a584c00305b52c1e15d822c86cb29c41b2406b80d6042a582cadd15752c0e7388e93160339743c14aff95be1f7a503cb1911b6281a29cc53912a92bf66b68d6f03b2077416b4af9814a108233dc7390cf50c2e1858374917f037c16b466b91c222fa02bc0570cd62c7257bc6d10de92bce59185410db92bbe591850b15db0c342674a67823e28de01a815f030d085610b821509a1284e17282da93ff2c7c5628a368f1b2c7c2b6882089172c8c3c689fe86031e341808a671d2e3aa47488a128633122c6ad8b191a8e271418c8d631aed261e3c6830114ce261a4b9c78d12e5219e3c6886691570c04455447394ce0c0423946ed8f1a1bb22ffc3010bfd21b6245886c8e5b265c3964411932e104220ec9970839221e4cb8886873b122c1ce42fd89160c62028c2fd09160142062c48b01890ee6245899705fa0ee219ac2fd0916265c19a474b89160bf43a546b989160bf435c440f85fa122c4cb840f1d451b7e17e848b0dbd1b1624582fd0d89103624582fd0819058e24582fd02c50fc624582fd07e1052624582fd0291106e24582fd083636d243bc00b10ed21d6005887491b31e3446c459b8f1a166a435c78d10d5) (ReplayFast.packedGroup 6 0x14b42938b1d02ae2c6455a81f310922ca429889e70ade103c08f857f18aa0e941d3839f0fd2134407c85df0bae29fc3d2800705722b5c56885f9192206440c6803f0de2273c4e889891662285c6494c958bae174464b85d10bae0e8464a8a7e992f0dd42318ba7192b2fbc15c8790992720344154c91811e020c34f4c8f89b22bec08f852d0a4e3234293852d18e132364f38add0f4a177c26846d38cde1b4a645c0f10a5a149c3f4811f164531561ba8475081e31541b847078e0e1c2c41447318c3a1cc2644cb1d13b6198c41444d98a5a1362643c917141d3216225836c99072c644708c818cc22f3a5aec45516ba117263fc48701ae141263ec4750de12b365d38acc910b220c442402d806a00b263dc47506d931e608a87ee98ef2b945db4c75806a0354016404f806a013a639c54f04d2266c23a845c98e3047c2e584d098df276c37f4c6d824a1fba068c0d10a09262e1c1896b12d91ebe24185fc8da70b543698665028e1eba4a5c7e9131603e626880f90fd1103e236894a87732a845738a89077220bc5b5840e94ef18bc4358a7698d72a845448d950d721dc4133407f8232063c03f823298d3033c5904c679632196c40e8c1698cb199c0dd81d298c72a8454486df0c422712630cb190cce29b43fe4c5f8ee20f0a62ec1370c6d313601e8c389877279c3ec4c39822a30262a981868113037c04482d697f7154c1b54bdf823e30225b5ce7110c639ca43acaa11b1e21d23bdcdb90ef52d565928afb13ce1f8a584c1f110f905663db81591631051e0a58147176a154c1b84ac7822a23e2550cd8303e63612530cdab1b6e2b1a45bcb250b920f1c1e547699642033c23684548b5f2c941e985f107e1136659281f110f9030e0618b25164207cc2f883d316460fc65928c390b5d077e26c8b6b0fd106de09b825a834b19043c840c394ca28ac0ef8c5d163e30ec5588975154206940618b3917f62b54584803f02c231345aa40c39642299451581df18ba2c7c61d8ab10f6a2a8437e82dd155a3e944b78ec5175a06dc3bc81371d5e06947778a091d12311c76d81f3044e3eec3378b1d1ce63974061845d0ed21414231846b070a330435b86a114c22a245738dab10da03146c18d8f10ea099c43d8d951b4236dc6e68881110e223430088950dfa29940a1813f0c123d5406b80d9052a0a4466a825b0e8201445ef8d8d1896378c1fa8b631cfe3a547548ebd1da23b9c5c08489119222dc5148f7907e225ca530ca89188e3b6c5738a091d12299451587791b5621b40628d831b1e21d4133887b1b2a36846db8dcd1102221c4468601112a3eec0a1813f0c123d546ea80d71bc233541fa874116c6014473f8bdf1d2a36347548c4b1d7a377476883c31dce39945c08e7b09123a444648ea71d723b3477185ff083e3d7c7b8886b05d629842f488690e4a3db47ad8f411e9122de5918a490f9601dc5fd89550ade2fba1f8cf711ebe3d0458d40c3951222dc0618cc107e1030e590846d018530ee62e8c47044e1e321bec37d06e92ca62f88c3a88b700ec1d28b28836f11fc22d8667163906966238227036e06944108c5d97b62c74538890d164211941de8a0917b62c74333849908b60d2422e493396363d7a0b2c1651265313e3398c4e98b71e0c62cc77d0e59315e15a847098ab00fc3784c5394fe0e6a03dc07b0112096a628c6650931313e32082d7011a08d2626c11f16452d561558186885310a45aa842a941308e41398a0884d736fc1358dc0989736541338d9d1665312616680d712b5311e12582751411116e247847f163a29c44868a0904e61fca061cb21090e030c22d410b822e042a622ca8919aa1d040b14c4395120fc2136cd9f1b66300a113c22704da282204cc0a5013131065b18e7e987f0b4c61ec0a3084130ee25283d306a530e65d985b487e31d041f84c379646176c2a1811f181a1f2c26b4bf18f721d5a505ca0b17e2283201bc2ab03e20cb2015c03700560dc261ac6f70dea2d0c01f82bf030d2e9e2318ba6942710f44e38a1295f317d457c4c339d0e1ac47444c31878637246ee4c2f9d0e30b651a8e88985701bc1284ba588422e942114c2993e6244c60e4c27859a30960f2829e98470aac591811f0d262b6c0c6806100fe2bb625e8aed05ad308608a84d0983f0fcc03283fa983720543ca4997963e1a8460d4133826621621e1c99707851cb64cb872c87eb265c1fa4881932e2202199c99706650ee64cb83b8866b265c19a440f932e103a5d7cb230bb6047c2678baf09a1307656f8bb698372c7c562865098330ef42108425090203b2509ca1305ad305e3d888e10ff90c5618a87fa982b29b41788a4c80ef1f2c2a0853680eb01dc03a818c9827037422a448b883e122c7a08f4898232c841e384650d7d2cde1658296809f035402787ea92bf035c368895e809729b459b4047808e012c210405d885601742104357867e0b4c1ab8900981f0aac4194981964a2b144b787e491233994740872311123aa44488ebd112a3b444558ee711922e044c089728e473a043914c0d823e0aac4d5808b045904e609c812b1632199c5e749b59b9a1dec3c389b49817172c2f683d303e216ea604c5db0459301e58c866711c21ad2602ce8712d63a22601c2671b91257e472895e904f171c41344e589ca3d52432cf6f1e822192600cf671ed2)))) (q (q (ReplayFast.packedGroup 6 0x8ec34985d10bae026a33bc4ff10b20d5a2afc37500820e7c32086930ba2175c04d437d986a11d41be845c85d300fc33b41478a5a149c638411b85c21dd42af8b2c81431a8407080fd014200fc174837518aa19dc466861e81d32c7458c86671086210433789e70a5a149c29785310afe00043fd832117da0bc419282ff0da62b543258571140a080c0a384750c22046c61a409b8a7a15bc04d80e88daf0a9c161829e8da71c2433d870b16e5195e50b8a1d166115c658e849917861fd22afca05064a1fea26cc96105b50e0601a87eb07020dc2207c60b1d5d06660cc896c86c719945da41db942e1fa20e1cf551eb621920a6c52d16122c92086c8690bd103f659080a101d32e9c1ba40a1964203cc05040e186da0dc40748b8c817f1a8407b80f306ea315423a82bf14fa06340c8864f12a502865d38b2f01c2117204dc56f14fd001e367800681131ebc590407b8bbe1342003c2ab000e1a8446084d9107a2b1457d811f0a5a149c29785311642315455a8b1913ce15cc58e8c91175a25dc4ba82f5117601ec0ed82d10cae036c5e381690eba02243d0407b9642230441e818d030e2b6c0cd8197006a0d8c22a8bc70526036412d807b125d022625881b680f70c54320400789b22bec08f809b0556001c293853101ee157c0c68b1911862ad2003c1e501361364003896f12ea25dc5fb8bad15f6047c293852f0a6202242eb85cb0ba20284461818d030e2b6c0a68c3b00f617e45aa407b963200d417a852d0a4e14bc2bf80bf020615bc082850508ba2c741b186d305c2011c3f4807b017a1a7a05fcb1903aa04344708c8e81430bd45908afb0a5a149c2978531156a195c58c80d90522036c4f385710d0e07545e381c3126a06442fc891b00760c5434f4089964214b4293852f0a62136c26a878b0466018411680fd012202fc461818d15b6028404482d703aa02f40818101085502fe293852f0a622ad462a8b19019602fa0edc8c311760a4c36b40478ff6011c169414d8ae2325c0ea40bf85ae23cc01d819081371364003897512ee0bd4296852f0a62213c04d80f30a7a157c58e86d31631026e26c800712ea164442781f312de25dc17a8b21175a047c29685270a5e14c404d82bf1186227c0c3818d15b600fc12185d70ba202fc29685270a5e15fc337814d163a055c2b787fd03b6075205fcbb5017e14b4293852f02ae2b5458c40bf8cc62c7204dc4d91092001c4ba8591109e07cc4bb82f516422eb457d811f017e103c29782dd0a4e192404d81691639103e15585270a5e14c40c3803f01362c743378663176902fe15585270a5a136c297840f09aa08cc11680fd0a76024405f847518aa1bc4065814b1931090e26d84d5046603f405f81030202090a317cae70c5e2242245c62f0915016e5508a8900b5235e31788d686032b9c3178300930f18bc4c349738c5e25ca417cae7105d224e57388928c032b9c30040519512014219aca8915420cd23a5ca8915421d2a35cca8915421ae236fca890dbd1b165448aa10d8910365448aa10819058e544816282932a240a446219542188220dcaa11512106a43bcaa110ed002e550800b1b22369a175c62f05d517a631785e893172b9c75348a19542363a24bcaa11b1908d65738ea883ab2c845d38b2f08f2117204dcb21081e15bc64a847f012231f422e400799162c844c584d9000e279c298852f0a4e136457d82bf023e230c0c681f31092213c42888a10136177c2eb85cb0ba208d458c889f15b614b42bf87a50bf2075426c811f15f6026c2e585270a5a32320eac1d5163a19bc52687e91926125c08181050486096409b89b0892f020c58e8b190a4e14bc2bf80bf0b06162c291852106ea2e9c04781db04b204dc24b498b89b2047c2938afb0a5a279c4c54c8f97de323c5974097812e02145a5498b8f361342290c0cb05ae148417189f91442287c4c582da99271fa464e803883ab15bc05f81d506ea2e9c647c08f03b6096409b880083ab29fc1cf808f03aa1a7a11ac9e70ae2066c0cb87a5017e17e412c409b8a5a149c26840079642136408f8c91191e136457d811f0a5a149c297853103e62ca400380910136177c3f482350bf2279c3d242358ba2175c1558235017e1204121803b06e2010c0c84c9195f614b429389e709a21e6e2ef85cb0801090e13186410112032c05e8371084610ac01a82430fde0cfa29dc3750082032c32040bf84be2e9c020853a8137001c04881f3023e0aac116400783e613644248b2901362144427866f0a5e103c57d811f0a5a149c2988c550fd2134407c80bf0bbe001c2ef8b2913ce15c456387a5192617e415c81c30592064449a803b0d3d001e58c87b11932328415c8007065219943cd8c9e800f0ae4003857f0f4a29342fc8c9b0de211d44e789d1008232440c68a4f0bc532862ef81f309b22124594852f15f6047c29685270a622e9c4f387a50bf201042e885d718aa324c59787ef024a11e41d4869f0522140264fcbb5030d32762718928993700fc3ed81869933149c29785310afe0414080807b0d3e279c020803b0086293423a81890fb61bc2649c5d70ba2324a64bc2b903860632649cb2f174e11e41b68035067e117204dc4d915f6047c29685270a5e2c740ab856f16322ad40f98c930122325426d822f045a026c07e82bd1599324e26c8afb0a5e) (q (ReplayFast.packedGroup 6 0x25bc4ba8977175a036c06c86d10a5a149c29785310ad215ac2b38357163a2c64170811505e22ac4337875d06c6192c15a82a7050a038422384630a0e21642f284db09f603ec215406b83ca0534023897512ee001c29685310afe026c58e806b01362c74298852d000e036406d814d008e19dc4f3897512ee2eb40d586a1019e1b440a3852f0afe1fec19280a10d0e2b4456b80f9029a279c0a38007019e06ac350804712ee25d4298852d01b2036c33b809b01421a1c5d6852f0ff60c9458e8ac50a4e15fc51f8a290cde055c165844482af2c643ba8ad715a22c7458c86670da218dc3ff85c505a2236c13f829f057e315455985e308de27643f940f98ae202fc58c82f1182a1bfc13d848f08ba11d408f85270a5e14c461a86d3148625844668c5480d72cb417081150fde2ac409b866300d62f3c168844481d323344638b3081432eb4297852d0ff60c9458e86d10a6215fc4208a9917da19bc17f8a050cc60c842b882730406123c33d845d08ea2bdc15f8acb01d1026e0a6804712de2eb40d586a1000e1b4429685270a5e14c423f871108ba2cb408a87ef04860b4414f846b057e0a9c092809b0bce076a023c1e5023e011c58e814d028e06ac56289e70d42001c06d80d9019e1b4429685270a5e14c42bf867702ae011c58e800701b614b4298857f014228f405f8b190cce03e419f87ef026e18dc168844481f3011c58e80070afe14c4296814d0356028405f8b190cce28f406780f9165a1fbc09b863705a211120abc99f0f4a210451d8a3d02ae1fbc48f8137163228ac5028a0d0cce244c3ff8bed040a192c33d8475186903e658e8b190cce28f451d86a1158a1b4429685270a5e14c42bf8321091e117423a8b1908ca30d463986d2817f0b2c22240a18a6214b400380d901b619dc0238b1d029a051c0d58ac513ce1a8436885270a5e15fc2008b7f108619bc0ab87ef123e049458c80bf0fd203e4050844b06ea010429085250b1e160c0828444814314c40a680070356011c562814713ce100429686a116fe055c48f87ef024a04dc36b8445163a2c64333814d03562b140a389e70802210c5bf866f0da214b4293852f0a6215fc1688105050214cc5e78795031a244c40a85710c22134407c837501fe02820abc843163a19bc298852d01b6033c36885270a5e15fc596833f00021fec16a83250cc615c4190848f08ba11d42328c350a9e055c165844482af2c6417886d2808f055c08a8007008e11120d8c83715be267a0abc0db0a5a2cb419f8710808f011c51e814d15e22bd451d8007028e06ac29685310a5e14f42938a5b0ade055c58c86d7036211fc4f386a1158a036c06786d10afe0b44140837d067e0ef422582e10fde192c09b8247024a092431b88010cb60bb44cf89bf140a2fb4192820906550df6168847f14b6055c06786d10e220df459687ef026e091c124880108420c9450285c504fe187a195c63b0f190bb65498ad10d420db4176803f05aa1c3c33a86130c2e232c4e7818d0f3e178a023c007029a051c0d5852d0a6214bc29e852714b615bc0ab8b190dae06c44f386a1158a036c36887a50bf2011c14f82bf056a10e419f87ef024a0caa21cc0070a62011c14f82bf029a279c0d58ac5028e1e942fc852d0a5e14f42938a5b0ade055c58c86d703621a843688711165a1fbc09281da865711fc62a809b09260dec21f809d0845076e23f8c5509260dec02e4047829a279c0d58ac5028e1e9456b8ad10bf210044218b7f000e14b4298852f0a7a149c52d856f02ae2c6436b81b108fe036c06786d10afe0b441408047067e0ef422587ef026e091c092832b0afe1e7417881db030d0cae31b866105da0b52023c007029a17e423f85310dae14bc29685270ade14f40d586a1158a036c3888047165a0dec3f78247162a0dd423a846506550bb61b681db8d422b141ba8493007e0dec387842308862a943fc878d05da273c1048b3103b61712195cba708821fe2023c0470842091c3f741b193ce2b1429685270a5e14c42bf8c8d15ba28ec4cf81b117da192c07c8ba68363000448a894d165906ae0f28007088a0b44155811f029a06ac1218b1d06560b2a0d5c14d13ce001c222810505a2149c296811f00f60aac06d80d9019e051c298857f0cee06c419f83bd089a112c3f7813703562c6421c80070a6214b40d8844b0a4e14bc36b855e88732c74333863717721e5451e8a3f15b606340ec87a501ee023c2c1823b0b26162c3498791012a148c2e885d701262cbc21c805f093614843f4475d8cc62adc179432b92ea25dc58c82f10cce0cac558866f156e2b52121c97512ee2eb429685270a5e14c42bf81570e222c6459682e10fde2ac409b8c80836306c43ae8243147a2c740038445020a0b4408f852d0a5e14c42bf86d705962c643338637026e1fbc5968321091e1174296811f0a4e11ac231894a84871d7458e81b10a6214b4003814d13ce111408282d10a4e047c15581470a5e15fc64686d70596090c299cb190f3a14cc3e78c608487047c56d818d01ee090c2e885d701f91d7600384450a4e14b429785310dae1d720d8c14d13ce001c22282d10a4e14b408f807b01ae1b440a3852f0a6228fc51d84010dae0b2c58c875d163a199c49c893706560b5434b81b10b7a1cd42c4845d0da611d423282688ebb047c3888b2d0fde) (ReplayFast.packedGroup 6 0xe1c210406581262c641558c2704ce079414f82d1151208dc591811f0aa6061c01f8ad5058604142bf80650b02162c0f18adb031e03dc0418e710cce2c947d28d4705fa031443a88a11982310c5ec84971b4621e46ea833319aa1d041be8d9f0ef637841fa841d1ab23bbc7aa8f791cba2d8c73f88890196078434b86751b5609b46ee83c31e82261a0f0cb1905e21b02065cd4705fa031443a88a11982310c5ec84971b4621e41998d9f0ef637841fa841d1cba2d8c7388e7f11123d547bc8c291e8236ac4c3826d13b902561de845c81072c647b38f690106287c28e81e0812707941558b21053e04142bf80650b02162c0f18e7104ce309c1688a89046e2c8c08f8b190cce3e945928d4705fa031443a88a11982310c5ec84971b4621e46ea833319aa1d041be8d9f0ef637841fa841d058635647778f551ef20d2449b89391cba154c0c78b6315b603dc73f8889025a0b7c34b86cb0cea36ac1368ddd07860254049847506e6032c7a0898681972c647b38f690106032c50f81e183c228a416b409585562c841de8471012a179c0ea409596420ef459084650bb603b422e837307fa123c0468931037628d404a8c18825b24dc58c866f0eea2f3a04ac3250fe501961558b2103ca0a7c11b8b23058604141c5829b01b20192049c57f0aa6063c07b85870b2602540498c350e722c64134812d04fe28b2541cc5d04a9261e7388e7f1d8a351c72e8e650e4639ec11a8893130e0c044c58a779d0e3a2458183ad12c2299c54145d58e5a271c5338a76846f0aac59081e5053e0b0c0828b1d0536036411b8b22887f3b34132ce9113163ae211bcb21067a0192049c5df158a08b40308092821303bc07b818c80cb047c590847f0afe154c5ed818f13a603dc2c385d50b2604242f382650ba2025403282370126112c00f843f08550dee1bd898a80cb047c2bf83730aa603cc1d08a7f0b0e2fbc2e88593046e0254049801f013a0192544c2ab164207941e985f10536036c06c890916452a0e53b872c94fb05dc4344a798556054c0c7494d833625324aecb1d062e0e7c1a0494d963a2d240e281970382257412e809d0926253416b4a7793621df2533cd6d1ade2bf4514c2e304fd28765a989fd8556299a4f2c035030d27867628ebf12f11a6e7a48ecd15d510ae2158427062e1a6a4eecddd078522fe215805d117d274e01d83a506e126c66608cd50e821d2a4bcced1113621c445589739702232458d8f5f1ee21ca453b495d963a098c3208493129b0c5c1a045b393da279c2d9492f925e2c9228bc9070afa1594591811f192e253415e891f0ba2179c1328517099d253608f8c970afa15940c685d50336065c132825a8a2f252428b85190d3524be30f8a43157a1e92491c1e50ba2099434945d5923e2e9c2ea47fb86361fea15cc2b9057a247a2f0c5e10b8216d248fc33d1599209e15e8826923707c41558b230b96047c2a984d1031a12bc256819b165a0a8a488c50713150dce1ba8b4706e524265a9835291e72c8c2e5811f0aa62d4c26848919a8e3b8c5de89c3087220bc57e878310fb1b143964869937e2d62432c9ed1646154c3f0485992f225ca425ca9d009d205628e851f05ad1fd65928b5310f91cae591811f0071152e2a58b2088ef2ffc58c440f9d763b345de840f1dc50bce05d82d50cc60bca0ffc1ff158d117e1e9846d019e117a160c2c108ee209a19ac3350f1220ba050cb19163a028433389db0e551f866388b228f7b279c57d8add16191ebe3c1882e8f4325842b8475d95ca2c645ab8bb68e4b07c45d1471188da0db2369c04716451ade5928ac517151406280860317a919de3378c8884df36fc1378dc08cd72bec33546758ab6257232ec4fb175212d232cc9350d3d192e002869e8c772b443d24617822e1fba309c64915611796743846f1d11163e326873b0c1915a648489e484bf099412f85688ad721244914569974e14ea2b3c84b0abf1dcc3ab41df83be2c8a29ec33916320b6c32d87bc8a6724344b087f28a63043c5d5452f849e1ada255c3d3095514b63b78a2114150df66ac837d1631001e0038b228a4f123c58e8b1905e2199c47285bd0d561a9c3378a3282ff05fc37a452593fa1ffa291c03b05ad148637f82390cf9141e7398b1d1cba1e244f044fb88ea11520cfc035145e067c0c544db922e31da1bec6df06f912d623a8500889b1c9453b40a181422c72174c37505d20dc2223c1e5150510f64e182d708733b6421e8eda86fb1884024805a86f739cc58e8e671cf629e21abc9dd0fc10cae4e9865c86433b6476d89c31616072a17fc69712b901961ba837b0926019421142ed8fde08ec11942a78cc62ed2142c91310610936126857084ff205440e82da8227044c25a4243857e230c03f420992260bc20edc67b1586196c0d5cbcd0e69065632c82f5169e0b52050c66f014105c608987ee82df19ec37a4157829a1bdc0b781810ff905360b881950ff9051e3378362825b30d4134867a800f001c590411b825a053a023c11f00f5001e0f28047000e14c4155829881f30ef424a40e1867e141205fc60d007e026a050cb1d1632199c4ed81bb1221026e63d86f480d72eb455f404783ca047c04d8b1d008e0534050806b152228f451d89e7175a1b44296852f0afe038400380be81c32c6408d8ab105561d72050c14d008e))) (q (q (ReplayFast.packedGroup 6 0x3f208ccb2108ca0dcc079845d08f2040c2478e5d1a8e0bf406288751142310c5ec84971b4621e45308881110e36ac4e28c450c4209b46f183f516c639c473f88890e8233541338eef1d8a3de40cd8b6502322db45f78949014e027420185750d620ff46ad8e89044a3a546ca8c6b046a1b141e188930e5a3994180419b9642119422e810308f20dcc079819b14f1141e75781a884a72df4129425f83ce04bc3cb41b387aa212c19f419f833e00d464241a9832e122c7b4872d0a3a1b140d48d5a834f20547b4414f96422c742be81e5029d04065928afb13ce1adc2bf81010bf2069c3d28b1d0bbe159419e81b304be133a248c09302a6141a245ce5d1cca3a044448723046a224c75e8ec51da2226c45587451eaa1e0c2488e931ed2262c510851f1d7221c41908ecd17023b8c24545078126246c59041979cba351c17e80c510ea22846608c4317b2125c6d1887914c222044438dab138a3114310826d1bc60fd45b18e711cfe222430082671d8a3de40d083c31cca1c8c73d82351d7a3b4444d88ab119229e476281c5032e0704494843d1dce2e0458d8f5f1ee21ca42cd82eb137617a43d486ed1eda3d6c7a485ff1dc63b3475c898b18663a420d0c9c51a8e1dc44d88a790342356a180c7450601066e23281c50336065c0e087d304b6083c5b68bee892339fc44486011cba3b14732862f1cf63b6476d8301139a3a1c73f88890c0239747628e650c5e39ec4e18c2d0601112e3108d9e857302744a441a79646154c59289e70fb217e449087a510a2213c2ef8ac10cde133c5458a4114960bd44898a0f140a288450b877f14aa12443c0414f963a11fc5a4833d12ba154c4e986411292053c04e81a70c8e0b5a0a7c11f0aa6325c58e847f16920cf44ae89d30c8215944a68949031e027415e82d7123e04a428c814e8367179c2fc89210f4a07cc2ef82b9046502e64a480b90c8106b61928a04835306cc0d681a90f622a7c5df8555120d024e0328d4705fa031443a88a11982310c5ec84971b4621e42bf8b190f62112c59081eb00ca024c57d85af1645112e5928afb13ce292452087d90d6e39742aa8dab14c2312c4408de3110e0fd45b18507126e24e42c884011646177c08f84cf01e2047c59083490aaa0aac0f2838d00c2097c29d8103020a11d42c383d507a2112c2ea458785562c841a4855516321ec4367850511c20a540c78c9b18c22e24302450798862f6424b8c4b1b2a2c841a48fa504ce3bbc7628f79163a39cc23f8bdb0f1239fc757888d1d2a180411a8ebd1da2226c28382ab03ca035c3168753115a16ca283cb1d0f1239cc72e8d591d8a33543a0837d0e861dc41e1850713163ae44388ecd170222442c345d596760a8a2d9c3d51675161e244848b8bfe122a049c0650afe024c58c87b116420f4c0f585f10b6629242aa8b230fc227f45a982df0ea21dd41f3c8e116ed024e59083d3163a11fc3a9809301b623ca1c6c1e50d250e2e3108742870f0ef41c1c4e90855032e76c8edb1386032a174c48301ae1d4a11bcc3b16490196155806502a60794165829e843f1bb40abc7a90bd101960328157043e2c847778d5900ca05640ab857f03ca31245e58dab1baa33046218bd9092e1d0466a837d04da37741e18d4705fa031443a88a11b4621e41998a611bc20fd420e8b9502be056c19f82671ef211fc1c1838d10c60e2c22e8429111614141f386d101b22cb475787fb0c022c8c5a98fa50e8233546608ec51a8e39742a98e6513a60dc43918179046a35b475e89b11da21df444d872d0e8a3a444c58eb910e23b345c08489091617fc2078ee307723b6c4e18d9501961a8439d82e8843f2c8c6a382fd018a21d44508cc118862f6424b8da310f23754199857f02b22c840f28c49179629846f083f5083a36ac3a08cd506fa09b46ee83c3172a39c473f88891dde2c646ac823704ce3d547628f791cba39943918e7b046a0e1c449898b1d7e3b4444d8871170212247a0858713ce2c6459081e51892199c0af815b067e056415588f305be036410f829d151a0b442798ace8b0f3e944c3848b1ece3da42ff851d1442147c50f840f14ce2abc4d88c5b105d16062f88908843f2c6433381e516420b7c06c856d053a1d4c04582d1091e13cc09681d3043e20a21e6c783185e20ba1c3cd4714ee3a4211bc1e50b5e2c8a0abc06502be2c840ad833f02b20794133857f02ae2c8458e806502be056c19f81e50be2024c4848b2282af2c947d28c491a8e0bf40628875114233046218bd9092e368c43c8dd5066633543a0837d1b3e1dec6f083f5083a2c8458e847f1ce6356458c8eef1d8a3de472e833d0f122f6c3a98b6308ba223475786d1165a39fc23a860100020c6c74a82351d7a3b4444d8b230aa6274c0ab88e51b5609b46ee83c30a0e262c75c88711d9a2e04244848b0bfe103c771882f1db23b6c21c85d50f05055e3a089e716323de40ab8dab0ef2307456f8b9d02ee28ac1c888690cc224745c483cd046d055e6a382fd018a21d44508cc118862f6424b8da310f20ccc1be8d9f0ef637841fa841d1ce62c743c4888d0c0239745b18e7f1d2a08d475e8ec51da2226c6ac826d1bba0f0c283898b1d7221c47668b810912122c2ff88911dc6365476c8edb13861a840ab80ca846f00fc1c740cb939a284a049c5f1164211fc06c80a30bfa) (ReplayFast.packedGroup 6 0x5ee0af815b067e0af459d408988fe2c6458e8667091e239404485bd0d4e074a023cb19029e2394590833f096e011c5968753091e266c23f817b163a1bfc33382390d4504166f083f481eb2c840cb8065033607b44f180f5020a13c4032410580ba1774082819f145e015c0d7802a833f07b44d5833f120103d659080d7029e177407a8a2e83372c8403282ab0532066c27880648337017427f8170832f154c591414f964204d624180d7067e1d4a044cb19126e24e4333855b0d560bfc337405d81b60cfc160405982060b0c5d3404781aa2c8425b8089165a24dc2df85fc806b01945908b23094209740cf814f164a01642bf803504ba01945d78eaf16422c8c250811f0a1e06a40cb8f41029e3e9402c8e5d1a8e0bf406288a110ea3de43d881590f762c646ad831911d215ec5b789c50af223d464b84971ce233046d18c4310f23bbc23486211b3e1dec440888703d236ac133826d1bc60fd45b18e7f1112180410381f3026a24a40d084bd0786133c73285d70ba21c8c73d8231033500d65208a4513da27d44f98ae9006a2c9442488df11760ac45918047133e0aac0ef84e309c2047c0cb8baf0afe07a405c88bd00ba054c58c8c830cc22b5443787fd0dd61b84374827d0ff21cdc13b81ce80bb2c8c4fe811f19361cac0d182f30b7e017201ac1df09c6065c59182ab006a27f44d58b3b051e12ca0cdc2350335081e591811f032e0d2419589ed0c6a134401a82d7040e24a20f4cb2510920c2a0cfc25d1642053c592805900ca2c8c250819f03d2019412e8059029e2c840cf8b230942065c191847f070215ec58c847f06462c8c250811f032e0c740f9813304660aac4f2431d85562b8c18e41e9963a24dc49c859106920aac4f6832905be2cec01acb23023e065c0c38c93006a07a20d4c4e509e2077a0cfcb230942047c0cb8b251092067c185863503be0b7449c84e109c62c744d5847f0352056c0b8438182be056c11943499646047c200879b008e1374267432b9646190c28589ed0f36133a18ec1e51646047c0cb8c93184627b43cd430b96462c9405c819f0652011c200414f84ba053c0324301865619ec30e42d988d6209a12ec553164503ce0218b3480c735dc24b405980ca17d40f28b2100b2057c0ad833f00c60b040478b2303be047c25084e109c6134459d82330bae028c429810308f208544a582c304b9023e2a98b2280c713c403240599642019416c808e805715fc06d8347070200d43f583710056016407980630b26161216cc4f100c9023e5918553023e1fa427184e109a2175c31a89fd094226ac0cb82ab053e2b6c0c781a3020a22fc0478479129502261e984b711ee2cb416f80890ea611fc29342c181b22cb415eca9d1201097e0ad813284670cfc61f41b3873e0c2a0d4c33d067e274c45f41a389420cfc4d58170833f27b426e8b970bbe133a0cbc4eb09be077a049c33b0125053e591849f0fc103c63028d6e81d70f6c61e409387b20c74169406580ca024c59289e701d603c457d8b23029e00f42a980d5032d066e4f081019d22262a07ecb25158a210c20040f180ca2c84067846d0a960d1c1a189e317a22cec54783d5020103ae58e80651642033c064c33d14d102a65928adf0ab61a1a049c0f101fa01942bf803d10ca024c03280d50cfe2c84067854a8127024c2aa814f15f62c841e9871108da0dac07980a902b60402054cb21068611b41e982c1007a0aec0c488e7153a03240fb8087104a03ac2f0810308f202a4597414f925a053c58c41978e222c820a7c8f5164504661d48bee81e3019458e811901e22c7208cc33d164103c659083d301e103f603280fd02be056c1ec810196421da454e867081fb01943928b2081e3289c59040d586922c8205cc84705fd024e5238be3149501960498065164212445928afb13ce1f64591811f0aa6040407882d9014a02e40d182530f2d02e612f8553023e2c8447481b3014a2c84241874d0ea602e406a81f303d21e6c05884d081e32c840328093092233046218eef1646047c2a981011cba351c17e80c511422f6424b8da3164a2bec4f387d914c21adc6d58c4b1bc60fd45b18d9504ce3e940d083c3029e054c0788f7919823bbc0498e5d09223e940328b2515f6279c3ec8dab0d6e36541338b2118862c8c7a08cd50e82047c5ec8497189606841e18d4705fa03144508da314c2378c1fa8b6310ea21e4440888702a6154c08089c5029e3d542ed879b1d5e07cc428884f0a2e19bc738819715163d9c6ad887d091503c626780f107aa0f441de8eaf01fa079c0f48a9d033d03f67bc8cc11cba36ac1338f4119aa1d046a382fd018a21d44508c4317b2125c6d1887914c2220444381530aa6047c4e28f550a2e39c40d440f19642019404984911646047c2a98fa5164a2bec4f387d90d6e04040f2811f0aa6133c7bc8d951982310c5ec84971e8227146a382671b56312c0d083c31cba0bf406288a11b4629846f183f516c639947408723046a21d443c8881110e2224449814f0e8233544f38afb1dde2c847aa85171ce239ec283811f0aa623a43a08cd504ce36546d58afb138a3bbc5908d471ef203c41a48343068e2a2c6ad80fd01461c7c22780b881fb0b4c362812f0e5a24a4581898b034e2782078cb2108ca154c08f8c9701e2046429d845d1ed208cc081851b057a)) (q (ReplayFast.packedGroup 6 0xf2e1e58afb16490f2e57d83d307962c8a042c08506a22c821d0c61312a502163628b20809b0b2c0f289350ae60134042869f05ae0e8c1d085f30bce2da403046c58d8a2c8c254847f015605b459685050a960cfc1b38b70810b15cc02682f90c820b5c029822f010a1f2a364c9130a311b162b98b2317221b020f3cadd0d0d042e0f3810a8d87230c5e246c182da14da357c5ff087e3b8a272ce650e463a042bc88891da208d444d84e48b3f0c9441845138a26167a355c9c500c503460688b20810307dc04043cb8b9612940f883ca8d471c2430646979666277233bc76b0eb113ae026869e890f13ac7b3404d809a0e9417c40d1890e03422d8c5b117fa100233acdc907e9195e4f68a408ca322d445c8a408c8f2c944248adf16a9190e74a82348b5f399c3918e7b046a16bc580831c8c7b150c31ac2ab0c6918e65f98b188c6b047c0c6461d965a01aa283ca67077103d658e8e730f1203d21e7c3c50a0d0bae17583ce8c1f17c41ec85ba8bfb20743ca45e9963a245c4ed8aaa83b704f40ed447d9dc611f229fcb2d0a7d178616584b887872c6447083c28bab05845eb45cf972a39fa0aec81f1001044e0ae81128783173c1e085988b8f1de4515444995ba321a205c40b089106a672e8101063a3a1c74481a90f0503ae2f880ea8b7f1a5c328414d9022204c59840d39632053406945bd953a13622dcce950af1141e23285068b67054c54045af8af625e2077cd951b3a1c9c07743af9da63b9a08ccbef075e0462078c0f11ad9164e6b6827f1add161e590847f0bf9065636a810f03291616093810f1905160600a800d181915ae461856a8afb2e6c590441d91021072199c3330839105e440888685d70bac20b440b85d6102a11ac235112515ee11a8ebe8af308d475e439d873a2282062c0c511410fd66f183f4892f35e424b409f813e2c8228ac1eb0b0106be0d78b2489bf137c7b3405980b22c72041c515010515d65f6875a89b3136459043fd87fa2c821d6c3ad1649097612e8b1c81f303e459041b183622c92298c1230a6115662ac8c9a8acb07ac5944563893e302a2abcc171631149e08788568a370b2c307451982622caa28bc1e514d5142e06a893c89c72334271431986322c820ffc4af03fd0b662ab82d88a0f2d74590440f8aaa2fa21c8c32507210bde20782f6805b057c01643db87b61cb2245cae5091513c62bf805716920782277c6571ed1027e04f8bd289db172c1e5404f868e013a1dbc03b076d05560a98c0e809f055402741a7834e3d9a275ca171ed113964558ee712e5138e4e887e689c3372462f44df9ed218243a38a170c790a6614c826c813f027c38f44dd8326183208cc1190c81076e09f81da89b30f1c1ad41398eea04e225ecb53079512e61558c24896f2c7448b867689673aec162886089233b4c1628eb8891726fc3ae44798d521b2222fc1e5189106ae33d81ab0cf911062e586388877232442c44038c421c9a1fec33d08ad0fc616681fd12b50f6e3a582670ef90f0e3308636875b2bc456087a486932c743378348875307f4624439795ca24544f48bb687031abc2ec4349963a245c637432b97b2125a18ece9313150c661e981d286172cec31642e98566056c62642c99cca03d214cc2991b91011e5928047172d04b658e8667025a280c55542c597b63aba064c0c916410b0654e8a2e857b19ec36386f681732c6447280b881a7196c39a402d81a600b20a8c151158d0ac65928afb0d6d0a663c38daa8347068c39642779ece3da4304851f0a3a1c5202cc90d00b2283a139c29b18722cb212ec90d0f41093659d8298832f04b40cb86c28473233437a42319982351c66a874100b5085e62480d703a607ec0fc88ad167631d419f41ff82a207fa10acb2503fa0fc2103c5ff083e235c7a08f4883d3107c7af41df88fe0cf422f41d385d22c820e7ce8712ca3a220d7cb53116d06a64b083ad0e5a299c0d1c38b0ef906865a986fa833f397458e8e730f121eba0cbc1971639066e7438e89180a13620cbc2f102ff244c555417b942a290a0acc17f0de1041e1928ba48207262c4318b0281eb39ec08040ef84ce372205cc7730271022621d8441165d019601e8c0880bb2c24592405984e60932023c9f30ab60bfc19440358aa628da015c065006a017457d8b25164217b41e9839709da13bc25c84b7005600d402e8065008d00ae0f585ab0bc2171c01585630af2022459781d508f20d1c119402b964217b40f584ef017213b459085ed07a61d340f584b70972057c5908b2d068e0164517810701de015c015405996420aac5968753054601642a540b991ee028c12a82170ad9022616485b8808f15fc044815f02a6011a044cb2115f62c941e985ed072e12dc25c8b2d0ea611e408181f10b6a171c2f088a511720aac5f1857f054603d4590875308fe2c74247857f068e28bc2a58057035e033435580b9011103d60238563058a2cba023cafb164a17b459083d3072e12e45f18046811319bc5b3405d80ca15fc0cb80f502b2057c0ad8153163205ec07a815302b6057c0ac80650afe066c590833f029e17b4023839700ba02243a9419b81ea056c590815f067e053c0a9815900ca15fc59280890ea613c402e417b8bea0794590814f067e13c402e895b0ea60b4423f8b1d0cce16f431b80a7026e09540bd82150ad9) (ReplayFast.packedGroup 6 0xb4c63c8167026e2c644f38a65149a29044008077000e1f3c3cb42a7963a1e84596800102d2164415381868dd71efc3758b2515f61ea416987bc8dd72c743e382e111f22c643758187007e2b5455887868fbf192401f81868fa72c944f386c48f8f036c19f875d16591efe2a98b2515f60a5414987b10f761ee458c8ab111f22cb418386d30b611ef60b387a111c22c623d4c30704a6001c03b47a198f2059c09b8b190e57199c395479786ce061a3c3c55315b62c9411b85b113ce01ec490830d0d6d1e06532880082230444636477f8d422bda3becd5b163233043a08c6284df35bc6b68dbf1b8209bc44e86048ee70c941918c1c8ee315243e5811f13c91dae72e84e487b32d4c16983d90ebb0c1c3fd44c7878e23aa242cb190cb6202c26341bf859e15bc24241bd963206f45a481be8eb707c453a47598f3a1d364f38a6514910d56531866f148d0bee0af8bd680070d5400182fa8e6f2c841a287688e6b2c841a885868e5b0b4c3e58c788e572c64536863684b30b4447282588e4b2c64532833887772cec1dd472394c6112237cc55f155d094e4f38a631481094612982508dcb2b743628be70fbd1ade34f8075177d13ce3a38426846717d411940df9632199c53884f28183030406f84ce8ba729bc2e946a592ee1b922e9c9df0ba51a4601f86f886970d2c47e42ef89020bba325cb2515621ada295cb250a561a0a193c6910d4a0c9a276c4ed1649116e1c2845c881b2c7c09d8141099625bc410439d8b9607c4349438f8c96116a17ec39d1ada031417e8d4716f235ba0e0c03f071d051e46081c0821f043c0a340ad816202b2146cb8305190bce17a82f28487230412143ab881a0eaa0cac127032917ae41e85ea816f043c05b408d811a2c7a094c12916310cbe461832e8e3f1b3c37545338a662c7238ac96f0f79160e2bf85828c0f2c943f18bf9080115463038b24821712a4085445988ea116217dc2fb1db10cae19585508e13119447e46e983fa1b5a370c7f116391b165c98b248d73007400c8afc8abf008c00f8afc80e3135c2af818c805302cc01480708d572c8c08f86aa874b00ec1d246ab8aa61b721f9ceb110bd0bb61f98b1e80e701cc615428d85020a3417643a5874a24aa354c4930ce51a9e3708b248cf30b2c5884673963a0d045a4839a8b6316c4592466d963e0c44315430386060c5214ec2bf11860a722f5cafb15c50c2659185db16460c242f5444d9eda3e9422644678f962562230c46708c2019a115c11f0bb608ac5ef42fb9db6270c17d464f963a242c3f9896106e9163633d82db0d521cca22dc2ab08b601520e0c8c3048607022afcadb14310fce18283f2896f2c643b9855f0f7e20021fbca7b01b2036c59687cb11f5014e24e835100a506d64d58444816f2c7453184b6815b0c2405680b6806706f401981b4811b023421a83f6863f0c7c2c640f3983e03cc1fd43cf879e2c82138cb2507a60852125c24b04e21fca325c1e5055619ca310c01700220f642f88420874f0e9c4b58b1c8a8f058436b8b2f0a8e255230cc60d0df21bcc048847507e513ae63f8b2082cf07940b3811711f10cae03187d706550ece4f58a650c310a661928917084903be14c80ee875713ac4ee42639dca17fa08cc26104c604641d583b305ad070648382d68253070409481bc8c3b2c8c2a18c211645185660f86788c270b4427745eb9646047c33642078af23b4477388951702122475c8b231d9a3b8c103433b85a60cec0b58b708aa321b458c8d5b1ac61aaa29acd9d14c236e44da44ef826e1de4128411b85ae190408d42f38cde0bca275cc4310da358c0318d9f08360a64042442789de3d9a1e5c9db0d5226ba043c0870dd10e4e58e839317420d021d1cb2510922bfa197c2bf023e061a17cc1ef0a890aee213848f105100c615d803085732cb44d68b36854b1544197421b95be1a9c43f40bf859a26b44ad4085988621b46b1806308d218840778d950d72099c62f40538a86297a026c04d06a22c82026c3cb164617ac026805313da129c25486b70c3a2c82029cb230ae61504360404d96421e9c23f85eb164a02fc428884f03e60f2c30989ed0fb2145c0428b230d9e230c5d88573059624d402685f915ae2b4430a83a30572183439e873f09d5013630989ed0c960f2c2f587a508fe2c9405f8851109e2c8c25484a70a2e230c3678535009a19bc596865d0ea60cfc16e80530fd6164432789130de22644418404d8c2614d44f6864b079617ac3d285df0fb20b2c23f80bf03e62c8c25484a70ae61b141d185e70be62cb40268833055e0a9410d8a7f0ada0be402987ca8c97184c5918bad08fe12a42538b2d0a0902fe30989ed0a2e2c8c3678bb10952129c3d385eb164a0f2c343847f15ae1f642fc88c3059605b42c780850ae622ec0f28b2d11aa12d449a83a300d62dec37285b10a0a2b0405f833f0cee00bc32582da8c272c8c2b985410d8113ae4c4866f14c629321d1c9350d8a13aa15cc64f16c20dc4235849307460ae205fcb25157a279c3378a63149a293c4c4892f139e276437980bf0c9e263430983708dd723844a346e9823e2c1a0f3cb2509a6079a2f5cb23094a15cc0b685410a6d01f603e84d0890b12142f587c68dc3164420046c5873e1b1236ac60111290e8e1d1811887970f2c59046c5862e0e6a309c3a70fed))))) (q (q (q (ReplayFast.packedGroup 6 0x47c558864b1dde100404280270bbe3d045ca8eaf00c2069c3b5406797b62c7a019ce7100ce2c9457d87411f4a3b1411b811f1562192c7778dab0802365404285df1e82099c5ca806110fa39fc0d3803280cf2c7c1de84e9062211941fc4033911216ba013c47f16322d4c4f683bd00d213a42fc85e70be610a434380b1062e0b4c16b806f037a118415285a908ba019c02f83790935007659080cf01ae335406d804701b22d4c2518f550f960a5414982910db60a2c03a801d0462009c6608c4310da0314005874100a20cac6d188791b3e1dec5928adf1b5609b41fa841d15a22b5c2fc8d471dde2bec7d28f791d8a39742a98b630156047c56d8187087a00fc03d8553164a2bec4f683bd17b60c442328471163a094c49c80d508ba0dd424085db0232192c01984f682330464349407b9d5e04a457188c1161e1a8458c8d5b0d2227444e2874b0e76137c7a0807b0c5d04a621e8c4310da0314028832b1b46367c3bd8dab04da0fd45b1800b10f210747d28f791d8a3654133869f0e86008462f81a71e821392055c55315f62c7c1de8bdb0622119458e825301aa010427483f8804f0a2c1488293052a011c59080d901b61f2c5a98075164a2bec4f6868716aa2c7c2ef8bdb0622154c58e8763004e094a034c47f070d00ce4c18b0e804f03545f0401d85160a441498295008e2c8406780d901b61f2c2518b5301ae335477780751982310c43680c500161d04028832b1b4621e45928afb1eaa27b436d856b0e3e36ac530877d04da0fd420e8027003a00cc21c8021164a2bec38f8b191d8a01a45928ad1003a00840d38afb0166238c46a88c31f4a3de4129862301aa15545288a4f13123d0472e861f039e27641868b63013611e444584930d6239c473f8e95046a2254455843b16362e047738ed10af23abc75882e7132a1002034cb1d08fe0c5c0b340338d0e2d5458f85df061e1d8a013cb21019e036c02380d916a62c9457d871f163202cc461856b05160a4414982950f9601d44f686db006604dc0378b2d004e0cfc05580b100d204a4311855517c2010458f84750d0e1a944618afb04a6188c3378a51149e2fc430f87d50c1904a600c8b1d08fe124c3394069964a2bec16b809d02521a1c2fc825700d21092094cb1f0ec613a45f285f9084900ce5928afb0e3e15ac12d81290afe00cc3204129964a15ac57d88c317ba170c06a855514a2293c0948be1163e1a1c30f860d0fb5059e58e833d0d5104a612d864080ff17e42d04075964a2bec03a856b0e3e24d458c40758046006c5928afb13da04a458c85eb14ca01fc0b386410bbe01d4323825a82532bec4f688ff0aaa103c3a681288553154c5d98581143902ce3d386c2804f02cc01382d280cb047c03241518f6229945204047808e054419e8b2082a30aa402380d505262c7459080d9068a2a7457d82530f622c640a842a99642011c149845109d9090e5bb8b1882cf15542a08a48808f011c58f829302ce2c942e485b682cf0a2c36d8293052a011c18a8b1d02ce2c8449b89390b22161458c8b1f08ca0c441de845d02a22cb447d83ff07f1059e0238b1f06220c5458e829505262c84232855317c20db401f85c502ce213c17985db00022cb4088876282cf0a2c1498295008e135c18a8b210486171458f831108ca2c7457d89e70aa60db401f83750db6161458c83bd02ce0a4c17a8001165a05420b3c8bb11aa059c59688fb14c60c943838a4d0ae21bcc30c827b0552259429145c585160a4c14a804716421b6c428858516320a2c14a8047062a2c8458f83bd10a211941888b1d13ce154c1ba8be102ce2cb447d832514c615c44b289690b8a2bec2a98b1f0f4e1b0c526891911aa294429145c591fe176c3b1458595f6090c55a45238bc62f9226bc0cf1641090e58f83110bb6230c1218553023e2b6c3b1447986ea11d423c409b8d22026a23cc371007e1d94379436f86221d7a1a0cb1f077a250a18ac04717b62c7a153c71f163109d62a080070a6d011e59080d901b602d402342118e7226dc23c4125874a0b5a05ac3d30a2901ee1338c5e80e311fc22e4047964a047c57d8b2101b2036c14a829305220a2c2a982a700e2135c1458293052a31a459080db01b201c41538553164a047c57d82910db601ec59288e10f62154c08f8afb05c231e447c81370e562c7423f8047023e23e4188831318f204dc17088e10f62154c592811f15f6279c5328585100204cc55886a70f1a08442e28275040a19ec3f7813711f2049458c87b111c21bf431b80570cce196c58e82db05c611fc34e8493186a0d0423a837306de02d4291404794ca161431b8ab100ae2574023811113ce15442fc89d30d3d01ee596833f0f8e00041838315163a24e411b85f70b222b6c03d8b5489af2c6447c8b2d067e1f1c0008307062a2c7449c82370b222d542fc8659032300ec403407b8bf21ada038c553164a047c2ef8ac500f6018426b830d060e1e2c03882d305ae1e9c63c88f9007604dc58c819111c207743c042a78aa62c9408f8afb1642036406d829505260a4436d828b0dd6154c6348b25023e2c8406c80db052a0a4c36d828b115222bc428884f054e228c45788a9023e2bec590875d067e31e40b381371632279c5328a4d0b0a20042ac85910f9e18340c7873904fe0f5c2b4475d964211fc2a9875d08ba) (q (ReplayFast.packedGroup 6 0x36406d846b01260d7c1cd83990ac215dc27f84f117de0962066cb1905e20b840918b2107661dd41f38a65064a28ac59181fd019a051c168895b01b2036c0d08b2c80970aac294403795620b74590801d12ee25d45d685f103fa012c0b082a516420d1401b84a5164500de36380370a9205840fe85f10b7614dc178810f078603dc0b442a5963a1cd41a880d9097616ec2a4895502d1012e5548aa312ee25d4152866f00962c640a985e0854b2c845588bad163a11fc3a980d905ba1454591416996421ba416c85c109720b3c0ea403782c2178458c401d92ee25d400e8ab105ba05a458e801d15620b745d68b2107f6036428a8b22803b2c845d682e107b22a6c5548aad154625dc4ba8bad006e2ab4551896f164600740aa82a6806f1e8c590803705f22c8a01bc03705490f6658e83fb067a036406d83d916450be60f882e1165a12b41a985f0854b2c843118b23054a2c8417086ef0ed2012c54e82f916310a960f8856307c2298c06a84fb080e17c43ba83ff06a62c6425682a4880f19dc3ab8a2b140a1f443ea87c30cf625144a085030d0a2c5a1ffc1370eea1ddc58c82cb097d0fee590847f0ea50f861f0825287f31dd41b2416582ca1cb20f5c1eb06a502164f689e701090fd64f7895a8207098458c40f581ea040c08043e793d62ce21f2cb2507a616d21adc013001a0f141ad431d82020c745b5878287c70c1c26843cb963e25bc4ff43c385561a021c8cb23002a0c1c47942ff909a0bfa045cb1f011618aa1c7c48f08b90e1e4d6813305a50df652986f686f31cf4463877e866315fc02b894f06610d6619e858686af39cc58e878911190cde18682d686632c7423f83368657120c1e88504862b1aec3fc83130da50c3e4288358840f2c646ac87d7040d0bb629a810485cf1cfc4ec8732849b0aac12642a582d62cda150c9b707950a561f38b1880ab00640108054852700cc591429186fa1d0a145c9ed0bf216942a840cd8a1603341c84287917a231459840b18bf202c213cc3e507c608b2136c88911162dac73f426194e22f2a12bc48d014a0c6c3104231988611a20e4c1c91009084660189dc82ff05fc58e42079ac6018a102cf6709862c8a0dbc511066206da100cb1911b6169a0e7c9491505071610082050c3506f616182cf165d06ce6db8dcc8323236c4768b3082cf35b46b78819103e2cc20a3ca6d048504a63b78a5d1026201208cc4bb078103be57d88af10a2213c03a40cd8bf624fa063c60b163d02c656f8098815700cc591408589562c9203dc033164501ce57d8b2480d311940d9838e80cf1a7410840478aaa0db2019c04700662c9425684af165a2c82019c03301b22c82019c033008e27b414a829305221b6c1458b2101b6033c06b87cb09462d4c57d8add00ce2eb44be897b12de0bd458f80690e460d7431185d304a624e403a82790eea155406a85910bb60b8458c8607165a1194188828705420bb41ba8c1f07f6290c04880c700e501a6019828b0db60a4414980471642036c06780d700d2019a039c147013501a658e896f17b62c7a033c7cb15f62d4c34188af109e214403a8b1d067a1f2c2518afb16a61a0c457884f10a201d47398b1d1982310c43680c5001633543a080510656368c43c89ed074629843728dab18960fd420e82671b2a1f4c2ef88a311523bbc56e8fa51eaa3de472e8b630f1239fc4468e95046a01a4066846500ce2c7c75783ad0f0a15e47a08897115610ec58d8b811dce124407a8e6518be1d0c118877d0e9a299452783570fb624bc30640698f962bec5a98683115e213c428807516a62bec4f683a3163a11fc22e833f0826105403940679ece30042628060806700cc06c8b208067011c01984ad095e2cb45904033803a22bc4598047164a3e9442788511642036c3e584a31eaa397403a801d107a36540678cc1188621b40628da11092035c66a874100a20cac5308dab18960fd45b18eef10ee099c43d841d1ef200cc45788a911663b14023829505220a2c58e8e7317b61e2473f8b1f1d5e223474a860100ce1d342aa807b0aaa21dc6d5826710f6033c6608c4310da03146d080d714c20fd420e8e73163a1e24446860116c639fc74a85791d8a3b4444d8033003a228c4598047052a0a4436d828b00d2081c77380f5170239942448c5f0e8608c42c78f41023e2c6c0c88277087501ee1be874318be399407a8207087a0c84392806e80cf21dc6d5887b019e3304621886d018a368406b8cd514c20fd420e8e73163a1e24446860116c639fc74a847f16321df43a18c5f1cca03d4033820680eb19bc129406f823e2b6a034cb1d08fe019e76c89c302ce02c4203840900e62cb2019c2910526011c00e88af0066212449a82611632096c09b806f14ca0f0c2c88001165a2c82019c047164a12b42578b2d1641009e08e8bf4803b0a54145801d0f4e1ec458c80270aa623fa013c01d0f622c643d382950aa6009c0e28634804f2c8406d804701b22d4c251801d0f4e035c0678cc1188621b4062800b19aa1d04028832b1b4621e41188d9f0ef61ec458c89c51a8e356c20d80ef07ea10743dd87b91eaa1f2c7bc89ed052a0a4c148828b006610f42518cc1188621b4062800b19aa1d04028832b1b4621e46cf877b163227146ad841b01de0fd420e8b53164a2bec7d28f550f963de476289ed00ce) (ReplayFast.packedGroup 6 0x3940b2831701821bc416e8423114a228c4ab81e680bf0a4c23f850480a70d44026829308fe114c13889e7009a0a4c58f835100d60f4c158404d82c20134155829a809b00140b081e50dae09c44f3805301ce150423f835101b6036423387cb1632299429c804d077e0ef41a781650222045409b805f026e0a04123824915b60e0c27480b280bf0a7c15a80ed00be179c23d8b2e80bf2f841c18add14162814192842d013a0492026c0050baa058406c80db0a820d443e58537163e001c189853908ce2c6453280dd03ca1b5c13889e700a6039c23f8307061a2cb40b28111022a04dc02685df158a0a340da404d809a11d45e489cf13a20e9422e82d707ae0f4c171878d0886017c222811506262c640b082d1050230e40c6803f06c21c3c044884302ba09fc3cf859482bb057440080570cce0bc451f859f072505763ca8a311005022658c87e5139605742f1405f92460aac1138ab900be0692026c0d9000a036c0f281610a820d443e58537163e001c1838165026e2cb408a811105c20c4c29c84671632299436b80e704e211fc02681ad0d42265c1e586bb175a25d4558845d05e219842358367174e1ffc044818b0bce077421541ad82c21b5c49184450556089c11d81d50f220f5c1f74125902a13f2059cadd035a10b2026cb1f12ee16fa002c0b30a8201340db83e7163e0d4429b8007041e0c3418382e3000a0794155829b01ba2cb45bd811108ea0492113c2af0bae1352107c1b7000a08bc2a0804d036e0f9c58f835107c22c6452d8a6504e2279c002847f01b6083c23a89cf13a211741e8833f135a2c643ce8617026e0804113848510d218c4400420f8a8201341f080b31632001406c80dd01b606dc1f38b1f06a214dc0038a6504e2083c026831b07a21bea107c2d3135a0b841078617022e04dc11385110cc22ac42228281051a08ec2ef83ef0f2108be14d82aa844f0b44222420f963e0e844ff41b7809a05cc49d81b7165a0c6c37d41b7927611fc1a8850481cf17cc167856f05dd02ce0028351019e11fc282893b055a0a6a002c351052600142a5402f873e0c341b8400588da0d44149847f000a24ec2824005836e1b3c1f38b1f08ea0cec2a0804d07c22c64470827106a20a4c035879902ea00bc4f38a650a6e296c1ec8afb0cd602cc003800503e6089c32080910f220d9c14180e70fd506de36783e7163e11d419d8541009a0f8458c88e104e20d44149806b13ce299429b8a5b0a720f6457d866b016615bc00381f3044e0244231846b060e15b45f782d30f22045c2ae85d1045d039e02b81b6809b129c2548b2d01ce15b41f38b1f15a6083c0268b19052e299423a83f907ce129c2548b2d01ce15b43e5835113da1294035802f052e0a740f28005034a0aaa1fcc3d908da0cee3678b7a853b0ac458f4297894e039c2b684a9165a0a5c5c1824c852f129c2548b2d01ce15b456985dc809b0b2c02685dc841f129c2548b2d06a2152a073c351094e12a4596854b03ca0d4425384a9165a11fc282820f0596039c1688475012209c41f38351094e12a4596806b12760aac58c8a65093a27b458f829b0d9e1e645bd853d15f6089c059420f81ce0d4423f84a709522cb4282847501222cb414e8503007e0d441ea893b067e0cec14b82a30fd62c64470879900ae299410781b6844f09a45438c47044e208a1f3c3bd08fe2e7a1f0c3510ae61b021eccb1911c21e6429e43c385a2238414b4271964a17c4138402f82ea00ba197c543065d0a9e1538063092e2d1411843a38ce22a721cdc48f10490e6655381ce8723100c6188266870f33543a086de86bf054c2f0435b8f6628421acc2f914c109ae6d582671b6619d20a3ce5d0b720ccc5578e7b0abe09ac732844b0d2d048643b812081f70bd417c887914c2051a028c0fb00a10cce74b857886573a5c2bd42359d2e08d2181ce950af509b65ca826c85ff2e5474042fd96c609b2005c2fd001503160628da085f303146d142f5818a002a02dc05b0e4d0bb602d874285b3016c6cf42a798861c72096cc4310d902be58c8a65025902b605780ac854b2cec1c34261963a2434266425993e20fe20dfc32b164106ce1ad8b2080ab007c02a419582460652049c093164906864bb82fe802300441c840b7824602da0b4c0cf1641048643c812082932ba43354147820a0cca090c2ed0665043e6d5826710f503de49c80f681ff051c58c40fb829221b207bc6630a4d038e6d5826703650336062800b1b4621e2049cafb13ce0e8a025c5df0b96154200ec01d154625dc0258ab10f76024c03a8b210aca2c8a049cb1d16420a4c1ac403796321eac01b404b803a2a8c4bb89750096024c17a8155163200dc1f387351639024e025801d12ea25dc17a80d50b0e2c740aa8036809702ac00e40379632238406f401d803a00dc1708b2102a6012c59680db0721007601b897712ea2c6400e809305e207f422282d101bd024e00e803705c22c844b78bad163a11fc39a835101b2036c596845d09760c6c1a8847f03fa06fc214860f01c603ec07f8546803b00dc00e8a9b15522ab4551896f12ee25d45d680cd0bda2c6417882e102462c842648b3d07ce04842aa80d501262c64532877505c209840a3866705a21ffc0fe895b01b2036c59688f706060aac344869881272c7423f832314b207c42c3845d01c6))) (q (q (ReplayFast.packedGroup 6 0x940f982ab00c2154c18884cf0f161a4c2c081f51ef23ac4660812d1b2a03140378dd5024214d4082835d0c023d047388b1d1b3a00ec59084651646154c18885db023e133c35582ab16322c7453681f30f3a14ec06a80290b460a7c3e7851a8077351c1548a3700762c6453682050ef2239433287b50c6d00ee6d58267189236cc6188cd505061d041768c5900463ae41f381a7009a00ec0ad8029030a03cc09241f7963a199c4f38a6d04b22b7448b89db06921fcc1c08a090cf507d60fa81f71641081642680ed0ab507d607c8b1e81db244c07641af85560cb2076c4d3008729c40764025963e07d40128b2503e22c8c590804181b2036c0d7402583ea2c8c01981f51d623654660806f025a031429a8b191baa0484082835d0c020ddc58f8b230bb6240c7aa83110aa6047c26786ab055227b40128f790b020aac58e8a6d1a8e3d047588d9519822c8477780d708ca33543a0805b02ba0a0c0218b1d0cce0aac08f89db08922cfc28e804103ca313a021cec50c160ef4181899906a20814026803b00520614021812486ef07d458f8b231642036406d837716a60f021bbcb1d163207d459081f71cba3de47588cc1025a3654062806f0a6a37540828d9d0fae356406b8cd50e821b7c1c882831dde04841ae86011e822c8c58f8e7106ee2c7458c81f5164207dc36885311ef23ac4660812d1b2a031403785351baa04146ce87d71ab2035c66a87410dbe0e441418eef02420d743008b1f1646176c738895f0346008c75c8903163a276c0368f411eaa09641fd85e907ce19bc578819b07010dde76282b50c1626642088b810802068c011837683ef2c7c23280db01b22c8c18885db0a820d143e586dd022e0f1430a40259646176c2a1811f061205841558581009a061c01287cb186e26ac268878b00c22c4a0facb1f079a2c9459183a103ee07d42de8b2087432c9458f83111642136423283c7068e022c1d043ff96420d1426c43fb84b214aa1e6cb1f163a2c641ff8a6d079a1ec457d86ab0cae035459084650a950f365918b1f0622176c08f8553099e176c2a98311164211941fd838d068614ea1e4caeb04c6270c1e6885e81172c7c1e4808a88032c643bc8a710cce239428843ff81f22c7a1fdc5db03ca160412643f99632197c2fe43ef912e2bac455834a87cf182c1c9406f825a01ba1f0cf5b07bf0c6c22643d9958a20dc56f81ac86770cec590434f9ef20d3a192cf4906490cee2368157019e152c06789e30a8901b656c806c8007234c1a782ef1ece3da4205851f00060432192c32513f60cea1ebce65056a0aec1a843779d723b345758f49064a27ec39483768797006435743bf9ef21ca21d0c5c909790e7e33480888007000c1b74393912e0ebc1a84051938a01421a7c8d3069d0d2e7a48333062e27ec177834a86ef04341bb4383821a102a1bbc40b0b360dc6469831b0a1e3d521b7caeb0e523d244fd43678d3627ea1b0cf49062d0d7672e82fc86a322ac5c088c912660d3e1778f710697102c19dc72902190cce20f88d0864b107c7b0431b9636234218bcb1b1ec10c367698ee886073b4444c42f79da23ba217ac2f510f10bbe7d288d885833e94435410d9f4a0432083c9a1020d0a3658a828c801b003416042d986de2c7a14ec29d164103762a680dc80b7018c02d419592720652031c2a705b101460288062855f180444b41258aa604920cdc4f30e92066a125c7f3049614ba0e1c67b013502ae055849482af2c8c0198154821f3d5476282f710be17fc7a48f5b13f61ca42cd840b02ae1bb47b681c31ece3da415784728017002c087421b910a086a16ec32304650aee762887100a63b4215acec511322254768860b1d5e0772158ca650b8d014e181805306550abe510851f06410a661a18298853b120c5c74299807a154c1838710851b0a3458e4297963a2b5c568846f13f21fca146c2990575041e2738499091e041a011ce671cf603d2010c023004230ca0a2c13b027a02ca00dc143028a02ca00cc019003630ca141ce5d03b9089e24f822684ff2c9456e89808493100c0ae4247863a3ae2102cf67040a069c2608c1e847f2cb42a5418d9b56063211ec33d0526161a101c91714c6283c101835c847702ac0aa422f889609aa113c3c70b9217ba107c101065503ce1e280f283bb39940ee420787460f7a0c6c44b031906260c4803d0d21079e32e86f483bb0bfc02f41d7860e09d2018cb2306220d2c01841d58fb6170a0dbc2931ba906d61768c591cba1ebc37c83b8835b1a1c00e8aba834736ac13381a283371d1c304874f084d06366d9815d84ce30c2092c31106ed0446733874481db2b7c2cb40e79646159459040e58e820bb206ec1d70a25030658e8a7118a102ce0cd8789163902263218053046901be15382071a8d017e2dc833300a72dac73d404d855601ba018c2d30f961872002cb2106a211fc02682930c0609c4026829306a22c7c035800513ce05842a0811f0cba014c0f2856505560a8c0c386cf007e017c1e883d5011202cc01880e502ca08ec3c840b3816601341498351000a15040f2816105560a8c02f83d507a208ec4fe816481671e4404886f1114a228c200408986a21504002804d0aca07940b0829305560a8c08f818715b6017c1ea83d1007e1b3c32e806b08fe177c349822d047608f411f86410122) (ReplayFast.packedGroup 6 0x2c6453687b1180e072c055802713ce17d40f98b1914da1ec414a813712522bec58c87b1109e21443378a6d149a15543a88b230cce155c45180bc804f2c8c73885cf163a0e7c7778b1914da1ec414a86670aae1b3c57d8ab5057e154c4f38b230e3e047c0f2850f1e8204dc01385df0bb601fc2e581ad0c0e3abc5008ec5050624a444a899911562e0446489331ee20b04175810d0e523de424e8161007201340ec8336804f079438f8b2300c2009c3448aec81572c8c58e8025000e2c6453687b1180e199c57d89e7006e02bc2fc85f10d0e21443a8866f015625d455882f3023e0aac55b40bd8d9e047c3e782ab02c218d40c38605007e1ce430640af963a001c01b89e716321ec457d8025017a25d44bb8ab105e61d4408f80ae817b2c6458e8007006e279c0128a6d0f62301c14a86670aae2bec05688510ea219bc05540af85562ada055cb1d16420d143678033114602ac32e892505b6243402c8499150e153a056c5d313ce04dc3678afb0f622c8455a871f0f36079415f8929023e154c1168091015a1d4418786bd0dc618141478634815b1c7c367856502c21a1c31a832f15a21e7c302803f050e273c5c44099963202bc04c407d80fa001c57d8b190f622c74536802513ce094c49b89390b2202b40f2831901632c6434380b1015f04dc3338636815b001c4708b1881073d547a089331646032c13b8aeb1ee23d247a08b231eaa09dc1f0407d96421b6202ac0d9167501160f681ef094227f4169402982ea036c2ee401f8d1a2baa003cdd51b2a33040378d9d1ab22c645908741000e007c3a08b191baa3654660806f1b3a35643eb83910dbe335422f401f9a8e08c402d845f19a9001e0148eaf198204b46ca80c500de14d46ea810502420d743008025000e011403e8cd516423bbc6ac87410dbe007c591811f055607942a98a3716322c743338b2114da027416f80d907aa0a6c4ad87530f6e0b4424780af0c6d007e1418b19163a29b47bc8f41164639c43eb8e5d003e3ae4084808311ca068405c866f00a9020e5918d950346079449187af07620ed401080190c820e342eb81bd0d3101f6590845e80ab2c64536879d18c21f3c2d140459646047c1558eef1642001c7bc8f41198204b46ca80c500de37540908535020a0d740148eaf0c02009458e8d9d1ab22c643a0826703ca117c66a81170dbe016c0228ec505060c0c4558e710b9e2c7458c86671eaa29b47bc8d950fae1e74200870d1cba068c0d48e65017a0aec2e585f11702009c499807d010501166a380ad1b56061473381250aa628dc7778ec5198204b46ca80c500de37540908535020a0d743008b191b3a2c8422f8cd50e82356436f805b05060c0c45581e504ce3d5415580251d723b341868b811266234c087811b08820e7405a804512b609046d58054823722ac5c0893311a60d441778f671ed2102c28f8a21021a0c841b7408391a6020a00fce711cba399473d8b190f3a2c7453681a9020223947438e890042006463083950c22203c00f811d0a1a046a084c50f10c20c345c0856302121e141f741099d8a0ad442f88ab04c60d2a05ecf551cca310415a82bb07ae22ac5c08f671ed224cc28f88d3155e020e3d7810e80ef069c1c9400796423bbc7a08b23198204b46ca80c500de37540908535020a0d740148eaf0c0200947388b1d1b3a356458c8a6d017a036406d80d70f9633543a086df02c20aac2a1811f00b6173c14180071eaa045c762826703ca12e436b856506060b4416788ab00ee058458c866701b2036c3e58a6d0a2204dc0b8816514f6075a03bcd470c7a01340568dab030a399c0928eb905763b345c0893300aa0d1403b827510be04242c1830704c6162c0b28f4903c604dc4fd8f5b0106090c51e83de82272c643b78c1a815b279c58c866714da02b402140078a86058406c80db0f96044c1528a7b0a6e0c1c00340bd83ca06ba056c91303e9027625082a480fb2c64333802100322abc61986410d6a027455340559cba39c458e8d5902ba2c62014c07d1eaa2c8c2ed8055198204b46ca80c500de37540908535020a0d740128d9d1ab22c645908eef036a035c06c80db19aa045c3a086df0c160ef405682ab023e0c4423285530d56133c0f2838d04560fac29d844f005210a402680bd189d07d658c877911ca06845e740ad9d8a2c6458e86671e822c8c5368f791ce236543eb879d08021c341c881a31cba06a42e7839f1cce0ad405a82bb07ae22ac5c08f671ed224cc28f88d3155e0bbc3d780ad081506d65908b230bb61604232854b13c60d0c126411793ce2c7412c8add040607dc3658348815b043475d83670e5101f659185db1205015601281e516460c442a085db164203e41de834508ca036406d87cb15e609d403e811715a60a241fb80550159039666080e481572c841de80aa835339c472e8e651cf6099c6d58b1d1b2a06a20c2c2671b56365466080e518b105761dc8509036904967388e7b03522c72045c1e518922c8202dc15d0492012402d403b9632319458e403196420ef414e4025806200940f98b23163e2c8402083a080632c8c58f8311004a00ec427885117d62c7458c8b2108ca022c35589ed00621ec43a840319646176c2328309006103ce3cc884f10a22fac45887510a620ca201dcb1f164211947778b230bb6240c7aa86ab023e)) (q (ReplayFast.packedGroup 6 0x2f6c01a8b1f1d5e017c04c800d0f0a001c3c48cc11a8e33540c2874104ce36ac7bc8d951cba0222052c03f16b502662c380d90169022644b8f551a8e3d045918d5916321d140808eb907260ebc7b38f690132287c28e850710c101a608f822b04f20fb44b8405d964212843a9803507aa0a9202bc1e50bb601a202ac00716321ec457d874d16420cf40068add13ce2c8c08f847f17b62c7c4b7804b047a0a4c0f282ab0d061d4c45684b5045a22c445183d5167602442ac86f0806f33041c3402194460cc41ca40139646176c481400d801a2c8c003800f964a2c841e9847f00ba12b42578b2d0ea50036007800d1baa1d0459080071b2a33040378d9d1ab22c640f280130fae015c0038cc1025a3654062806f001a375409080370a6a04141ab8e730b9e009c3a0800f002607942fa8b231642158c28783231ab2047c1558c4919aa1b7c02a8021169a09144394021963223947778ec51e822c7c7578283060622ac01089111d71015673985cf16321e743eb8b231642158c2878dd51dde3b147bc8f411b2a068c1bd8e670576014c5c0830309120c6c53282ef081604343948f71062e3d245ed81e51dde2c845918b1f1d5e3ae476684a115d63b6476d89c7139a14f4168895b00aa12e2010cb190f3a3de47a08b231d9a0c345c0831b14ca05dc19c82ef0396102c575832480272c8c590832308fe047c1558012801f2c644f3800d1baa1d0459080371ef2001c6ca8cc100de36746ac81e5001e1dcc01087d700ae33040038037001a04b46ca80c500de37540908535020a0d5c591807d1ce6173c05e405787221b7c6248cd4804f1e24321402183ca04b46ca80c500de37540908535020a0d5c590847f1ce62c8c6ce8d591632351c08f82ab189208c466a805b0b9e008401383d30be20e741228420804318043218eaf004200646274027963236540378d9d1ab208c402d812d018a14d40828e730b9e2c8423f8e5d12222f6c19e8e65056a015c58f400f9982003401b87411ef2001c0078b19164601f43eb8e73025a3654062806f0a6a375408282671b3a36ac6d98c310b9e0794090835716423b146ac8c4919aa1b7c0d1837b1cce014c044830305763de4013400f9ce633040968d95018a01bc29a8dd5020a099c6ce8dab1b6630c42e781e502420d5c0038b2108fe3bbc5918d47189233540c2837b1cce022400783d30be20d4c25684af165a1d4a04ccf4116463d545c089330912234c177840b021a1ca44fd8f490236031c575407d83ca2c8423f83d30be20d4c25684af165a1d4a02bceef16422c8c03e8eaf077a08ac1f6845c804f3d547778f411646067c5ed84b302362c7a007cf55025a03140378535020a36746d98c310b9e0aec762805306062e042448f411266234c5918d591632009c1778f671ed2102c28e8a1f021a299c394833513f63aec7a48ecd04c6046c1f9400d8132001c590847f0526029457d8b190f622c8459184a10ea60f541528b3b14ca1d34007800d0f9e015a052cb2316420c8c23f811f0556004a02bc0570aad026604c8cd515f61d045908037000e3654660826717b62c7c052823d046d029609680c500de14d417a8e5d082e39cc3c4888d164236746d5826b1b660a4462084e1047a02f204cc0071982365401b80b106462c8423f80a50bea2be45cc83d501ae0262058cafb164239cc591806f1b3a04b4062853505ea279c19e8e5d04ce02c43c48bdb082e223458f87d91b5609ac6d98c41017a30c40db84eb037e0f5404cc1e5013102f67778ec51ef23974488878917b639940298643163e3abc181807c81632c841e985f104ae07ac257833d01a101162a98044806f2c8c5908037164a172c1e985aa806f001c01b8bdb163d004e2508035054a004c11940ad95f603cc38f403796462c840568563006e001c01cc2ab007202be06c80db013902b60038b2108fe2c8c05685cb07a6166425684af165a14141c480eb069902b605780431b561d0466a8b211646001c66080371baa04b46ca80c500de14d4082812104ce3bbc7bc8d9d1b660a446188c5904da399c17f80891cba2f6c3a282b51d5e03d403e40439632199c4f38a6d03422e74104804280fb3d547628f4100fa2c8a01ccb2108fe0a6c0ad815f067e1d4a01bcb190cce279c536800705261ec457d80ef067a08dc2ab8295006e00e403580ac815f0c640578b2108bd02be4f38b1914da1ec457d80ef03ca238405840ab837628ca024c38b0092039203dc07b01330aac185401b8042006c533407f99aa1d041484007800e2c8c1388b2080fb0aec75c8ecd0235008e0118eb8804f3b1415d830306a10096243819b084e194c4e7807c800f001c013802516321ec446e899c804b279c012407d92c627543fb4025963a001c01381951632197c57d87b114da0094591807d0d9e23842ab82950e76319c0698477030204dc053860d023e0afc0c7807f10a2213c2c8866f12262a5a03fc039051e094203ecb1d000e009c0ca8b190f62009403e8851109e16443378099163a227c453891300fd02664898a9680fb2c74012800716322bec3d88a6d00f901fe0cc84dd12d901f601c81e50132238458c40398bf217c434340279632009c00387b102062c72013cd95198201bc6ce812d018a14d413582671b5636cc03e874119aa0a4427082f5083a0d7458e8025000e) (ReplayFast.packedGroup 6 0x330409682a705f2018c0828e7118823abc00d8b1d01122c7a092c1fd0d961b343688b2107a61d4c247847f024d03c6590835f164617c40fe8125067a0f4c2c380d901e104965918b1f0242299458e8667008600461e985f103d60044257812481e3154c4fe8908818f351c660812d054e0be403182f5020a107417e8c41003602f445588c901e20f6c06341398202256c16587fc826b2c744ed81268143299458e81390141047658e811d05a9049e58e866714ca04044ad82cb032d0496596807882432c8c2b18b20823b19bc0bf411b9982043e02a83da82130f2c4de410185a223844ad404794da24e41b180470b4503d6096805105f229846d5816300b608bc137867481e7232c2c740b19cba02c2069cb1d14da199c29086e0818f091c76682f7170224cc07280c70816034c7b683c9137903be59380e480d301a44de40ed824e04c407640eb9ee60efa072cf71077d038673382fe81a73de410f40d19ef20bba063cf7910cd031611a8302817b180418140b5846a2252031c0630ef502c618e832a815b0c7475d408d811a2c8202ec05d164100960128b208073189401c40a9826a2c82003c007164900360068b24813f07e412f4099883a0d7204bc66f1775025641b888306d1024e58e8a6d0cce276c485864f01aa1bfa048c343068e0ae2046c4a1047d022e59080d9036501ee1a38708808b17d459185530556047c02289fd00f6097c19f80a31696025c045821904521edc12a8aef0c65022e2fa804500f6028c5a58219073102264cc82f71db23b6c4e18ecd139a30bc0788eb907560b22007c553008a27f400740838c92254a007c25f001d01fe404880d06b501f64bb80fc80f7154c4fe809c80a30144037407983ca0aac126895b0536028c1ea87ed05a21edc10c81ce80ef0cf405784a10536017659d815f02b6036402e406d8ea6123c01d404f9642013c0a7406993862baa030c543093a297a02fcec50c16266202ecb2108fe038200dc12d054e0be4031877b020a07742dc801b0755012e6d58cc119aa018c025405b80c636ca029ca6515be0ac43bc899d00a629f2010c6b90abe008202bc6ad060101561af8d5880a720dc3bc88e50435012e6d9821080931b44367899280730b543378568804f19ec50d8026806b0c1c2538274805b1b2416a4029859600a2013c17b0cf5009658f82d9080a009200bcecd0105000e0018b23002e0d7a012c4650129008658f83bd0bb602341a082d6802f00cc0aa400f88fe128416e400792de1b12001c0071646000c002400d957a18ea001c0031646003c00340039646001c03e8007005a2c64003800d0006005c013879d16420cf4472802113ce299424284cb163223943bc8801173a1acc4b78ae1004a1f243e68915135e1c4c351402d97b62c7a013cb23023e0aac590847f0069005e00380271632005c3ce800d00062b8453289e70b8e1de41cb896f075a23940d0853d040218e4400806701520b542ad880d111e2bd42b384b716621f044e781cc804f2f6c58f402596321de447281a10c72200416a87c50acd005e660812d1b2a0314037853505ea397420b80070f1200340018b1913ce136c739888d0ef229941cb8f5516420cf47778f791e822c8c6ce8d591a8e047c155855300ae08c458f8eaf0f0a25bc30080931baa117c0828cd518821d0447281a10b72016c17889110916200475c82e30d1201da001ccc11b2a36ac133806f1b3a36cc00184e1004a30c40f28007036e37545918017164200346ca8cc100de36746d58db304ce000c61881e5000e06dc6ea84e11646356458c833d004e1f5c1c58037059a13ac01682ab0546056c19f4027800e2c8419e896f03ca36ac6ca8d59163233046a3811f0556154c1188069071601246b686b91372142466a84cb08ae1f7423a8179005e2bf40d2806100f202442ef828b0629005e58f85db0b0201ec00b809e804b330403f4003800e000c03e8b228007000c58f8bdb000d000e003804b00062c84591803880072c8458c8a6513ce3d540068785000e3654660806f1b3a04b4062853504d60bd420e826d1cba399417f80270096375402a87d71ef23d045918d591dde000c77789e7001a25bc56e83ad163229947aa8785000e3654660806f1b3a04b4062853504d60bd420e826d1cba399417f80270f12012c6ea80550f3a1f5c7bc8f411ab2245c012804b0115009601b866713b601b415081a3140e1d140808053004a0e4c1628eb88007244402988971156117c01b81a3033e3aec2598393075e11f47b389330a5a000a012c0250c11012e0258055000e2c845918b19067a0a4c0f282ab12460c8c3b684a10a961d4c231846b07aa2cec15180ad05860b3c3c78c5280972c8c57d8b1900aa1e7400389e714ca1d345ee8b210aaa035402e80071b2a33040378d9d025a031429a826b05ea10741368b1900aa1e7457d8e5d1cca0bfc0138a6513ce2f7406a874d0aaa00347778b2103aa2b747aa8b23023e230c7bc8f410f0a25bc343804b03e622c4079891100a60aac02b822d00c23abc0488eb90de20e4c23a83a5034d017602b8b1e80ab33046a380551baa2c8422f8cd5030a399c6ca806f1b3a04b4062853504d60bfc591811f0556001c17a841d04da009c02f847f006b2c8401a805d01b2027202fcdd51642117c1558eef16422c8c08f8007067a)))) (q (q (ReplayFast.packedGroup 6 0x2643a0804b050602f44558e711646397402289d71db6007a027cb1f0022005436586cd0da201545928ac50d421fe40228b1d0d9a1b2c590871918921c6c0fc811d009e1eb406f4055964a279c13f81f3026901167a0802f1eaa3b146ea8cc11a8e0a9c0968359020a39c472e8c4105f20bd404c8b1d16463bbc6d580110e823abc58f8cd5188a012c0a389d7017a22ac00f8ed9138627346008055018d00be58e86671642299402240159e822c8c7778b211baa33046a382a7025a0d6408280fb00222c943a08eaf163e01a44b78bad1d8a074c025826d002a0e144bf8e5d00c63b6c0ee8b1d1ce21b5433389d71156007c7aa80af013e053c046845903f60404130867c802b37546608d47054e04b407d8359020a1d040088b1f00d22eb40e9804b04da3d045918eef16421a8400a833d00d602bc0178f55164a2c7c4b78ec51d5e04fc0a181cb0c121b5445588c901a2102c08680e512662e044cc8e5d03b900be33d823900222c9458f806912de2c845918015067a01ac0578f5506f21e245d681d31d8a3d042a9867b06fa00fc72e802f14ce02ca00fc99917023abc58f8085126609941b88ecd01a22bac20589bd01d6043200acdd51982351c153812d01f60d64082874100222c9458f806912de2eb40e9804b04da25dc4ba82f11d8a3d045918eef158a29943508eaf163a39c41418667017a22ac72e89d7002a0b1c15b8af1119a138c3458075124a056437a81230eea0b6c0e080fd0caa1c2c2e6880501de20b200acb1d0cce074c7628eef16422c7c0088b25158a29943508eaf002a3b147578b1f015e0de47aa80a9003d00563a9848f01fa19ec06986f5002a0d0c18f81211eaa02a207ecb1d121a092a069c67b0cfa1bd41688101119e26b2054c43f010b00640a280be80d302147a08b231dde2c846ea8cc11a8e0a9c0968359020a03ec58f8011164a2b144f387411d5e02a44e7838513a2397417e80d7009607740348ec50f0a2b7413f82af03e6210445583490f120cf4031854b074a105420980af1eaa030c07e8e7313ae09941d78b8112660dc4068840b021a042407240699d5e2c7c0548e5d1baa33046a382a7025a0d6408287411642035c02581dd01f60bf44e883851e822c8c777801101a60cf403180bd0a960e941ea88ab015e3d5405f813b027e01a4739867b010a2c7c05483851642035c069833d0a96018c1e88b2d05c219bc59180af1eaa1e247a0855300222c944f386a105b6043c2c98b1f1642035c72e89d1118e02ca087c60d01361914189828505a901c61b0837101a2102c038810c821309dc21388db03b503f633383650c2606aa05fc1cb04ee26644648b8101a224cc05f40d79892035c4f7865c81a737546608d47054e04b41ac8105163e02a472e8e7118822c7407d82fd13a23d045918eef164236ac00887411d5e3114025814713ae03f432e80d513de0d0c08080d308b20f5412640fd9d5e02f44558b1f015e03647aa80690276072c4cc8b8112660dc4068840b021a0394075810904ed02a65908b1f00222c9456289e70d4209a43fc867b01523b1413f89a5135207cc62485d8815300445928b1f0d422b14134867b06fa397401f8125118e233415f8f411646154c59080a90f120cf403b802f1eaa299c10b80b2815337546608d47054e04b407d8359020a00445928b1f0d422b14134867b1cba0bf409288cd057e3d045918eef16421d0458e8e710cce02a46ea8cc11a8e0a9c0968359020a00445928b1f0d422b1472e8e7118822c7407d82fd024a231c46687f91e822c8c7778b211b561d0475780d901ae3114025814713ae01a405e89c91156179421f812081530a6c0ad815f067e1d4c24780a90e5e17640258101037207ec03440b39baa33046a382a7025a03ec1ac810505fa2c8c7778dab00221d047578b1f19aa012c0ee80bd1156007c7668265021e0442042cf411646154c7778b211baa33046a382a7025a0d6408280fb1b562c7c0088b25158a279c3a08a650d423abc09582df026203f42d6884315e23b14373899f064e029c2fc8ad11cba0bf40598b2103a60f4404240b399aa012c03481dd1ce639c405e8667067a2e64455805d0166273c0a7865d02ce3d5406d8b2d135a19e46ac83db0222091c7668121003e1cf446d8691031230e440c82810dc61e52059c269024a0af415f803f04e501a65928e5d01662c7c56286a11d5e31042dc80bd1156275c1328ecd05ee2e040908125029e3d54499837101a2102c08680e501d601a441c414f815e027c54e865c824b09a40b74121857e231c0908f55003f0bdc5c0893306e20344205810d01ca03ac243801f1379048605784a116760a6a078c19312ce1c3c2f140ef839218da05fc0e50705024659289e715ea2b5c3d240898bf21b8c50082cb11921ff4068881708162664077810c810b1a841668c4901ae1c1405f89ef119e079a038c0e501d6143c7aa89bc80c701c459040438e1a2f0419c401d963a153c48687f3011215c2008cb2103fa02141e9812500c617c40908b23042a00741c2809100e22c7c53285f107a6048410a8b1d0cce010c0084071867a01c2048c55303fa16cc0a981ff030614fc04881c6811303541c7401d963e2b1400e88cb14ca1a844a98b4304d21f6c33d875910b61dbc57a8a95004e2832031cb2101e209c4591401b9a8e) (q (ReplayFast.packedGroup 6 0x44532800d00122c8423283bd00462f6c58c8b1d0cce29940fe85f1005e2d44591400d964a00dc006898312ea0bc459c86fd011e1d4449c808b071e0b842ba82d316460c14478803906e9003601b8b25158a2c840048bdb163a2c6433386a114ca00345bf809116462b3c33787510aa62ce43da80010ad2244c418817f0f26263c24789d901d21d5400e86f10dea2cb401f867b022a044c0c54039807e14cc5ad403780fa2c92017c5f103fa2c841de808b01462d2c06a83eb0519008e5908347170d007e7a080708023279c1388b228013002458c835e801f39c40114009963e0044592800909f2003c00f8975175a2ac459086c708fe0cf422d8082803f2994004879d003e010c0088b25163e0254007802f070a00da017cb1f00220024465801f0ec22c94532879d00860b2c01784f90d42140c4cb864905aa082c2d187da806f2c8419e854b00c603641e8816b0596036c59689ad025e0a7c109825a805f2c9456286a10d96210c373899f09620794542401f801e0024008801f070a2c8419e802f175a11fc22e402f963e1a840088b25158a00243ce88cb09f2003c00f802f006e39cc0d88b21067a0e143c48e5d0e823abc6ea8cc1025a0ff466a805106b203ec082888d188216e401c86d10cb900e658f8eaf01e6072c1578b1f01e62c945628091003e3bbc4e889cf1196299435080390c921834387867b0c4e2c8c7a088ab16420e1419e854b01b23bbc59289e7074a053c7aa80bf1d8a2b744874039963e007c5908385067a152c06c80f303962c9456284f91dde0b54591803902862414304878d13663b144cc8b8109123d0418d80d1081604340728933029e3d5201ccb1f164a2b1427c80f3003e0e14350879d1196299433d82db163e183416a8b2100c60cf42a580db067e0f444d681cb1dde2c944f387db00ba291c591813304160e947aa840d1d8a26645c08f41091202fa01bcb21067a0e144f380f706aa19bc16a80390aaa244c33d85191062026c1ba89850da20dfc280402f80222c7c5928ac5036202440078009003e2c8419e8eef13a20e144e787891cba1e743eb874114ca3abc6ea8cc1025a16b436588431d8a03cc373899f00c60ff432e81cb014e17e45688b2307a2335406d8b2d0b3a01444d6835901f619e40828d5905fa00dc36a818d03ba26645c08489005e39cc4eb82651d9a2bac7a08070805f199c28d84ef0ffd007e59284f911961e7458f8ac513ce1a84281864d0c922ac40488269132e1fe409282db0d8e27044e4820b0e0620ec03f8b310322074200ec6a1003a047438b870b0de9007636588430d49005658f89d1070a273c5928ac509f22c7407b8ab10122199c3ce8a650d96210c07986e7133e0c9c05385f915a20b6c2ce854f003a243428d87f307a2126439080d5100a19745c284ee801f00243ce8a65001e0d7c021400f80222c7c5928ac5001213e458e80f715622c84465879d13ce2994350800f139e0e144e88015163e2c9456284f9163a03dc55880910cce1e7453282df0d96210c079899f064e2b4416d859d003a146c1e88b3b097100561aa80390fb61f3c33d851b0c1a1b440f2895a801f140c09287db0d960d52004cb1f00222c9456289e7001206c447281a112ea2c84178800f067a01ac59180af06be014a007cb1f00222c945628009036206844ba82f111ca1de45328b1d0cce040c07781531646154c31a4009964600240a085091dde2c846ea8cc11a8e0a9c0968359020a03ec00887411d5e0114025801f04da03840078e5d0222091c0ee8015163e0e1409e81410c123abc19e83a50cba032c05782af075e3d545c0848911920344205810d01ca3d044994015964a279c58f8015009e3b1200aceaf1cba091c0628ecd05ee00545c084891e8201c2007cdd51982351c153812d06b204143a08b1f00222c94004804500962c84284801f01c203ec1368b23027a05043048eef1d5e003c4b78ec51cba044412381dd018a3b3417b8b810912015419e806b015e3d5446480d1081604340728f411265003e6ea8cc11a8e0a9c0968359020a1d0458f86a100222c945628009008a012c5908509003e038407d826d0ede2c8c77789e714ca3abc3fc802f0f1216e40078add134e28141558076801f3abc76280bd00223b1419e8b2513fe04f40a086090aa62c7c7578e5d13a6044412380cb1d9a0ebc575847d09120ccc068840b021a03940f4800f1ea900be0088b2513ce2c7c0278045163a199c6a38dd5002200242848b231dde2c843a0804b003e39740174055964a2c7c72e896f1d8a050475780151e8201c2027c5ad04fe21041a4404588be2c82017cec51d5e33040968d47054e0be417a83591baa041404c8283017a39c409e81410c12275c0178a650bea02bc2508078805f3d541238ecd05ee00545c081e909120d3a00fccd51b56351c6ea811a802b39c41e48b1c80132c8c5908b1f00222c9456289e714ca1a8400a88ed15ea2b5c0048091106a1f8c2478975175a25dc58e884117da2ce43a98063029602bc23a80c30579005601780150da21b343658b231642035c32e833d13de049c22c83d5029e3d5400f402f802a1b44590802f067a22b402e82ab053500be00a86d1009e21740178f55003f3d047778b1f0022005436586cd0da201547628eaf198204b46a382a705f20bd41ac8dd5020a) (ReplayFast.packedGroup 6 0xd145918541163e279c2f580f71562009c578835f163e003c5928ac5002e13e407b8ab101221e74465800916420d143508a71008600840b980010a9619745ea801d0035008600b8a710f3a010c58f800f164a2b1427c80f7156202440048b21068a1a8459180210a960f0c32e801b17a9005601a800880032c9427c8b1f1562232c56286a10da22cb40928001002a0b5200dcc6104d201fa00bc0090cce2c8c58f8a71001e2c940b0863d13ce005c1ec88e50ef228f40774017963e2c8c59082ab023e00ac6ea8cc1025a351c15380cd05f200242a08161030e0d14007804d0c7a3bbc3a08eaf14e239c47628dab01c6099c0f286d919aa03d402d8099088e0a7c0d78c311ab20b4405780d91e820a0c3b880bd04ea22ac1838b41003e397409b89d7003603fc1fc8265170228f400b402b801205841a286a1118200cc32e8ac8804f03dc3ce866714e22c9456286a11196002401b85b10f4a025c08e82d503e6293c52889d9122614642f1861f140e012404d402181ee232c0048345164a2b1435086d101b6036409287cb002a00b413a401980120d1404580f901b60064004401f81b603644d6816480330c443e582748023002436c8b20801f039c004c0030011002e48b83b30cdd0026590800902ae2c642f58271164500260048b2108ca00c4004800b16462c8403d835f164209c456f801117b62c7453183bd08ca2c6408180b90cce1de400788e50f6a1e5400c809d01da171c0e2805703c1002e005835e80332c8416f80d907360472005c0090016232c58c879d14ca2c845ed8465077a2c7400780430cce2c8c188855304e213e400c85a30f9e146c00f89ef068604e4596815b0971007e5328b2117b62c743ce87cf0a36119431f817d0971006658e80d50cde0e3c1b986950a66070a005c0091632002c007cb2117b61b44232854b0eaa27bc24786cb0d9a049a005c00b00122c8c5ed8b211632003c58c81fd0752089c050811700820402007cb25163a245c2a983111642119453285e9016e024c33389db0b5a003406a893700f61fcc17083730aea0f3c1d3858c801b16b41a4400b9ab2002c660812d00de0d646ea8105164200245ed80990c163b140068eb10daa0ef42328eef1a8e0a743a0804b0506017c5c0848916460064010800f1d9a2bac00f40218e8233546a38d591b56330401083da80332c845ed8b1d163211941de829d0cce008c0fe85f1098e23bc5a884ad165a0b7c3aa8c110202123c0bf80aa801b1a84004800d005e2c9457a8af1005600644c1897515222c8c0048b19164211945ed83bd053a00e418882f100462c74333801114ca009c1b1804717f627bc027402796322c842328bdb077a00e458e8667002229942ba82d503c20b84168802708ca03640578a9d00b20294478402787ea115200cc02b001a00bc5928af115ea3754660812d00de0d640828b2100122f6c7388465077a0a746a387410096173c6ac800b01322c74008860b1d8a2c8c01389cf131e39744eb80b5007e0a146ea8cc1025a01bc1ac8105164200245ed8e71163211941de829d1a8e1d0402585cf001a00bc0158b23164a2bd45788027139e39744eb860b1d8a35640058099016a00fc1888553158a2c747778a6505e2011458c82f10012182c7628d5900163304096806f06b237540828099016a39744e78b25163a199c3a08cd51ce229946d58ad102ce3d041ed88ab0162017c5c0807115d63b3405687af003205142f281e504ee1cf446d8bcf16e602243984045933e07cc5f68ad5008e0d0c02280d9165a2cec08a82ab0fbd011658c8459020200ea01fc553164a2bc457a8ac5164200245ed8b1d163211941de866700223b147778a6501aa24e449b866f14721afc5f0857503c22fb43ba80af11b61f943ff8f411eaa2b442f1881b115602fc2f2820e804f2c94590800917b62c6423283bd0d4200445328039007e154c5908bdb163a00042b48913106205fc247875501b202bc5968b3b022a30d433d80270ede083201fc00916322c842328bdb077a1a8414e8b250072154c1888ac500462c74333801114ca0bc45238051163a2c6433386a1007e2c7458c866706c6011413d827d0a4a030201fc2d50eea1ffc13e80450c3e00fa028c99f03e62fb41b1804717f6013e12e804f01b21d54080848f0ece06ec0ce404f8686154c04e8a9d1676045461a867b004e1dbc30d403f807e1bda01cc311163a199c53280d5127224dc1c788f106e615d401c4045963a199c35085f915a2187c37a88c701d20b9c4ec80a70dc20a3423783e906d500ae006802f164a2bc457a8ac500122c8423283bd00462f6c58e8b190cce1a840088a6502560b7c098884312ee1f9441f868f0bf2029c591831118ae154c04e802b008a273c027828d020e10d42178431086603c41db8a3505ae0dcc5fd82e501ba27bc01f82db037a1c3c3718628809f0c445688af115ea2c743338a6501aa28941c788f106e600fc299870f08de2cc402789f7052d013e415814d10360b6a022c5530622029c2fc8b1d0cce2994022831115e22c743338a6501aa28e41c788f106e600fc29986f7057a187c3808128808b0a34083843714ae268c12782db076e249a017c009164211941de802317b62c7458c866714ca07f42f8802f16a22c8a006c009164211941de802317b62c7458c86670d42))) (q (q (ReplayFast.packedGroup 4 0x8c0e98753040e123c170800d0dfe02ec11086508023001c19d8b19163a29b459080cf07e207f417d8951151e0f7408086ef08da0e8c4228c130075001e0f28006801b2c64470803a800f00345928b2315f62c840678b1d00160cec58c895105660404003862d02c2094a003cb2108da033c58e800b06762c645368a730a962a2c003834715d20ba419f806c801b2c840678b23053219c41dd400b81aa19fc2a5400782922a2a002c00b000a001a005c00d164a2c645ed80010b5a2b7458e85e90026002a006c00916420d1404583ff01b60462003cb2104e22c8a002cb1f1642079458c800100122b74562896f0e2a279c0028009164215945914005800e1f9451e8005001a1b440d7400d90aa279c0008b1f0e2a2c6453280671646000456e8009068a079458c8161002206bc0308445002a007c168813703b621a2002c001163e25bc5628001001216b42f4800d016e28ec4208b0480032c8c00080051639003e004810b02da003a000cb23000200160048004801f00a400a82b88003000458c82cb03ca00240b68b211646000c2a0810b02ae00a414f82b9043a088c25383e28003000c000800916420d141de84650116008c0078b230a821f2c33682250db9003e004800116422c8c00c81608003000c0f2800f164a005c27c80091642) (ReplayFast.packedGroup 3 0x322006c57d0001001e5908005800207c40038b230b960012003c00d0f4e2c8c00080cf000e077c58e800b08da0f4c00681f10b962dd45318a4115f6008c3a983e50fea1064040400d8002077c1e9800108da0c643ad8b19163a199c59180cf03e213d4168800d0b12029c2f8808100462422006c48f0ea5001e00083d30e6d001600382ad05d20194043815f05320b4a001c2ad16760192000c00300022c84004800d068a2c8c002800e80032c840048345163e000459185db00490036002823a800f001c59080cf0191001e590800707a6001c590833b0022003459080cf14e500360678b1d0dde2c643d88a6d08da)) (q (ReplayFast.packedGroup 2 0x2002c00503ca033c2a24005800e0014590400780062c64004800d11ea2c8a001c00703ca0024590846d1646003c004803d00e6023c5af815101aa0db41838b21164a000400586710005003e0048b21019e11b4338854b06860932006cb250017003457d87a7000205a4007800b04a5003e0008b1d02d2) (ReplayFast.packedGroup 0 0x8005163215f40014005964200040028b210a2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900400100000000000a0000000040000000080200008a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900400100000000000a0000000040000000080200008a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900400100000000000a0000000040000000080200008a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 59, 77, 87, 122, 157, 159, 204, 218, 228, 231, 235] 0x8900400100000000000a0000000040000000080200008a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
