import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23646b8d5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x110619268))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2444788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdf5b724c)) (leaf 0x1141bd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x105145) (leaf 0xc2d7e23c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x5d03a)) (.fork (leaf 0x1b62744d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf8dea25a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xda1ac2682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb1d5c2b6)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe95cb252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x20220438841) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c244)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x131832)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d21a433829) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x17a2ec568ab)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16224446889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea394628a5)) (.fork (leaf 0x1021e43b869) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc9d8c240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x18620c21803)) (.fork (leaf 0x17a2844e81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xff5f725e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c6785f)) (.fork (leaf 0xde19c2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb9d6c236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf0dda256)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10ae0e264)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433865) (leaf 0x13583a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee35c5b897)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12781e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ea1d432835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc658523e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb5d64234)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2644b893) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xed5d3254)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d239c54869)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd55a3246)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e891) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1328b4)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c678c7)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16625449883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe6dc6250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x102a03) (leaf 0x13f84e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcdd94242)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4d897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10815f) (leaf 0x1025fd260)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61d439863) (leaf 0x13b846))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11d88a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x20238460881)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf4de2258)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2344580d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10d613424)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe05b924c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239471865)) (.fork (leaf 0xf21d42a835) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc4581300)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x73066)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfadee25c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1121dd)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11a804)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xeb5cf252)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c728c9)) (.fork (leaf 0x18622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x123816)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1422741081d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x105e04406)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61b43582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a22c448889) (leaf 0x1458da))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1288a0)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13466127c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcbd9031e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1005f93f0)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c436831) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbcd722e2)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023e478881)) (.fork (leaf 0x1422644b889) (leaf 0x14a864))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12c828)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2444688b) (leaf 0x142854))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xea1942a845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21a433849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da394568a5)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe2dbe37a)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc7d8830e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744d81d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12f82e)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb7d68236)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeedd63aa)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x124818)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x109e0c264)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xda1ac3284d) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe7dc8250)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce38c53867)) (.fork (leaf 0x2022043f841) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x122814)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13a2540e815)) (.fork (leaf 0x1be27c4d88f) (leaf 0x150870))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff260)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xc0d7a2f2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x87)) (.fork (leaf 0x17627c4e89b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12d8aa)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdd5b324a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10e615428)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 15 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdfdb824c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d432855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10c145) (leaf 0xc357f2fc)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x6a054)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12e82c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xda1942682d) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea5cd252)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd259d338)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105603262)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a432849) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe45c1380)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcad8e240)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1322240c809)) (.fork (leaf 0x13a2544681d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xffdf825e)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021c437831) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbbd702de)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023f478881)) (.fork (leaf 0x110197) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xba15426845)) (.fork (leaf 0x1c629c51883) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda19422825) (leaf 0x133836)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235464859)) (.fork (leaf 0xe21a433829) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x17a2ec4e89b)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144858))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3a472865)) (.fork (leaf 0x108175) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc758723e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4a81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfcdf225c)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb6d66234)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee5d5254)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd5da4346)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x153876))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10960b264)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b43582d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1a233c668cb)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16625c49883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe75c7250)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43d86d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xced96242)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x128649276))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbfd782ee)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x85)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xf5de4258)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2744888d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdcdb224a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x10de14426)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 26 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11f80e)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x79072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef3dc)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10a16d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4d62234)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2744a815) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a8a4)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c72869)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd45a1246)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x106e06262)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61ac3182b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba354668c5)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12e25449883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xe65c5250)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x121892)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbdd742e6)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023c470881)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf3de0258)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744688b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10ce12422)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1d21e434867) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c578a7)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224447889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe35bf37c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x120810)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf625e)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1de1bc35867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb8d6a236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12b8a6)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844f891) (leaf 0x154878))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10a60d264)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2644a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x129822)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043c861) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd0d9a244)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e27c4b81f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e00260)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x11e80c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x5602c)) (.fork (leaf 0x1762744d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf7de825a)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12689c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1348b8)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e2444788b) (leaf 0x144681286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12be50278))) (.fork (.fork (leaf 0x107145) (leaf 0xc357f23c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf95eb25a)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3746689d)) (.fork (leaf 0x1da1b43584d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe9dcc252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x20220430841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd1d9c336)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x151872))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1318b2)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432849) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2ec578ab)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe45c124e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43b859) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xca58d240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x108a0f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc78881)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf15db256)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21a433849) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x14227c4e89b)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x146685508))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12789e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ca38c52865)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x109147) (leaf 0xc6d8623e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfc5f13e0)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3384f) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb6565234)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeddd4254)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd5da4246)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4e821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x108e0a264)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21b43584d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c678c7)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13625c49883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe6dc638a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021f43d875) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xce595242)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2844f89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd3f8)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbf57723a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x5)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf55e3258)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23bc678af)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x10de14266)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21a433865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1da394718c5)) (.fork (leaf 0xfa1d432835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc4d82302)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x7506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x10616d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4561234)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12a824)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x123896)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x14227c1081f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106605262)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe5dc4250)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x121812)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021c434851) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e470881)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12c8a8)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2744688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xde19c27847)) (.fork (leaf 0x15a2a4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10ce12266)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21a433829) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3945a8a5)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16224447889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe35bf24e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc8589310)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfe5f525e)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb8569236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12b826)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x124898)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x109e0c416)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13a2644a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe7dc838e)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043e841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x122894)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1541a815)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1035ff3fc)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc157b2f4)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf75e725a)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19a2b44680d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b452825) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x134838)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d432835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc3d802fe)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x6b056)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x10f1dd)) (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeadce252)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd2d9e33a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04262)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61b435863) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615429813) (leaf 0x128820)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43a859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcb58f240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x15222414809)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xffdf83ee)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c436869) (leaf 0x125643274))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023f470881)) (.fork (leaf 0x13225c4a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf25dd256)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2444688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12581a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xda19426845)) (.fork (leaf 0x1c62cc51883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21c434867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe2dbe24e)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21dc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc758730c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a26c4681d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfcdf23e2)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee5d53a8)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a472869)) (.fork (leaf 0x15226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd65a5348)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10960b414)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728e3)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe75c738c)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021fc3b85f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcf597242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xba1540e815)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc05792f0)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7)) (.fork (leaf 0x13e2744d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12d82a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x10e615266)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 26 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c64859)) (.fork (leaf 0xd219c32829) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1be35c4f897)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe0dba372)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca38c628a5)) (.fork (leaf 0xea1942a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11f88e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfbdf025c)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21bc35867) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb5563234)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xecdd2254)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239c64869)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd4da2246)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xda19416825)) (.fork (leaf 0x14227c4e899) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x107607262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3946a8c5)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13625449883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x101153) (leaf 0xe65c5388)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcd593242)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x101dfc260)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11d80a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023c460881)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf45e1258)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613266)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d21a433849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1622bc568ab)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224446889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe3dc024e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da39462865)) (.fork (leaf 0x106a0b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x120890)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x1422744a81d) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfedf63ea)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb956b236)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf05d9256)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10a60d418)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1298a2)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043c841) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd159b244)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x103e003fe)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc32835) (leaf 0x13c848))) (.fork (.fork (leaf 0x102145) (leaf 0x11e88c)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x5b036)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf85e925a)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x114a27)) (.fork (leaf 0x11318d) (leaf 0x143856))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdedb624c)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b3))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 3 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x260c0b181670f0d106650285c888231d043fe440786a227a41a943f18cde19cc4cc43e59b1210446c543d58f5628243d441e79bba079c6ef43c7878e25ea1e6c6ad0d5607121e3c5c11426170a1e0c935127226621ddc7470f410ee63fe8986876f05ec0e9422197f608845fe43b58f4628d43d043b18e66249445443af93120d7c12e43ad8e161b6a1d5c6a313190e9e0f384a8874b0efc217439b83a60d6c3a087a886870af41a1415d8fea05743fd439582a60fea1c2c97f028e08421bcc6870d1a0d121b9c6030cc10dae4c3874b0fe90d8e3d28a330f510d7e43f888103890d6e3da87af03a50d6649d898c868b200c1a2432b86520cac0e04345900e074a1a1c2b503810d063348a1d0cc50cee4bf821113ae083219cc3270646070203ec07d01a90cde17e830303910cd66fe8e0c848f091c62f4333848e3172198c24718b50c961238c58860f091c62b41eb83d62dd217cc1eb16e50bd60f58b7085bf07ac5b742d583d62db20fec1fd16cd0b4e0fe8b6485a307f45b142cf83fa2d82158c1fd16bd08061008b48854f08045a342a584022d12151c20116850a861008b40853f002c59c429d84962b8a14dc24b15c10a661258ade852f092c56e429584462b02120c24115610a461208aae8487090c551425384862a82101ca9304a6080c542428184a62a0213ec97509f909ee4bb829084c725cc13e425f92e609ea09ec9730279010e4b9804284bb262449d874d1175096e3348a090ccd09662ff8666849f176c2ee8998848f314c0008c5484771f1c3e48998831f063c322422593060b8c01582ea8117153404589848427157c4c34201967a076459f41fd96b62d740aac6090c1625fc0aa898883db2d2c4e88b4c83d72da40ee8b6a81e32ca459389c915f9002e0058b231621002e12c80f104962b941248ad7048e2b1c1208ab703fa07b41008213044a07ac0058e0b1c12291a005c00b14a907ae0f58a62844b08945364213842629ea100c201151507b60f68a9a83fb08ec55440f184960924111824104862be457d8ae915c62b4c56a8acb15862ac4551824f040607f45418a8514fe29cc0788a70849f2a4c547824e84b3092c1248223161a2c3c57e825515ea2b8c56a8ac1157226e455d425595fa2b9c4e28ae884a7094c53781d514e1094e0fe8a72849f16d44bd424b95b2076c56d42498446091c56242238492092c111820303fa2a5454b8a8f15062a1453f8a7301de29c2125c243154909261208ab2848f091c121823b154d091e1208ab484872a740018a9e84832aac0eb8aac847707b41118a9883db08040f68a888403084c1008a78842708941098a6a844b089411d8e091c0e291211dc00b14a508960f58a60844707b41018a8683db08040f68a768403084c1008a688427084c1118e071c0a290a111c00b14a1084e0f58a5e840707b40fe8a7483db08040f68a66840308041018e051c062902101c00b149d08060f58a5c83fb07b453281fd040238046ff8a3c8403002c52541fd83d629620f6c1ed03fa380c7008a3e83fb002c52641ed94b607ae4bb8a56801725cc5244009801227fc00541e9801227f400541e7801227ec00541e3801227e400541df801227dc00540078012278c0054005800a26a400341dd800a269c00341db800a26940034003800a268c00340018002268400141d98002267c00141d78002267400141d58002266c00141d392f225d44ca41c992ee25cc4c941c592ea25e44c841c192e625dc4c741bf92be002a0dec95b001506de4ac800a836b254c00541a592a2002a0c9c94d00150646481800a83172404005418990de002a0c3c86d00150616434800a82f71d8c00341678ec2001a0b2c75f000d058e3ae800682c31d64003415f8eae001a0aec755000d056e3a9800682b31c6c00141578e32000a0a4c717001504a63098006822f184400341158c1a001a089c5e7000504462b98006821f15c4003410d8ada001a085c56b000d04262b48006820f159c00341058a6a000a081c52d00050406294800681ff149c00340fd8a4a001a07dc521000d03e628f800681ef146400340f589c6000a079c4e1000503c626f800281df137400140ed800e136c00240eb800e136400240e9800e135c00240e7800e135400240e5800e134c00240e3800e134400240e18006133c00040cd8006133400040cb8006132400040c78006131c00040c38006131400040c18012130c00540bf8012130400540b9894a002205bc4a1001102be2338008815b0a9c00240ab854a0012054c2a300090296150800481470a7c00240a1853a001204fc29b0009027614c800481370a5c0024099852a001204bc25f0001025612e80008127096c000409184b20002047c167000901d60b1800480e70584002407182be0012036c15d000901ae0ac800480d3055c0024067814a0012032c0a30009018e050800480c3027c002405f813a001202ec09b0009016e04c800480af025c0024055812a0012028c0730001013e0368004809301ac002403580d20012015c067000900a60328004804f018c002402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0xe342b044698cda14b203bc1d700f601da229c217026a136c26b441383ae13421cac4e3131909864bf814709810566000826b078609820abc15902ad0026004846883c724ec4c4893f12820e544bf419b88a6078c209830908d906664be8199139a066a2f4c715001223f4433896088fb26344fa847c82bb05744c345e78db62602053c1db014d0fee1fd89888bcb19144be434f869e26122eec0010e41176e46089888ba322fc4c445cd8ffa261a2e5c7f7130d17263ff89868b8f1f844c245c5800209822e1c7e3130914ae001852a8b831e444c145bf83b204aa1a6c34d13090d461a8898486ab0d544c243bd83be0ef21a9c353130916f60ee86148b77075c03b42e385c6260a016c1d500590b8617089828553001415445b987fa2622202c4051311100e2018988880310044c4416983ba05a22dbc1e308d9067e0cf897c8b6b06644be406f800601ba0cac19512f910be0cd897c833b06744be4257885e262a105c20b12fd0836106897e841308244bf4007800e095a107c20f12fd0bae175898285d30ba44c142e585ca260a2d6c64112f916ae321897c8b531e1c4c145a58c7a25f20f4c1e912b916763c689828b371fec4c345998fea261a2cbc00912c1164e48a898c8b03171c4bd457d8b9625ea2bbc5c112f515d62e4897a89f7170c4bd42a58b8a25ea14cc6db130101064748483115100fe020803f130613ec4be4243854a0a645988b3301e22c4458b8b01048615ce57380b515d10a6614c8b108ae334542528d16832f065c4be456f975619d45d6456d87960702272c1d50ed6144427242598cda09622b5c341022a19c40e94569809207222b3c98b13e210ba2a1c54315210a6614c8b1a8a7b14f46e945658a7a374229cc539157914d629a8acc809f260c01d804f05c913d610c82171306072413884f505d5158e0fa89d303f115864c28391072e260c2afc7330fcd156e6628305198d14c60eb83270a61155e5fd86c517f9155668a88091a2d02864c182e301420b922a8c339071a0e0a2a7c683038e074c00281c88a9b30e412a8c368a9730246058bfb17fa2fbc4f08be68a9333143db8cc685cf0b9c4c14545928224ec4c4828d0809117647d845d13110ffe4c1836385d626b417343118f520d8c200874f130d0a7e40288011331037606e89ad01b10a6e4bf8215041d0a56277878884ab1c3c4c0424b8aba1702124c6070cc1088e09d84b68403260c07c80ff0f0d07f61b08809130907b61ff898883d70754272413b827617ec4be40bb998a0c44663400b83da15140f581fd04822d64100829b052a002c111824904962ce459d8255053e2b9c59380bb15710a7e5608ad5053e2ba45948acb0b6225ea14fcae315a22b8457b8b0916222c7a14ac29515e20a7c0788b0485370a7c078829b16122c840058b3a8a8b05d45c141ed972e2e542a28b8503da2e1a2a2c24116aa0b4c17c82a782ea2e02120c2a70a8a0a64590824105362c2a2a2cb3705322c6c588429984822c1c58282550487080c576424184060a545794203853215142a482410486150c10145498a722afa2a2c535159d150e5468515151d15066228007188d14fe63f800519010aee646853f191a0aec647453f93061db4647442392f635142118d46888f111c6d388eb1b49111e4c184471b4a23b46d3444792fa36942238da68a7b373c2418dcc8a7737b40f48dee853b37d40048df685370a5457b829d0a6a09245694295853614ec29c82948a7714d456845399572022455d417596ee05d45bb89810c422de20bac97d16f205d44c54537930e31c43a78c72840f081c4bf45359592084c5654533997e334c66a8cc5198e32e44f98cb08a6301fc03b452f83a6076c0e4452d8bfe1992294c83b10722662293c001056609ac130431f863e1edc4c145259b12105c6c545238cc6045408081d28a4322b451788ae822325ec08581110b85045633081150cc5147e1908317039114764bf814b09810846108897e8a37019c03081f28a331c2c2e045178c7e25f2282c6211301120e49484831319140e4bd85c5021213f62e881d289eb260c10a82170436072418984d3132d13ce0e581cd0381138e49288731229138603981c889bf10cc21e899689bb1d343ff44db937607da26cc97d02de25f409a81ab0339135e10b813503f1135606c80df0de200f44be44898912086c0fa44d3930610cc18a82ea89a3073403b44cf842e072c09681f8899b103420781c8899710d421f899689931f143e581d2898f26143998829124a130a084c97b0b8a04242e044c5866e0b92261c7df1309130610b820e897f08640e444bd810e035225dcd89119a362a25cc815102e074a25bc1f3136a07da113cbfb044e2ff225ac68f0d1a2662259c9810d5512a63b781c48947260437884a2894f262422c842e894b204c40781d28947260430c85790e161b6a250c48f069d055e4c1879502ae1e3224fc7f9130d11a642d846889232ec45e3448597f608745fe447b90be261a23cc859104111de50385ca88e7261c49d874b08e31ffc50787f888df1f9c4c243b58e9a23e41da446b92fe1aa2234c71512c1119e6dc81e31b750ede08583b68427084c4bd446599ce33ea230cd5103be354a228cdd908a1079e0f38de288a3079c6f04407880e2612225c8c7118a2662211c865130d106620c85c682cf) (ReplayFast.packedGroup 6 0xcd60dc811f000d094e19a803f04a51cae6528cb88d172eac3458bac8e43362446f8d8a804f036401380d483672eac0d98bac8e3f25f40e4865d006e1ad2238c471130d07b64c481ed13d6100a38ec8070aa6166a38dcd6d1afd1c66040822b0ac51c5e5d5868317591c3e5e88bd88e0704e40f846c997f61b245fe44b99a2a12e468b410f88de043c26146fd8e4a177237dc7a514621e9a37ccbab0cf62eb237bcc610e6a318a377c93b093a26221d0cd39074234ea36dc40b0db5042e2e4810b0b311bb6289897a8dd72ca459386e5823a048c0e446e39a1a348203cc0790b751b86630827718c51b7e02c816c851f0a3c2e240fb8b4a03ec2d546dd83fa072236dc409132d115622a89888c2f185c30d81c48db32f645f7417b82f6173236bc51307691156204845508051b2e4bd885f0d951b364c3834503a61d042e446cb92f6157428985768d8b040428b46c38afa283c15246c192f6173c2a985808d7f1f043df89988d7b02c405981c084ef1cdc13b89848d771cac26046b99306110401e82e2841b082c4ea820c8d6f071435081ea8327064c4cc46b592fa16d44e7819e8d67084c2bb46b1824e04944cb46af92fa110409c86af02e6065a357c97d088204e4135869f032d1aa627681ea8d43189431181c48d3f05c40e0444b9332112c47088ac8d3b1c8c39e85dc8ce723cc33986628a471e843d2815b0a45187630f861d03891a6627781ea8d2f00c425e4695838213cc0b5468f84aa084c2bb414f829e16fa332c0b10cc905ae098816b0b7d1a3617289e705d1058e457816311511a1e43a887703891a1639385dc8d0300a401a80da8cff0704279812a8cfb232446581d28cf325f40d7803b033119de15b80b30ca515b61e4856c897b08e425e4675848a09344cb466f8e0a1b9c2f3466784d217120b6c031016605b40164665847201ec06a465f829a16fa0cac97d088a04e40ca89d9032d19760d581af0391196e043834e8cb301ec209465592fa08e409881968ca700cc0bc802c87430e8441f89848ca30b2416581c08c9b280401f839f1052035404389848c9721ec43e81c48be721ec2f7c7470bb90e7e2f7882f073e26122f7c835130517b621c82af04ad17ae08e808301b10c1e1838d0a8ac333bc685454f99de34122a6cccb19bd150e14b8cb48a83328465a453f994232ea29bc5410a6d14f66008c168a77300460e453985aa2faa29acbd517d514be5ea8bf085630ac45e3417582ea2e8a27fcb8b174512c60ba8b9c88cf2e2c5ce4307860e17cc678430785a217bc67042d18576153466642bb852e14fc65b429785760a5c168830718d10aee15d8ca2852f119c14b85ed185d119e23185eb1831118e1d9856118050ece16a854317d90b5616a853b17ad0b56158853917910ac615082d517650a860ba82b1173d05d6150817517190c8619087bb0f860c5c29742d38cf6070c2a7425191fe13fa0a0c25102810a4e1d98292808f0ecc023428388c60a0a09fc463027d09fe258827e808b12c4022420384060b4a140c203162e0a0429a8b2e8543080c15084671631111e223853c8a5b14b429e46499b0e365a323cd851b2d19166c38d948c8736146ca46419ace35da31fcd671ae918f669a83328c77344c69346219a22349a30acd131a49184e6888d248c23339c67e460f9982335a306ccc319ad182e6618cd88c130c9465642479846091a303cc25048d18165fc8c0c8c032fdc60645fd97f2303a2fdcbcf17c1002e0058bbe85f3002c5de42d3962e0a82101c2d304062bba169caeb16050a766f2829c854f37946f4424184822e9a148c2411749002e120800b1751090e1488b8e848317ec15382f905a6090c1208b568bf70a445c945f585222e4214ecde70539079e6ed81e68a7b372429e45659b8a1592223cda3088d14b66d0844688c3367429643339a860cca198cd410661108e69f84610846352a230c4611aad17ce66e85ef99921536659853f8576327a192cc6f06490bd663682f485bf31ac16f453798ce0b4215dc307057614fc632853718e914fe29f8c8285770aec6484247986a091a167cc33059d0a8e61882a28a8330b414b43078bda0c1c2a08c2b0a9a30ea2a0c541189117b660a85eb97fe15865f4854397a614ee5e28539975e0b565cd82b182ea2e22150cb2d050105d629a817505aa0ac45a78b2b054105d60ba8b7a8a6b2c54233caeb15fd094e53f8252866b29f4129429d866a0a7429d8df2853b0a746fd4335866a119c29d8df088cf0a746fc444788ce36dc2238dac88cf119c6e0452d8a5a36d42238daa8a5b119c6df43338666108c6a7433388c2356a198c33108463532198c4611ab10c9619283310a6e31f2198c53f19150c9615d8c9885eb0bd4192853718f50c9629f8c8885eb0aec64b42df85be0bd429b8c7885eb14fc64342df85763252168c2d105be14dc63b42df8a7e3212168c2bb1925091e12382d10a9a310a168c54118a10b3e19982cf0a9a3102167c541189d0a8e19882a30a9a30fa151c54118990a5e19282970a9a30f214bc54118950a4614882f504862d4c168429182ea2dfa140c28105be0b3c1518b50850305d45be4253852e14d429c829104a60a042a143d387a621e44c444e39b5e11746d844db9a760e4c69c44d190c2261a095c1d902ee053409544c180021dcc3a4872088db))) (q (ReplayFast.packedGroup 6 0xd8e1b189828def1eec28f87c30ded21c66c48d8b0a4a21c20a7c3d1029d170e2e1898487fb262404d80ab07f91a36346898284bf09dc12f427984ee25cc13c44ff8a6e13fa467c93b0b25058e4928162919b0f3c1e881c0918324944c648bf827225f245ec3cf0e7122ee6988330917312742c940db807e13ac06d48b78a22148a45ac987127e166a459c79105d519a607e80f70cd10e861d0863e913b12ec4c441b385420ac424881b31731016e44e89870aaa261202ac05500b607d206ec08101b9098e13b8262914b3474451c7f11a5a108a106c8d71b15019e106897e80c3018403381f480bf017c03181f489f719c427d48a188b6262244fc7d90fb622a2094c12903a51a5e109855d0d2d227668a83671a2d1ea600f801d0dd51d7e6b48d6d1b06192427181e70ebe11442b287a908c10c7e662831f198d0c6e6638cc50636226e2a48982913333144f98cc6912f262c220889689531dc425448978c4e095a28dc0a90a3607223d2c8590a261e9244ac97b10b215da416c859105a2082447c989081e052c0f6488b815207222ebcd150bae345a444c97f17ca155c442cbef180907ee247808703f5089e01b81af034108861138221132d12fe10b84be90f300f411c80d28d2f029c10c897e813f0fec04f840288fb0e340598696839f263424c81cf08f910de01982e2886310dc218454b9816152c5f28bee883310644bd439592760e5243bc26905d921c620e899690df04c40d0486d847e0eb61d6898085cf260c17389e505c921ae4c18439098921164228439130521a6015804901a5219e050804f039121966988d81066221863f68d7090bb25f40b8884090b7021c26348579312116c1fd48539312116c201484d883e23344c4458f8b22163c0e2414f82ee053a425c13b114d1cd6428859884ef09dc39a898290931a6c3518848908b21144c145d19312176c50e85d0909320d44bf484192fa110442048478eaa000c0e448458d1a00e427a4843915628644584841807a065a41bc039098b260c15784c4906b04b410b84b6906318644be4363814602a41b1482f8e961772413c23501a52096098881f847207c240ec983073a1ae240dc76f0d09205e01c839d01b5205628282568fff260434d47fd847e07c237ac6f50de200e4069425d91f2097226ec85109b91fee30c83ac8ff300e40e445cf9962333c6688549193a15020e3c0d500be035a0e1cbab175a070c0e381c889fb173c27e47f7930609d421c82e28b6b065c03685b480e307c403881f48feb260c13782ea8fe7144c1524145825a05142df474181e22c4234cc5890c3e143c34c42e193060b844f782e8875b16341d646f783ba074a370c64b0d0918f639a87630bb917d64c287410b8d0e861d0863c88470e8421145378dc217d214bc4db0a6d094e37084db04a60a5c65d42df89b60b7a231c6e104a6118c60e42f589b60bd2304c4db0c110a46370829084871b84121417584a61b840ba42418dc2090215dc6e109b6094c15d454384a61b8426d85428a731b84129853887671b8412983b285a3094c37084db05a2337a258c2530dc212c22fdc2530dc2118c60b42b18dc2094c15842a18dc2094c15040f18dc2094c07842d58dc2094c16a8bf08a5b002c2fd43078dc2136c129830689c7138c296444789c6111a230c4e308c1190637b86408c7f1bdc31f433187420cc2199c3a11a6e0cca3f8c6f71ac51fb637b8d648fcf05442df47e58722009a3f1c6ef130d1f864c48153041d1f7e1df89888fbb1214604450392f6039c28385028fab1e441de89968f9f036c4d580d88f9b1d2437e45c38b8e28b42e147cb814607223e4c97d0bca286428b419592fa00f411c8194864333141908cc68f8f0e4401980d48f8b144c47c87a08f7f2fec1198bfc8f7b260c181803905d10ae615982b903811ee64c28087091e0d323dac98d0d45101e4c2838d080d17e609d85f903f11ece08d811909bd1ec64c086a28f5f21cc33e88ae8f57192c17c81c48f5336446c984bb1af635fa3d3cd890eaa362a3cfc2530dc20a842b784908f371e441724795847203523c8c2ff0602265a3c7c7750e6f2144410408b8e6e0d2c04584c28f1b021c04484c28f17035c4da80da8e3b1c744c344e78a02139c0f54789931611040b782568f0f020410c81f88f0304e43c04783807a0e7425e410d891e04323c0c03d088a06823bcc981053216241e6476d8ab632e464d8ca48ecb079c2b284510ebd1d8e3b3876b03891d76466842113110be649287291151002e37082f90ec62e643b0875d00151d8e148800a8ec306cc5c246f7931635741e98d5e8dc32d2c09d8b4c89c7138c4c544db8dc21bdc4c143a189b60e844c1475f9bd60a723aec24304811d6e02b805501b1162e2c5850d0d311d662b78b868eaf11641fd404d92fa00c421d8139032d00be026802f00591d5646f88dd03a51d4e2c5850d03d5161e2c3858b038905960b2815b0b911d46018802c87330e6409380d882f7160407b857682bf057c0bd4741941611ba39ec97b03a61424281404b805e012c016473b84da1ce614685c48baf02b41b381c88bab175c2ea89988e0711743d2430b8616072203cc08d00f110c6218899689f719b40e94281930e24fc2ae8598821b021c3814107821a041c27d42039a123472078c20301e20a02396c3e10805) (q (ReplayFast.packedGroup 6 0x2184451854a938f0df469442d385a62eb24e2cccf12e527060ee88f0937f093c33e49bd862623ea4ddc467092126e61228006936f07cc4e681f4936b12445ed4957892214d22a6c9570a9926ce2a086f70a9926c66538cb8935f14d44aa49ad9a1225b6667897319e523be49288ee91132f6c5f2888917de25b24d4cd091149269e60d82a2888f22ec32188611b02364423084468917122c4cb438793060ab41c3879105d11cf64c182ad0e7926961098418821f1ccc492810e934736243478d8a934319b42fb85ac933f22b40e2899d8a1e07aa016c0330059266e3858a25053126562ad8c9a932715042a6499193060e44171498f931a1a6a4bcc9810d4516fe09985be8d7f331435f8cc68d9b261c42f86cc8ad709640e985070ad525de12a820e92eb1d142384759973212c43ac45ef8e5217ba3acc4910eb206ca2cbc8630b2d24de10a821091df1ccc261467b8cf61a0c0e947dd826223ba3ddc7290be51e7e3f184990b2515f64bd870b0d8108be5fd822f17f9140e27e85030a0e283c2be40f781ee03f4331475f83b6074a2a1c5430a9915963dd81d288a3159422841b38fba24dc0d9454b8a961d7a320c7dd126e1e7a2a6ccdb0a99094e3ee89370c82094a231c9370fba118a308ccdb0c21119666d846482eb24dc0ba4543926e1f742a14539926e1f7429c43b3926e1f741d944b1926e12c22fdc9370fba17ea158c9370fba0ac2150c937054103c649b80f089231f7424842d58fba24dc16a452d8fba14b2005c7dd00162f3c5f1430799b61f7449b8641060d079e2a581e688a3152c228497399b6338a4b8c7dd179925be3ee8bca9167336c672476585d6089405584be88ef11dc2c0473d870e22ca0a1c1430b7d1b064bd857910be1b0439e42d193060e4435c42bb8fba336c49b82bb0a9a259416844478a96111c3b24755890a2f92347c84d03b61d5228ec97f029625fc10b851d0d1e082a4b6cc0717a214d24b5c925010e2612291c5130212148a29dc53b054525a64c6869a832f11140cb490f8266243a445c97b10b21fca032c0650092222a4b3c3e307ce0d3a03ac07503f124ae399892a92cb2264658454b930e152c4c48dd5128a375a2a5cdd5093a375a119cbf50a9508be119822f03911f765e081d08d4b25fc5f38bf30fb907464c086a503a225fa01dc03b05c9258e25f856292c31c2c3bc495f807613124aec7fd0bcd256e4308d8092b31dcc3ba81c4886f0e7421b4951873a254234fc1730d3d253e229894e92af15044aac53d052d21ae4c181c9007221aa4a9c27505d5254601c82ec929f12fc0e4808503f12536464884292972f442428bd91109252611c8786928f27c41c145e196522c9c2f185e11331250e2ee81c4928304cc095493d897e08423a0c741126f2b9c05a8ae8920f2f6c5f789069267144c42f87ac92631bbc65e470d8e1a23dc2cb422b866e08ac3c8492f826e07ca495c985105211ba2c5c7710b1524a635882a49247022404385c68fd70d143f587ef02f50e3e09d813911510e1e1c3838e8a3f331428f8cc6905b0a8c6028c1a8def331437b8cc68547190415142978c820a5a167c641059d181e3208606848f190412342bb8c820aea2a1c6410a850b4632082d08af715ec416491d8af620cc410491b8906164a381c4590e05245e1ce89849227262c1df843b04ad24462aa8d008e1f30242a585570e1d243e24781f0909b21343ae81c887a70f4c4c5490d861610e429048b78eea22da348cbab0d222eb2485c5130e1604523e1ccc50f86331a483c48518091c4e1858439114d03263ae80c8825303ec09485aa8d971b2c389897a88871dd428887a08617110c47589828177331466380bb06151b3638e86cc920b1b9c3798998875f180c1d7450b8a1619c43314847800a074a064c84d108d031606280c905c5240e10b81f6920315642bb47578eae262247fc98902a6215a47dc21b042a265a264ccc50992331a320cc29047e309a120c64104821aa45d0424184822ee2354cbab175a27745cc457f8afe1aa247ac8a7146e22a2479c483124a0d42478c5d90bbe074a477c1cb07a21f9a472c087047207c4471c9df03dd234e2ae817a91a3026404e8352815b02b4052835280fb070435e807c85130a242e248bd930610e413582e2915b16142c481c4836306c40d689968fe3072425f808500ab017c0308055014d1fb64c1838b04ea08923f0cd0d1b02348445d886087270e4c4c147818a261e023cdcd1d1a3e1554680854e8f2b25f433685f70b551d3e3a78986871f0e3c4cb47818e26092231fc1f7137607e2302cbfb045e2ff21aac98506a626ec1aa45fd8c0a17f45fd8bfd17e62f9c4f08be4837f20a44104193837e064a0d2c8a9034a22b20e7c483124a073a2b9cb110ae603c226dc98309be1e6a199c33309b50b7e199863e85470a8c16f429185222ee2320c2411775136e3f6864088471fb46b943258846346469742f585ea136c1928cae8e770bd465546ef85ea32a2211c4230fe10cc66998330831f00fc0c7449d930e251c24e897e8dc3033437042bf857e0c8c39d465b930a123c32d461b927e25fc49d86ef0fc1162e30d858a8a07039428144f184721e02276c4ed09de13c43ca897c8f9b1d9c3e646bb90ea1aea337c66f130117b62f6898a8ca70af432944938906124a160c2c11179) (ReplayFast.packedGroup 6 0x326c60881d102a61e7c14d8593127224d413b8843027635a46e18afd020220fc4d68383067a09e413f8283065e1254196807b00a2019c103821b04aa124c3fe863d0ef104064c189870bee04ec47482770f1a040464d848517a22bf43a0853704822f745f98c09139a1bbc2968601054e26240a983a306ee0da458888711a5220e44d3894b141228645c281750c661f3c594816711e10406113846d10020d1427b85a90316040450846c58d8a074a31ec7470c7926b62428bd10e8214dc1208bdd17e630244e686ef0a5a180415385f7027626240a9898704ee0e8c58888711072269c4a58a0914322e140ba822716522c9c491880311e1206e2c68855103512d6400834509ee12d2236c27708da11bc19e8382844f26240a982391292135c11381c91243213404cc0990b7120e66bd8989130e155467f8ca50a6632fc30586110c260e8432184e303ce11442308d911b02218445d8d211a1a25c467482f7069216e4111841711f5206e25481be8f9b263434d4771914626b468e410f930623a4087463b8d321f341e64447994a14cc65f89710c163434308863b088d043e4c184af130e117c5108295021d0cd619a81c88b83238c3fe452982de244a1f3c6bd07050a564c683e707be0fac1f68925072a288c4c4809102a6214c3cf887b1126095c0e8869b079a05bc50184ef13ba1692087c983095e263413b88e9021e20a414a85c0821f25ec51084af131a261c492839508be09dc4c1810f107226240a9877103c61f8c49a893912121d3c0f6884311ae14a448287050c7a1de23b8c4af131a24944c186ad0b261a6432545c18d5a0f3432585c11035043e25789871442260c25684ab072a26340e8869b0d5a1a8c08786990c950e561ca898c84c7029404c8a22821f26240a9898d04ee24943c6898311d2117c42188a90b261e7c09d81e3013e0a6c0f6812b0122098c20b841d0d7a0a0c4cb849507460e241c1833d021e124c064821903e507a649081e8852b260c3b88294944b265c47d823503e907be03981ee944726240a98400944312bc4c6897f0d45287e37885790bcd28760e4833700a60bea50dcafd0c81280e0bc8a0284630b5c16e878a845b08c411681c8943328243b089c8942f23844cc492d9b321182344c803100e03ec2d58129068a229c344892d053d28562418842896b12d428b420d841a3622021c03f0085284e12a82989423241428b405581020152507c4e7038926fe05184be921b0484037444b8bee24320d2c6e7034a112a463c8c5118e26fa506c23f0de20352505c9870b3211c44048696910b2f6444289a6941313fc2b789c884971c24125487f842e21fa503c0e901da17dc09488a6940705dc0e0487f826e12da33bc0590ced1f3643f87cc9403301416749e78dde279a4ffc5d301bd035e01e839101ad117622e898a8e3f006400b801b0e3d225666986108aaf25542ab87148a731c5429c889493fb152464e48958aae25523cbc97d047221022e0c9830ed21e5c2e044c9996215244c940bb8176076c26444b981c612e22a5cd6912e2343431083a10a951bb63768894853b10ec09c848f07dd079e0f3829c93f7166c518849e93c325ec385876912f6163442c87a50a2627824fcc7630be51b5e42f86d68f8b1d3442f87c48b8711042e147c38a761f0c15149f78a2604224ecc70b0c461a8445689008b8700f44ec457f8a2215fa083c111020e170a231c0e508c511e62c6847893eb3474198442f8e1610ba3f4c73b19791c1e01b819884931c1c312850d04911a1e343881b0389151e2a388070fd11f760b887dc93e71a840e285110e0e09224f7c5b503910b464c182b705a127b607b81d293d72ca44788b2693d303c423349e7997a2796669897093c733fc2a749cf807a0e4406a44818902021c0fa49ab96521ac459349a18436085439e48b397a22f6429789ce8e2b2f441d989550eaa17ea18cc8070b9908ae47d83190e2908a611582290f210b4e1698baa8c0f36240648d8a8a9733cc2a542f58c0e0bd2123c24705e918263038608854f091c30441e783ce0a9a308c8b30c21266e4598cf892e322cc67b4291852225c2120c24112e10b3e61082ce92df2edc4b744d5847e1352477c8ef1309241e4cd8980909326844be410f821e261221bc437130518f606680e10c791b8606586e08dff074442443c3847e1bfa0c7c13b031d0afe1e182be8d331dac34c413d827604f213dc74f04f522264d588888a7b241c44442978a7a0a5a4f0c10906b5277e41487368d6b2ca459386b50dd5277603d87fc8b8b348467f8d0c850f0a1c2e245fb8bf60a5a2a5cd211a12152a223c3a11a42111a4decc050a7526ae4ee89068e2b26f425f450399fe3422231c97b01ce140a151c4630545165e38a85968cc31244297453d8a72121429e442f8a1a1982101c203066106760ce89ab085d25ce668897293bb1f0c60249d987220bb24e0cb29164e270437549d5866e0ffa4e9c03d088a0e4415c82ec8f87155c5f347438f860a5a35ac00511e1067e35a819f027622a22edc98911921d0c2ed4423884636023e1c9570a7915966628cc70f8615922e7c9731132173a4e8ccb91389049e5948127164d273e44484851809065e4be803d032d0a6e4bf82450535273660f82ce939736244268d8a93932ed44b747f585fa1fd22a5c8bb1a3a)))) (q (q (ReplayFast.packedGroup 6 0x26344928a21131212b40458677072203f464e81530ab6261c13b845f04f2074460884ab012602c41c087b1162234a42b98be7017e280c33f813b0192024c0588a21011619dc22f84af0ab603f464e8989095a30442558b11070234a42b9898d016a1ec45f380bf0cfe04ec4c3892503a2280c35e814502a61a5413c8d6904c60e446bd8277092e12743cf887b04ae0f3418582cd08661c4c09e874f027e11c46748807100620241a4834b0252289411f83bd02421fc209ec98708be288c50e88df01021ecc42f86cd14161e6427340c991fe07b414d874f04ae0c2c38988a9083a03242388908819310cc403880901921ecc3ea40bf890a2f442968601054e14dc1208bdd17e630244e686ef0c1a26344928d691312054c6bd89870aaa33fc6e1809104d2078c511885719d2164c24b84651b321e243098b85074228244a589a7194a14cc4b8854b1a1a2714690885f0a7e22ec38e895510c214d46c0864909c6079c22884611b22362c29288871106237409489ab0de2286a049c4ab08be12bc4c3898d1442022c33b892503a209e4131898902a609dc04980bf0e9e04f42c6885506fa19bc3d88141130e21542c6898d124a12b433b839102a6117c24b849d0f3e11c438e859910f61e24401880904260f3403b82cf140619fc12b813b0a1e0c2c21987130faa04a43678928828307b40f082130b32173449a8939100e050404680c91212210a0a0c8010f12280c33f825702760c2c38981e50d1104f605f80930956117c2578987131a2884045892503a209e46b48263131212b41c880fd193a054c6bd855b1a520e0c19e8ce904be0a1413f828302820cbc24a832d002201ec028813f0f1204f449f82cf00ce081c10d84bf04aa00e450f84db02421e2a09ec98d0b261aac351887b00ce081c45682170436095409e849312b9079646b890483c301dc03382070cfe079425f81e104aa287c3f2413f98222f442968485131a261c2aa8cff1b860fd46c48d990f121a8c5c28be70486180412082a717ba2fcc60489cd0dde183423286130742190c27181e708a211846c88d8110c222ec6908d0d12e2334c65f8ca5134e252c50480f1162102fe04984ab08be12bc4c3898d1442022c49281d104f2098c1c880fd1312054c13b81e31446215c2c984970f121aac356887b0c9622b428780bf05fe0bec02984bf027e0cf412f828504fe0a0c0a0832f092a0cb42498011096e01cc09e413f87062564273829503d502fe257898d130e249422f81e30b2621ec35588ad0d5a192c351808b0f122624510815310ae125c51180930956074413c8263095a0e4407e8277017e0cf412f828504fe0a0c0a0832f092a0cb4249801100f6089c20a813d05b2287205fc38310aa0b5c38e8231017e095c0bb8a03027e01ec1a48a2485b3086425b40938956117c2578987131a2884045892503a209e41318989095a0e4407e815304ee000400a8091012609a40f18a2310ae0e0c24b858d10aa1e2435586ad0d460f3438e813f05fe0bec0298959133e139c14ac03f0d9a1a3c14a82e4827f261c42a858d0722117c16b80bf042a08d4167821302ba04fc040878d143a20640ee84e703a504fe11381f9092a01cc09f813c85af136c01f8959133d0b3e1228936852b17dc389427986ea30441d483a3011607441c884ab06e20ddc69482f708be12bc510808b0ab603f464e8d6909a22c44078827917a214b429b824117ba17f4153898d124a35ec4c489870aaa33fc6e1809104d2078c5118ce90b261c746cc87890d462e145f38a0912961a9416789a70dde3294306853308ca25c43098d0d0742348445d88611b02192427181e708a211846c88d8b10e2221c44188dd019204a4040811909a909e64c689251312054c4c381e310ae164c24b87890d561ab4351887b115a192c1188257140601dc109859905e61e64172803f133d08c613b830b05b210cc26f88fb0cea0844286821302ba15dc2ba86cf024a281c27e878a844f124c51240fd92f6022c16e82d705b628844c48153095e26344c3827708be19dc25584ad0d3603f41e98095085a0efc1e887b509e623a40e086bd076224940eb807b027617dc2f888430b261e7c506881b126a24e414d8227031612d40f4838308da01443bb820704aa17cc3bc40fd895e261c510845f01fa23a414a41e9931213441d18371021e104c2dc82130e9e17320c5c83b03d104064c481ed05361b6a07ec4af131a261c25684ab01160b6c510845f03a2062c22f84af131a2884045892503a223a425684ab05ba0b5c16d827709a20e8c1b883750d561ab435180fd095e26340008699079903f6080807b082628341098167121221ec325871d02ba22b4277878901f9062e35586ad0d46206c0c580b10202000434c83cc831712bc4c6892508be098c16b82db1312054c13b838301260404028818b0d32192a0c5c79f02ce019c10384bf04aa048450f823081fb281c0e985170a0203f42ba41679312054c421879f03da0a6c087c41d082e265a080ca0304ad022e2578987072a117c4c384af131a2884087842d084e0f4c4c78983131223a41df8925076204ec2fb879f04ee210c0e88101130609dc378883d09f2022c2a385a902ce089c362410187a2366404a84ab095a1af44bd898d130e260c4c488e9076217c449286ad103634a43da8be7131e) (q (ReplayFast.packedGroup 6 0x16e205bc239139d027e25584af131a24944c380fd12fe0e544c484ad05ae0e440a9808b08be074404f858d10aa0ddc05c808b095e261c1ca8989013e0df4160838108be263407e897f05ae074425584ad072202dc04f8381130e21542c684af131a0e544c480fd12fe0b5c0e8839102a6022c06d809f095e26344c3810f10361ab206dc7bd01b61d3c14583f5097e019c107821304aa16641dc817b0fd62424347844a81b716344c68395124a0b3430f832c816f1a6c2b38a0300f601e405b898d021e0a1205bc2f307fe1d9417f833700e6106c05b81f88173100c511849d0f3e125c3a7828b08e2044c43d86ad0b32202440d81c50c3a084c17982cf065e1f54367850f125102de11a8996813f117c2578987072a262407e897f05ae304425584ad090a2bf43a085370482002c5f3860102a635ec2aa8cff1b86156c6b4808b1a52036c64e82f305a20a9c5c28a0917be1a944e686ef0c1a098c2578987072a262405b828b01fa25fc16b83910116036c3de84bf05e60a3422f81d1095612b40a983f50536019c14a84af131a1a6c257898d124a261c1ca898901fa25fc16b867703a202dc14583910116036c3de84bf095a12ac1858d691b8635ec5f38c111a521d3c2428afd0e8214dc120800b0c02327415382d1170a28245ef86a5139a1bbc0a983f50536019c1098b111b3202e40f286ad041e09542ad860d05e6155467f8bd11296269c65285330c220d2c484809f0e521cc430e89c1053219bc320823f0de614d44aa853f138a152c674808709121f4c2fc89970b9a14840ef88d703250d2e4c3885f0b310a561ff873d08360cdc0468a030acd098e6c48403092e1f344d58d9917a2252c4d38ca50a66184430983a10c86138c0f3845108c236446c0886111763484686899b138a14fc4aa85350c822c420f2c4af131a249407e83950b121614325809f0e520f3205ccafd0e820b445c28a0907221ef464e84ab130e155467f84d107460dc41dc81e510e2200c40480b9083627040e48641010214f41ab829481b712bc4c3898d0e66043c0b340b788be12bc4c68925130e0e544c480fd12fe0b5c0e884ab095a0e440a9808b059a288c3ab81e30c3e162405b834b05e6143c1d4845f095e26344928987072a0b3404582d71b8603f46bd897f1312054c256867703a234a451181e30eae02dc3e68d9918222f9c3a08789170a28244a589a70a6e09045e88bdd0d4a12140058601139a0bd439d834b06d2143c64e83910f7a0bcc3cf85890c3e032c06180c70956155467f842910be036c18583911ad20054160837b067233a422389cb04c602043d984d481b7036c05886bd0cfe051409d837901021ecc5058799133e00fc413838681b70c2c16b839101161ef464e845f095e26344c387891b32162430f8d29124a0e544c480fd12fe19dc0e884ad02a635ec2aa8cff1b860ef432f814502760de404087b309aa036c2d243bd87060c2c694897f1ad207042a8807b00a233a4167844709be272c131811b09a90ea6171873d007e0b3c0f5821310be1e642cc4379993a261c2aa8cff1ad2272c4268337088e1c4c1708ce90fa600fc238879903d50da61c887bd05e63274255897f130e155467f8d6909a20e8c1ba81e511f608d416782130eb6166c4e5884d088e33a404387d30bf207e4389807313a90d2e257898d130e24941ca869905990cbe4bf84b30532206c12a87bd12790cb6219843d08be26344928395131203f44bf81d1095a0e4442a815301160b3451187570a1e031c06180b710360cb401f877503d50cb63c583870d620b3c109857485ef119430942f388660c041ff422985fa0c0c11442dd8aa6172a16dc08d00cd0b6659489eb0b6616c40af42d792f612bc4c68983021e26344c387330d320b5a0b3c69905ad027e4c4897f02a6263422f88a90b261e7c0b3813b03c6074404f838902560a3425f86bd0382019c028838285af1ab44fc83cc859b03f44bf8989131a23fc3cf86ad0c95059e4bf898d03a2059a14ac9a719d2111a142c98d10361ab20c5c6f3031508b64048470845308b4114428389f619aa05fc97f02f2141450184f3017e0144103427f94121d0213cc23f0b81098e6c589a3110e03ea12fc6710b5908c64c3834512ea074a113c14503d30a2c0e441e58f22137c175408b8586022a0f0c2a50212231a02ac4bf00aa07220a0c1cb128104fe2ef852a827b07042798940825319dc0e0410f91d217c443e83b08117186404540fd931a1a8a064c9590af502964c4815310a502660528098817f095450f408b895e261c1ca808a812b085c05f40938ac6084411f82550ef1022e4bd84af131e262404983bf07a609dc257898d124a210c04a83d10d7a022c33b81c1144212b41c880fd02a6261c6e1845f09e601ec60887b50b261e7c5f3893512720a6c6cc84ab085a109c064861b00ce09541098051011a287c57e810f0e9e04f403d8277108635a41c88c9d1312054c4c3837703d20bbc694880105ca26b401f803d1152239c470829f120a04a209ec3830b1a2154337829902f616042e686f309aa0d142f188d5078104a61bc85e4821f26242dc80a50842043c1d18a1c8193086410b84c50072248425f4093895e263434d808b012609ac22f8a2104c619dc1c880fd09e60fac1f6887f096e02fe10c886a812712bc4c6869b095e) (ReplayFast.packedGroup 6 0x262c15b839f0e9a214421c88f90817260c3d087ad03d60c1420545258b222602290c8a309cb278c68f40ef9302164429084e50b221e3c3ba874d10a21df407788f90f59148606580c30d4114660e8869b0219145e449887b111a14164be861d0b491406028897c86e7144c47c8372884b08fc2f341bf90b206fa1d3c983056e1fb20b3c983056e059a10dc21b084a0e9a086c23902190dde3a08376836719040d9897c893b12744c48945130d13e607580e913d625ea224c4850d9225fa158c1c50a1a1ada148c291175609041218b87170a276c5d6417d92fa14140be427d930623ac2244263807e09f2130c01304c504061308100852b0ac414a433585620cd226ec9d912f50b5616a898a834721d40d1436d90ea0db20f8c6e903e1136e22d852889ab1a6c4c042f3855e0bca125c24b12f5133650f8980899318942bf44c5856e170a260c92b13090aae48a898c82b30aac0ac42db85b6262a0a0c3cb02810b1616286de882f105c68a44b5919e2632259c01b002e064224ac021003a0642249c03d0ca9081e12a8709040d124601f80d488db120c493896b10490cc61988d1d1a3e1554675854e87f70fec4c2446190e6233a22ac6a31319112e3cd8330888f07742b843778eb20dda12dc4fb04b510f61e6898c88632614043834f06a201c40518054883b25844c04405931210144eb84008837217c4bd41ab842e06ac0b4429d877e072426682730539105e68b805b0db910562fb87ae882725ec28685890a31102e01f82e48813261413a865a87f709a41a743f5807e1e2a1edc0ad11a210021e0c26505110ef622082e687770744351869b09ae25fa1d4c03d13050e5e2fc848f00810e4e49e897e870f192c4c64383930610e44a94159851a05621bcc62713010dde5cc897d170a15bc4dd436d8e4e20ba1b4c8f912650d2e2aa8cea8677260434d4335852a269a197c85107750c7668f88a283e308fc04381f085db09bc176431589ba261a115c217043208ac18a831d03910cb64c18441002e00644af430f8e0e0722177c35f0982071216dc45f055e1e2216bc8eb04ad0b5622d8788859f08e425f8055026a12da0dfc769037d0b365ec86a517ea1c3a0cec97d087604e432e816f03390a8e13a8356853f20fc1c942958e8214dc5d089c917b60b544448100835f0f441e786bc833f25f40d78037033d0a163b185ee84c725fc27984bf05b509861d987c284532f9c2fd419d833a25f20f2c07b014d04f62b6813c839f326c26441c3861e16da0d1c7490d0906460e1856f12f9062e4c686a282cf260c1c587f6809b25f411c804c82031d0429b8ba11392119c24888b317a20ecc15187550a75031605a85e681831d3c1fd40bf89ee1f2204fc6050d69014616184af131e01444bd40938ed2277a028c4af00a20e544c3408d8d320712045c87f00a9014604f8989077e117c0608257131203140a984ad013e0234257898d0f620efc25581d101261f8c08083890282117c4c381e3051a1af40d186ad0d56022c14d845510a6102c060873d10360e0c40a8a03017e01ec0288229040e08fc50940c1813e26241df80c508be12bc4c6809302a624241304093813e26241df845f0126095c257898d013e03144c483bf0282117c18584390876260c35681d11312054c1f183e907b60984511864b11260a340ea861f09de16944ee81c08127117c214809f13120efc04684af131a0314282866f02de05e435681d1034612ac3d88987095a050404581cf0b262234448864b10f6224c060874f051a0a2c0e0807b031601ec35581d102a60db4028809302ce02520c5c6bd130e11c42dd82130b32218c42a838307220e5c4c1818b09de0a7c2d481910b59030635581d1130e262451184090816079406081670e79068e04f84ab095e263406287b113120efc0a984ad08be13441d181d10202127424b81e514461d3c177828b0b32084c1678997086216dc0dd84bf0676068c12b41e58812103420786db11f619d411a871906690316257898d0f6225fa053c139103d023604684af013e0efc4c48395130d02364bd84af131a027c04585890b0a074435183cd12fe029c1af863b028200044c6898308720e4433b83ff0382261c23982fd095612b403d893b101202542b18593018a120c04681e4814f1624257898d0d4625fc0538585013e117c4c4815304ae192c130c989039e0f6c3cf8402814f1624257898d013e022c130898308720e441ff822505fa074435183cd12fe000425f8a03130e01ec2b18235047a0e54131408d811a029a131c97f05fe262425681530f22125c08042618b1212bc4c68987079a1c943558166845325fc4c4815308be0db44c48563004e086425f84cd051610020f2c337045224ba0efc133096d064e30d8986822723a44c140db82a625fa04fc09f12f502e64c6859303a2186a04fc4a312f612bc4c68925130e03f44bf83951312054c16b808b08be19dc25684ab013e0f4c21383d1079e164c3cf81c10d7a13cc35586ad053602e42c6885506fa206c03c807705e60ffc39e83370426077420d82610b7209543a787eb077102e6257898d124a261c07e897f013e0f4c16b839513120f3c1e886bd0cee070427981530f3e0a6c21384ab095a0e44045845f01721aac4c3873302cd02e617983ff0e7a2684033808d00a20cdc1c1841b05de))) (q (ReplayFast.packedGroup 6 0x11fa012c98102e625f4012802303aa26341e686e9130a1aac356887b0e520c144c346e9810e0e34506423186d208c213cc6e904f103be00f801d002e08fc374805480c7018c077478f8f5206423a0cca50e81127e3c78984830b061424f470990661c3a29fcca70a7d1bb64c0869a89cb1bb427242e985d2260a0f7c97b10aa163438488d2811f023c0f747ed8a6a255c3d482d28fd7070419c82888fcf1c9c2f9457b92f6144c2bd86048fcb20f4477467992fa05bc22086788fc7362446d8d8a8a3f147c44d47db89fe18f45c3468d87221a323eac217125d1f4e5c285348e072e64381452b8a56255a33ac9e50eaa259465c43938a6a255202ec24d00ba19d41d187d4834b12fc1c9821303491f0e67487db19d515ae38586190ad51ece422822b130512f61c684bc8917121c24546a98b32261a27fc4ff139225bc35484668f5b197448681c88b7302b446885b888ef25ec06a80df0af2174c23b479b87da12da346c0390d191cbe397894c8f3325540c889568f231984416873f090a1d6a3c7c38d0cb51e064e4876101e11df64ab87610a691dd624788e48eaf0f3c14687568a03262422c84048633261c2a9831885b7262c16d8500885f1894217475f88ce255a2dec21d0b791d6e5f289568eb32fbc5004285850a0712078c0f1139225bc35489e88e071a4c5d0896f0c7a2e1c4f4463b8a5a18ea301c52f0c0617f4352870282eb1a4c0ba475599aa25c239dccd51335184666a86108c171cec30547498e7632fa377c6ef0c151d063778cbe8e7f301c4d3429185222f7239ec29117bd002e148800a848309045ee460384822f7a297c241001506ce0d9852e8a6b06cc29a45c783662f6a27fc74109fd14de3a0853681e303c427f42098412261a294c5c703890a1e0728286882b10544c2430592b214a2158c0e106090a5645682b084c3005c1304101852a04022f2c8810c0510ee21d898a8a8f151c4c542c985921792230c46113190e161c2897e828708fc0a147378d3626322bac9250ae915fe0e5857e8e6b1fd44c145338a66261a10dc4870435097612e898888ef11dc4bd47318a2a0954152414d83960532212c0b50849068e3b381a289b7136c4c542f385e6260a264c76b09911c9628385988af704242bd47138ed220a423c470f8ed21cda386c0b717091c1e0a084088c7717f431d4703939a091a31dc63b048d183630682410a6e1d02380c97f17ce1214300460d801618345ee85fd18220a9a349c0f10a6d10264c283390811183660882a70c1a26045e886928dfb25fc5f384850b8518365f3897f00161214300447f93120efc30643b3890611fc15543738c461c2c1b94229876608a20e7c1cf1305104620889868cab12bc4c546038c0609722abc8f90a1609640e9417182e21952114c55704511bb62b0879a8dbf23e44f943678d7225f21a6c36706991b7613b873305a11b6e4c6893f05551b3e2c681be8d9325f4137844113dd10ee21d816f0acd07ee09b84bf03f51b1e242895489cb33ac2b084e48d8b25ec286870b0b311b0e1df82c904ce0a22341cbab175a12cc34189a28b9f173c4e2454788b6151a35bc6270acd15064e2897312ca1502204c985073a102234ac91707f512864c2807f09411a263a389868d0b08e426b466b86be263232fc087091114164be80cb018623a42778504843b1b1c10e897e8a77261447789250a76130a324c983007a11041c882b7014119064c083cc8c7b2e642b785ee8c770b344e643af87c60fac4c840f581e603d42d642ef93120ebc1774633889e115c4cb437786ee14d223ac3d3093a11d41554447888e105a30dc9870e9a1cd2306c98905161034202460b8c1618344b28cbc8c0b1fcc4bd45fb91f21e02233c74108cd17d64c5844104ad17be5d089c889031fec4c0446f810e07d4240891a8817123c43f42bd93060af421b429f930a11bc14f840a8113022442d45e593060e4445e45e38c32189c489897c8b9b1da423c45cb816a08e441884248b8f1cfc39189428b872fcc60445c191aa23644cc45a986ee26ba128c2510e011696658854913a10a0e30c82828a571a442954575890625ac1a741e183c225ea103c97b054a15d410982068a13084c209428792f6039c28480ff0f4505ae09180d2829b05340b5426584ca0a1a1b6c1c509520db21aecd1506ba345a174c2fd05d1166e4c686aa8b331b0c4bd4385842e0e122c8c1371205050e3748087121d020e08e808301a504be09781428aff04cc3f3457b921627b22b9c97b0e161634376454b838a1d8c26440ff82120a9407f81d28a8f0efc2b342e984de0ba21d2c4390749129e1e98873094d14f64bd885f0495124e249897c8a7709dc16845338e8a202c2e443698a0e19c41a0420990be1d34085859906b615643b1836880af015c03182088a571a2c3af81908a5307143a389428a4b27ec4c344438ae2000c20b43118e060c4220ac27303fb07f41a6440b8b8e17d404480d4873f084c2ae820a860b1d8c37e41a5930e186c2cc40c78eea214429280c71041061e20a81d2818f21cc47c80c681df015c03340c79302149407789830eea14ac4c582b7018e030c1cf874d10a224ec065851108861adc38685290f5a102c182803f030e0c2c22082e912fa09dc29981bd0c5e0692299c3ad12f514ae31289808a5303bc4c185250eea) (q (ReplayFast.packedGroup 6 0x175412741e9909a26240f68501029607a21dcc97b041a10643d34009927223f40044111930e154c08883b889df21ec27748678ab20db2178c3eb07ba0ffc17885008e37011c44a84bb1af61c6a1a1c34310cd0cc667f833084bf097c4be427d815e09f246dc8f913c1185e5cc89e906ee13e43f644f792f621644fb44ef91d2192c30b84ef1091097e27b825e841323e412c82088adb031c1af43a5874a262a097c56d0d3e04ba295ccb10fd22272117c96d107e03ac117852a91b308bc4aa48d58846191c27188d503cd235e023845091ab1144348c047112a1a4438d446999d212e468484688fc31f8402348d3917623464ad8046919f1d6c00548c78522002a45ec73d00151d6e3b0873c8e7f1e0439e44e58cc213943ad873e845f20fc41d822e916733fc19842298dc6140c2aa8228866322442818d09066111a667484688a5f2f9c4bf84850a5d228e4bd885f0af52276658873b0c2620664fe872a8c2b32c44d8889c86930d2467542218e76184c395831b063e0884416457f927615fc10446118a7e20622e7c61512221842234c46901d20c7225cccb10b9d11a66748985114a12e418eccb1063909662348a0504b117d615785f4913b1c244fe854084a725b44fe8818845333ac4b6403b897e08ac01d4101820208a465382528ec314dc3b087da8f031c0c3498780912b364c49640479b2224b2021c0470085011602280428e93329c3a444e39b32138a310c8950c411846308862088cb11943104613912a184a39dc6110c2518563088614846726d411945418a821cea44dc54119e922464e28cf480ff01fc4c242eb879a263208cc26f023102561758094906720cc4c641fb804207ea435c2eb10d52226356898c85670acc4c14261803e09823abc2f50ead221e4e6863b0ead221634f85f48b532f443d487bf0b51220e4c68919126a164a046c767011901fe03f81cd0f2122064c6887b055521de3b987ba90eb09a4160417582ea1f6a431c679039120f65cc82ba8a9b268c4e5883d0f7e15322f1c4590bc506ae0a381aa8fa3263449286da8abf263449d8873124a0aaa160c323058114864c289250abd0d2e452834b0a411a463fc8d688a43158429045038a061a420d5c13503551e464db8351137e0d3a3bec5150b3117760288b8689430a843a144498fa21772140c98710be0a02222c98504ea12820e1cbd112fe2f9c242877d12a906960d2897e837706ec0e141ad97a22e1427f8bd912fa06b4150882d0f7e2f443c8882d089211122cec83b0b3921860c8874285470ce415142fd92fe2f9c242875f13790bae4c18439055e09c417e82ea80bf017c0e444a18716128220cc55308311d7e5cc875e90672494419475f92fa2e142b7875e8b9f173c679485b803200744e545439962150c15d45238a4625ea42bc6450c8e12ec6bd47f987ca227218ec8a5063a016c4d9854e8943261419384a08fb714dc3ed46a58e7a1a923c7c28d080103763c580dd0ff1093e12781d28ec31d8427f477d92ae1e3c3be484786c2211a3fbc9cb024221c23fac587141d10464c3880308211fae57e85348fcb153c192479999d62614452831d1a2a345c02d854f06c21e640e747618ec217ba0bac0f10ec205d2396cd6d0e591d5e658860f13fa1bba140c747050116964c18c9b0b490c9668e83248c8b2184322472d90c2360a348cd0f1a45188668686208c033434691452f8a5e1802296c52d0c0117f629785fc8017002c2fe44e39b86138a228cdc308a107ee00c81fa856b0ad43fb46678d22262a068c0d112f517963f28984856303341584261801a09822e3c3230ccd06ce3ab8988835b06b40d9457f8bca26221e2c3c50afd08de3fa872c835b13fc2e3411985721faa003c1ad046e091408c800687370e6c4c5417582ea2722423c80f138113a62328614873712bc4c6869a86b7260c3b5839b06b613a2176c2fd05d9169665285a519e5209e47682568b3b20f422342bd930609d415e44e989d216723f1c8710232181a380c00b0e01083610687e3049e209a422cc9b130632c42a489e69073084c2b9452b8a562552417cd891b161c8421086b48f5b2bf415046918872151a345c5ff050511163458691105d0c3618687ac85670acc222472d99621fa441c4445807a1114135899087b30f6439642a589a20a922e7cca71972173a2a1c9fd0a8508765fe821d17f520fe010801f0a3d20f607180e50ac903ae07580ed0ac920ee00b80190a3d20e64f289fd0ce920ce32586da9063262c22d83bf08751b1e5c386c6905f211c0c848279b12362c10687a711b6175240fc3ed05c51b1e23389570d8d087e35e8078800f087c00348198a8233ca3c0cba10f01205634d898c8dd32f9c374897e8d1b260c15683030d19202e58880f08ffb12bc4c647fb99d62792384c9c50e75160e2c18708830b261c3a5818506d5199e15986668feb1fa43fa43659a2a0d9468b4675994a19d2374c9b50dd119864da86608eb32f643ac46758e9219d20c9c97f097e064a3f3c8330b991d9e3b387e68fef11041c58876877b0ef44c1404d92fa070434f804c8547123c15140d18e161812067c0cf01a2158a3a1c97f17ce12143a147f593ca1db43aa47f3890a2212374cbef09cb121441643ad89ca228a012c379004a0eb44bd40bf92fa23a43ca84fb017e074a23fc98908b2) (ReplayFast.packedGroup 6 0x77a081c5610895035e4c28ce90aaa1f9202ac4490b9100c64c0897b0b1a1c2c257898d00aa00c44c1889505a219241c88277065a08e40e886a312fe0b3c24180d703ba0eec2298923130a261c1a2838108c5035e01889830882015406b898908b2040c1e986b7095e2634351897f03a20e44196864912f61c2c2c6857304260dfc0e48081094e05cc14c83810209040e01888950c9201544c18391065a0744257898d0d4625fc167848301ae262425f8459088225ec385858d0ae6084c1bf879f0416052c0e4808102061adc08a817305320e0408241158062260c02a80d71312116408185f4820b225411c898308820e4401e82e50c92071c06f85af0b4e14ec29885b8820700c4324805513060e4419680d7131212bc4c686a312fe07442b98213097e082c0a581c9010208e401e897b0e1616340d784d91115035e018805513060e4419688950c9212bc0c5897f03a20b3c2418461130d022644a83af011500c61c084af0062262406b84af131a00c44c4808912f615cc1c689870b36219c312836c81af26142af8986806312bc4c6857301ae12bc4c68089047225ec385858d06fe009401887510a2a040c1c684d90b32261a081c4af03aa08e44c68573130a131c36e892502060ea432585930fde261a06bc0d7130a131c08186ab12f6206c4c340d7895e2634044897b0ae6084c1c681d1020a1a8c355853112fe12a43ee81c100020f34276829480ab12bc4bd870b0b1a15cc109888b02ae11544bf811507020dbc1be80550d9e236c4c289890cb2092c466405582ae10b41be836f07020454257898d07a625ec02a85130e16163444585730426260c0cc86190946120411c80d70f0618e4316863111e226141a087df02c504562578157022a23e44c48239035e077422a897f12f61c2c2c6888b0ae6084c1bf836f06fa10b42138659119a00c412589850e26260c324819905ca071c30c84cc822b25ec02a85130e1616344458573042604541bc861907020dbc1be81990d9e1f9c3b485cd130a1e943bd805512f61c2c2c684f710b222dc257898d02ae11544bf85730426196423e88cd02b506664c181d1007a01dc11c8199010210620adc987037a0bba0abc97b0ae6055c2ac898682af01544bd870b0b1a13dc42c8157116e12bc4c6815b02ae25ec02a85130e16045431186a112b20cbc4c3415b81fe1dcc32040ff92f6144c42c87a50f42056c07f41bd8ab2261a0abc97b0ae6055c2ac898682af08e44bd858d095e263435583810e16222c4ac84790b4606f44bd84af131a0dfc22e86ab12b211e411c83810d6e225c350830b13061b843268156837b179c343869b00020a540de81490c9a18dc07c83c304a2098a343c8f9131212bc4c686a312fe1f741bf845d06fa0e042b9821303a201dc1b7897b0e16163444581c1110a092c4c186cf1309195636281c48ba705cc017436d8ab2166c1b684a909da1d4a2dcc98305a21924220803d04d20b9c27981c1009204c44a744b193d212c45c384a315f9163e09c87748b0705cc059875080ab01544c344d981be174c06a404b8166012a187c23902de136418744c1871a092e05980310472021c4ff847c80ab01544bf86550f6901560e8837f095e092c257837d06de0e0402a839b1312116c0a984c1047205bc4c1864902da110401e865d05ca068409a81c7094625ea260c98d047202242c184d7004e072405184c10b7211d41ed44c1931a1d9c2c786aa84971d344c680c70d561ab41e686870d760b420b6c23902de260c0b68135108105b64c1864910c501561cd8239002e007400f8055090613044bd839b002e007c11c801d00aa120c3c3808110a216343fe82cb006202cc0b68515049612bc1b7898d01be018c23a8788898326242578460875313041d4829e8ffb23ac1cd82390f0e04c43fe80810ca223343c4c45b10a208e40b786ab0d5a1e242b3895907020dbc4c1818d123a0352475c0b106fa01e2473c1b303810cae0588079064e0cac2af898491cb005c00e801f00a900ae015804901bd1f2e2b181d0814723cc05185748e6324644c642b993060e440e082b9006602821a8c98d0b2611840f1828b131105860b0884280c30d4401380610f9519f6398802c8b7b19f427d81d30bfe16f2443c6a3131920664c6846d08c11d664bf848517ce2f4434982410dfa1d623aac9e50eaa259440c4075859a221a035c98d0d4501a603580690c7d01b603680748fc724fc4c3475981e21d622c3c98504da127a10ec1c50b0e267208dc1db02361f8a04fc21d013d1e5e4188b848b6b16840b5404b859605e40254569835a139424a86ea892713fc36c8bd10735071e06b81c70ad105ae01b816a868718643138796833325f411c8983007a110424985b506860662246c087047a12340fa439b87362602357c97d047200f4357481d936215023b6c23712ca27922a0c709132a150239dc6130eda1cea07bc97b0a0e03dc2cc433d867a207246fcb851732119a46bc4e311ad0d2e1a5898691af235c0f348b78c4a22da44ac98b112a12bc4c6489593021a6a414c9b10e1f18444ca896c88c725ec28384630b32177c06b458f9052163a291c97b0e16148a2c7c58f0e1d213e34785008a67261c427853285f321ec17c45d58af216b2118c6190e1608c22d6c97b0ba603422a9c03f0b59106608e80de849f))))) (q (q (q (ReplayFast.packedGroup 6 0xeaa2b0c4af0ac11cc625787308a7712bc29d44ed895e13b2263c4af098d1d7e25788c08b2712bc2c944a9895e12a23aec4af10291d4e30e87f48e1f1cac4988cff0e1e1cea1a5c99306951d464c28ce90cea1712235c46b13091cee67f82288e5b011c28188648b9f173c1fd472597a225fc5f3848503fd07c64bd83b9041a1c92071c721068902fe071897d11d21864073825f017e04ec0f8434f92b6268c1a746b399361acc41e889a8b3b079c6bd88d0845308a42ce86e28e3b264c1a5c89b06951a4621186470d22079a38dc5a905a51c4e65889831936152439584e281ff23e44bd858d0a2603a407f430f92fa1974187470f97a21394395856d11b2138a2eec7030bba03c237fc3ad0d971cb442b871b03cd0fbe138840d07dd1ace64d853f0c22226c6758051039d12be257898a883f36246c589cb10e2107c3ae8235023e03722e2c5c5130d14f64bd88ad0a79030638e80c106310d261a48ce88897326c29f89550ebd0d0e05a86ca848b0e4401984d8812b025408240db8686186445f405590a2015422540b99312127436f80db080501764bf80b900c6019c122805c8cc7034c27d855285df15bc177462d816a15e405b459f98220a72261c03d0472020400f801d0dca0d4c43c859f098517162aa85c48c5719d42744629894a25942e944a5930e33fc25240a7827208e447180a68c4325ec385851306e6217c34c824a854b1af41f384d905491196232891109d1030624e80c088d733a42354613810e0e7406f45ff9ad222ec16f85a289272f9c608882d0925168e6bc89891ad212ec12443418a261c2c1a04539931612bc4c088148a17079c3908046869734241a5424b849625ea271c7090451129630986210aaa1fea16ec64305b910be0188d288833106c1ea42978a720a5c4bf434f8c860d3a1fdcceb19fe11921bfcb8508cd0a764bf8be70fe506764c4898b130a25f40ce801b00420a720ffc6d906fd07b64c4815303fe07b21c5c9850646161a020c087042e01c40fd85f9008102ee05d84430ee106f6033821303ba051c0e981bc86ff3044416406189e6018217ec97d170a090c31e856f1732119c33082fc826325f411c813110b90d4e37285a301a50bae03d80b101a90b763f081e6854715544c34215842a26e20b8c3a102e10926321824882e3190c0b8424991a2079a0b8c8d303cd002e175898b193a22545e88b990522002c47c898104921bf430486250a1e1c2c331842f0bfe032c2c4898710be33fc2718d2913060adc1518985071633ac0ea80871822179c4e6823f0dde07442bf8d6909760b7411f8895010e0dfc4c184cf08860bdc1d08353007a1104316817086a730445cc889517a232744be8b850ade119c17784190cea342428189f5114a1bfa16ec3390d662614043898706b2217c3a688f913060fec134848306a61ae44be850b0c5618a425282dd0be51ace35e81c10d6616ea37fc6450e5a0d3a2bfc895130a021c4c1890f0811138e0638986869f011c0f3406180c20d3a1e1c989130e15fc4c641e783ce0f0c2714187830e2632187c30f12f908764ac821c8ddb22144c5433b8676263230bc6170ebd0446088897a83870e6c0e1464b8dbe064a051c64b01462632355c9810d5626322e9c73b1139126624c879f1319160e24c88b885970b2c2c142c7858e174a114c229130d1b8619d898c89ab13544c646af8ffe2632329c70f097115b640e861488a320a425c42eb895e262a151c98b095e157c4c34157930625f435782d0825b0e4404382a280ab1d341ac80c70ada0bac0ab877300a904ae1cd812d025620d4241847483332614137819886530ca43da898083cf11440f3405980b2194a228c3c308a11ab64c686ac86ff0dfc4c6436f86de26320adc15b131907f60fe898c85630ac44c6426384c6263236fc7e3131915b62b6898c879b0f344c6408d811a2632290c521131906960d2898c85030a044c64193832626322f2c5e513191b3e3b3898c8d771bb44c646a78d56263228cc51913191a6e34d898c8d471ab44c6468b8d56263223ac475131915d62ba898c818f031c4c6446d88da263220ec41d13190eee1dd898c8d131aac4c646878d462632087c10f1319058e0b1898c8c9b25e44c6464b92d62632320c6a7131918de45a898c8c471bfc4c645fb8f6226322fac779131917ce3d7898c8bb71eac4c645cd8be626322a2c545131911ce239898c8b931aac4c641e383c626322d7c9351319166e43d898c8b2f24e44c6457b921226322b0c6ad131914ee439898c89db247c4c644c790fa2632254c6ab131911ae4b683a888c714dc37e824108ab0e6c5e8444b931a1ab21d4c3a9130d1126436897a81d303a4076868a883318442fd8742878712bc4c543b18102018c06f421f843e07021d4ccff0aaa26a21bfc37312fe11ac36f425d82aa09721bcc9870e9a11c21b7c97b0e16262447c88731276176c451436d92f61c2c2bd406180e201821afc97b0e16222a0b6c16d12f90cbe47d856285df09fc5cc8c1109ca119a158c9810d45098e49d88f70b2d09464c1839110d5092e4568901038907f647483b080ef20e403b403b8076260a0f7c6890561077e018897c837b07bc4bb817a8333261c44085c9090607f20c5c49911ad05ce4bd858d1301056e43b83cc82af26341af84b4822b0f344c641058396) (q (ReplayFast.packedGroup 6 0x25f44ac808d0ea6166c2e687470f5e11bc13b81a5010a08d412684df086d02164c28339010e25ec0e8848309da10c434a8223047e070435e8659042605ec36987110e0a285c07d405d8b3a017458880f107560e6c3ac897b095215844c38cff0dc6021467f8987162203c41d5839b17a2304414e8561095225ec0ef881b193a0eac588839b0eb22f9c2428bd10e8230442b6872b12aa138c41f80eb138214d40648afc810b33ac27a405d80ba262c45d89f5085e261c1d58b11170a03c41cd8bd11316304414e897d056e0e4402a897b0b1a2f9c254856103a2121442a834f08be01444c28ceb010e1c2c30c87e110da2bf432f808d09ee03442b98cff193a342430889550a6a2c9c0928085024e084c1cd80ed000a1ad425f814700e20e141cf8483049a069c23a84df0acd021627d89c113d61cd417485f70616154a02ec33300aa0e6c4bd858d16220eac5f384a90ac207442428bd1131617040428031032a25f45c28c111ad2168c078829d02a6261c42a815b12f606542d1898710aa262c0188d6912fa0e4402a84a90ac2014433b8985010e21d402e80871ad2074400e89cb0c8a079c023895b1af60d643b984830c46070419c86bd0b76084c30d405d92b202340638115070e0c143a3827705e606b44c5803112fa01444c2897b0756074402e8480835b272c0e48645035a06620adccb112b202340638cff193a04540ad83870a523424395874719d611444b68955107e27040d2853504aa0852042c98b114a0c94217897d037e262c217897d00aa25ec25485611ad2168c0a98959130e33fc063815b19d6153c0428985010e262c2178561095225ec02a897d1ad225644c380c7070e0c1413b81150e8e023442c839100a219dc18a898b05e625ec4c3842f12fa0eac0e8805d09010c564e5864503ce011c4ad8d7b06b21dcc0cc84830aea07243118338810b262c4c3897b07360154217897d095215844ac80c702b60e1c1828277022a1d1c294808d193a21646088b8507222c441d58be703a22f44658861f003e1ea40d282550a9a261c1ac8773062a120c042454d9af6256c32381e7008e1c842a686c10fd5187e4c389cb0c8a079c023895b0f8a35ea2e0c6cb032a35a22cec98b00622e1227ac39b17a2262c018897d18220a7427341df931632c402881de89cf0d3433a40418e4e01021d7c61d04390d3e1d58b11170a03c41cd8bd118220a744be819512f616345f384a90ac212146588959011a11e467f8c9d1a121cac1718ce919d61f0c3dd861d0fea0874337882310561f6424080090c5e18d444f88a70af6170436642e398222f4425c896d12aa20fc07589c10a6a1c2c10ac7e115f906560ca81bf930e262c1cd84ab08720adc1c8805512f612a42b081d1011a06e43dd861d043a12b401f84f505c60ebc3cd41b98872261415e870680bb0e6c10c848d072208fc077865f08de120c24e805c818f1634063861f1af6139c1a741ad86b21672065c01b003225ec065861f0a1e17d42cc86e50de901560d6821500aa261a0d6c98b073619e430c801b00321bac41d84b307562f44588869304821bf44bd858d17ce12a42b084851af608540288cb1037e03240188c9d15fa30445c2898719fe18340ba89cd035a14d415085550c1e14ac39589550e1e264c4488d0913ea0ccc34881b901ad08564c2898b0cf218640dcc4a912f6158442c858d12b220841ce808712f621b401c801b003225ec2c6835306bd047e11a81b9023e0852097c4f30d0a01ec09781c08a971b3c2a5425384a61d243b685028fc3260437886190bcd173e38485ce869b023464e407f930a0c9c03f4085930a02141a6422f97a208bc228455f895e157a02ac4af00a902e625780b880bb12bc02e425d895e054412e898c8d5b12bc3564359895e0d621b7c4af06dd04ae257812a833312bc0cc47df895e23520adc4af02b5118625784608fa312bc443406b895e01aa051c4af01450d46257835083fb12bc0fe46ab895e1aaa158c4af0561098e25782628f9b12bc40c46df895e1b7a19dc4af06750be625782f913191eee2578877131900262578009131913be257897d09de26323dac4af11a90f3625783cc830f12bc0c343c3895e0f0a3d8c4af11050236257808c8f5f12bc4404521895e14823d5c4af0fa11e96257855e834b12bc0d24281895e0a023d0c4af11111e7e25788328f1312bc3dd898c804b12bc012464b895e192a39bc4af0e6d179625785e48d9f12bc36746bb895e1aea3bdc4af0f6912d625784b48d4f12bc3534519895e146236dc4af0db51a6e257869a8d4712bc3514779895e1f323bac4af0f691a2e257868a88eb12bc23a4773895e11822bac4af0ae91dc625787b48a2f12bc28b898c894f12bc253898c818f12bc0634769895e1ed2236c4af08d91076257841c877712bc1dd443d895e10f2155c4af05551a2625786888dc312bc37044d5895e135207ec4af01f91a1e2578686821f12bc0874395895e0e520b1c4af02c51936257864c8ecf12bc4b44641895e190231bc4af0c6d1abe25786ae8c4712bc31145fb895e17ea2fac4af0be917ce25785f28bb712bc2ed45cd895e17321c3c4af070d1516257854488e712bc23945c9895e17220f1c4af03c5045625781148b5f12bc2d7459b895e166a335c4af0cd5165e25785968af712bc2bd43ab895e) (ReplayFast.packedGroup 6 0xe5c4724055847e0a62018ccff094a138c0b84025914a1b2a004c97b00121584254803112fa02344c340098eba0154018897d0b1a2e641d5870117a20a4437e897f090a2f9c5c282430c7a1b6450082f5095215840128d69193a1bbc034898519d21d7c4c38cff10aa11842aa82f71af6256400487bb08f21c943a9882b0ea20b7c1dc864303ce011c4ad89f51a1201ac308406981aa02ac1d5897f0eba085c043803112fa186443681d100d201c424181dd0e1616342b08025130e215406b875d010e0744018897d0c3221b405580710906261c230898910aa03541d5897f1306085c31f8073091a01b40ee84890e1616342b0898b093a11d424d85830f5e0e1c28686c5125223c4227843302ca10142db80cf0e9e0c0407983d481af0e7c2098581070e0454478872302be210a06ac75d075600c44be897f130602ac10b80870c3221b40e8806900e2120c1ce80d5042615ca06ac20b093a1ebc08a80cf007e13ac06940cf806225f42548561075d02ae055898b13060abc1ce80cf05d200c44be861910da0354372858d06bd03561ce80870946034a067c03f0ac212a44ac8055006225f430c821d08f2166c34e858d10b21c2c289867309ee0d7c1b684fb031223f43e489050f62261a055c055006225f430c870b0b1a12a42b0895910b2144c33980ab007e08742cd869d08f213dc1af852309f6062447e87c9120a1ec44c340ab806225f425180550a2621642b084a912b2260c1ce8087006225f430c886d0e1616344c580d501a613dc1af80ff0dca2624002826f04b60b840aa81af062e02ac18840318062262a05dcd6919fe1cec45d86cb12b602ec323850a804b262c0188024812711641df812f0296103c3c740778dca0372035c2b10359009607d8025072a261a012c0fb02e600944c18093130d009607d802502e6024c4c3402583a2262c15b80d7193a01dc4c58989077e1abc07d806b12fe12145e8805517320a445c2824312fa15bc2f782cd17ce1b645008103020a11642ad85ed05de06b401287410a7e1c242e288bb138e1a340ac80ce820b1abc0358c9d00aa2f4465881050e560bf2082cc9d0d5e01ac4bf848517a201545cc8291170a090c4be856f0bde0b345f386d9140232c4498898b0872035c081839101de1c2403b81ad193a264c198898681df21fc30c883b0a3e0c8425f80ef0cda12dc0c7881e82071abc2478ce9193a01dc07d806b12fe12145e8805517320a445c2824312fa15bc2f782cd17ce1b64500817305fa1d043b6898719fe17140d685550256080a06bcc9d131601dc35780fb00d625fc2428bd100aa2e641488b85048625f42b785ef059a2f9c36c8a01107e11fc658893101ae123c67489e505fa1cac4b685030206264c0d240d7993a1abc4bf848517a201545cc8291170a090c4be856f0bde0b345f386d91402262c23f8cb1126203ec1518989107e10e41df83ef0266035c4c58439057a0adc1b1812c81af33a44f282fd0e5625b467f85c5040502a624b821a80ef01dc4c480a901f6261c0b980928153262c4c1839d056e0e0c21c82bd091e0efc06b80a907de04cc09640d79316260c21c848f00d625fc13a839d056e08940bd81d0819f13cc0bd40779af601545cc86af17a2231c1488b85048625f42b785ef059a03ec035897f090a2f9c36c8a0105ea33a403b869105de06b430587490eda11942e2833280ef03ec0b980770126261a03bc1d100d61abc02a8b99035a015407d86af02e601ac4c3819519fe33a406b8173130e051c4288c9d196201544be8619132603ac03b845d06d901de07d806b12fe32740a38cb1132620fc357883b097e262c4c1898710a233fc21c8989077e01544be86190ade2e145e88b990ace009460882ef08d2271c2558381095a01dc067883f107612fc18f831b131204140a883dd0916101420182350e321d3c24e810b0ded033e0e082c90a4e033c3a78afd02b60c7c18d897f090a2f9c5e88487091626ac11a87190a861bdc18c8b1281af04ac68480d6835b25f42b78bd118220dfc3a141a58d5e01ac02a897d0ade2f4446f8c110e8506565c28243173225f42b785ef0e4905ee4be86190d5e056e0458448828f262c4c483bf00d625fc35784590586261c0a380fb02e6024a0a3c98308720e442f6838106fa00940ac84f300ee07041788094825718440498c9c824f150430a40fb92f626141c6812b131600c44be861910da1abc4c2838d091e021c13a827304da260c09380fb130d04ae1be865a81f7262c018897d0d5e03ec01380d903a2017e038805e824f1af40e8890e81f721542c5891d0ede0f3202ac98b130e01544c1897b006225f43678699022903262518afc818f07d4111823f0a0902764c4898504e610343dc809d0801015602a897f0ee101763a4861500ba1db2042c2f70a5601760288cea80ab0e6c1d58bd116221a4c12086fd12f612145f3852d095215842ce875901e20bd402a805d00aa0e6c2428bd107562f9c2968b110d26090437e859d0eb20bd4078897b095215844c38cff0aaa206c0ef8c9d0dde24c42cf85d280bb261c675805d07362f443058c110539017627a83fa80ab01744c3855500aa261c02e841703a2262c68a8d17101e204c4bd88550b1a0e6c10b83ab037a04ac24e8147102220342238391056e12a42b08985010e0d741b283610d0a))) (q (ReplayFast.packedGroup 6 0x1c5c282430482260458880f1059a273431d801900361bac4bd897d09462bf4150815b0c161c2c0258053000601444c28087071a33ac22f8cff130e00d409d85f70be215c4042807900720c0c037812300ba05640828d69074230444c0823f084a179c2c288ad09ce000437184f3117617fc0a786cb02a60ce40e088a50352196468482050386089202ec027016a144c2cc403580f2262c4c0897b000e25f4385805300a22614043838d130e00e4181806f0246048401a8a0d016a144c2cc403582b2262c608839b17a2001c5c282430482260458880f1059a273431d801900361bac4bd897d09462bf4150815b0c161c2c00b80031ad201444c28087071a33ac67f89870f2a03142f385ab0ae212b401385890b0a193c32b8085047a0e1c2e483a1115a139c37188bb0bfe107c32281e7008e256c6bd83590e9a098c23987af118606d41db84ed030a0fc2012c15918220e6c5e88b850486090407882cd139a18ec00c801b0dd625f42518afd0542056c3058981000608fc3ca8571010a19341d081c300ba08940124029806a1a0401485cb01a501e64c18007130225ec4be89870d9e1a6408a40079316041403c8ce9130a0e6c4c0897b058a12145e882c308be05bc0288c11170e1d7c06b824317ce090429785c3139a0bd4003816d130e1e9458889890bba0a743058093020a30441cd848517a2260403c898500a22e1c121824101ae2f9c2e189cd0a5e0bd458885dd053a182c4c387a5131212b46bd800702de33a411c80190036014c01b86790e3e03fc64d8d69087e1d040d2830d023d024e4e580931ad20534253830f05560a2c0f181af049905364c289870f4a35ec4e58ce91ad2110464d87410349001e08280070736020400f801d002e01e44c2898100a2035c5c382430a5e12145e8824117ce170c60889cd05ea1b743af816f058633a44bd82c50472261c3d28b11131235ec2ee84ad0fba0a740a6860b093a125c23a82ab0f5e131c25384db05b622b418584cb1ad2326c1c4874103a204540d289490d8a268c0c6835304010536082898902a609844734079931601e42cd8987052a04141cd8981058a01e44c383d3029a0ce4161897b0b36131c456816f094e021c1c6823904ca07442b083bb00fa04544a786a103921b140c6841d0b42020a03cc105043e326c1cd898702de117c4c18087071a26044bd82c5047207441d5856109520eec03e807900020c8c08a80a313121e943c8848302b226241cd898102f61e946758001115a105c6088bd116221a4c12086fd139a1c2c35086c50bea168457e817307361e94675841718221a4c5e882410bfa0a9c37e89cd0dde33fc17b41738bfe05cc14e867519fe1b8a0b9c0f102ea2e1c59384f90bbe05ca051c1050646004c1618239119a0b041e082d704ee0b3c4a78483071d01e64c38295001204141cd8981058a261c03e823903a2197c04383bb075612ac22f82c3071a077c19c81c10d7a12b41f38079074607240d880a30ee61ebc1a88989093a109c0a9819b0536265a14ac981022a25ec25488ad058a0744385850d03be03560828009071a0ce40e086bd0cb2084c06a407d801204140e882c3010e0e344bd8239006e09cc00081df0672070435e807d07ce196426c857909a22692139c4a90ac222b408a86a10d8a16d420e421f83a204141cd80870d0a087c4c58105073608e432f84ab066e0bfc1808007095a265a10fc105007a0b1411c821f131600f4156897b077a04141c682c3007a1104176816f0736129c1628239056a131413b80690cba21bc251807c843f262c0b782b5098a04c433c86c90672087a003c007020909be3bd8980823f04144e5811f10e1062608282bf0736262c0a0848f095a261c4bd81bb064e0ce4501804b0a8e06241f484bf03a207ca0ddc009020a0e6c4c581410d7a12ac247845f071a251c32d89670746096c13983ed07be280c0bc81cd06561f5425b81c9037623ea12dc98b08be0b0c1b8865b12ce0f5c12b41a3875633fc4c386e30a06345468b805b044a0d844304059931626240ea8059022a068c4c1424d8c1612a42b089870f4a35ec4c586dd0ebe069412687410f1a326c3c287770d9e0a52126c4a90ac2261c3d28d7b0c1605c433a8c9d1936152c05b423199fe18a2112c4a90ac20d3430842238e86115210ec159170a22941d68447057602fc64e421b91761a420efc1df0209085611b81708407169c2ca85e683bf1f743e68988837f05644c18c9d0ab614fc01841bd899204520d2c76d02e1024e082898908fe024c0e4417182b211942e2817081db05ec4be89810c3225ec0c38369031e03b42ab418f930e0d641c681d30e8a11c440787b904ea08244c14189930e0d642478087071a10543a68470830f261c1ac817b12fa186411880ed0aad05ee2c7810482e714ec474872f030d05964c083aa82bf0cbc082415b97a215a20acc0091a51054603481c8801300244c040258dc600920a3cceb12da22cc37f413387c635a2097cce919d60d2419f8738825735a4018410592fe26041d541039ad21b2a07fc01700360c3a07dc3d30a7622842b340f38eea260206ec607105e1efc1c940259176342401240d793020eaa04fc46717a21fb438d809e81ab251c2688576813f255404f8296819f26041d540ab8e5600c2036c7db0f2e13fa034c0870432) (q (ReplayFast.packedGroup 6 0x25f42b7878106fe08cc4e688bd05ea182c2aa8749046208fc5c28485006a1a6c5e84035820a0564011847f13120efc3af8987130225ec003870b0586178c2f385850b120e1c155849d111e1bac3cf8be70af22bf42b78b11182235ec5cc81010a821cec45d83330d220ea4359855b11220aec2548285193900be08280071732261c4c08b110e7e1e0416180231312178c4bd8c11077e0f946bd802f03ba125410b81fb026e103c447814b02d233a4280849d0e9e0a343bc87cb08e22f442c8807b100e200c1a282cd0c76120c1d9867b13d6141c4e680fd0ac212a4258829d0e86182c3a481a50266129c3d783871126223434f88ad0d8a03d407c81ea805f26043ae8105130225ec011847f058626242f1870b005e094401a84a3040625f408685e4806b04140ac89871822001c5cc898116221e0439f8bd1059a273431d897b004611fc37584b1005e0644272860b04a2147c2aa84851af62bf401a874900a225ec4c389810ac212a40464051846225f45c3810d19d21db42e2876911762f9c1998691020211aa01ac02f03222f4460880cf0e8500be08280170102258a011c981130e008c4be875d02f6157c4c240258e5a079a011c98700461e944c2402392f6262c161838d00460f24191826d130e0a3c1ac8087091e0e2c11683568047008c0178025095100be0038023005e1af44c3897b09460e3430c870b0d76179c11f808701b2061c34488070d5a17642398654805f041430c897b0e16076401285e70396050a012c97b0b121614456866b08e6261c3eb83590555008e082838d12f6001c30c898b0046076426a8987091e02541ac8208804704144bd802509460e3430c870b0d7a021c24784d5004625ec003837309aa001c4bd898706b21c2c45680ed0e96217c08540238bce08fc506802306720182012c0350d7a00941c6861912f61c2c043848f00a200d4012897b067600bc456868880a3179c08286bb047e1bc4013808b03a100be0828087000e262c35e898712f61c2c16180e108e603b440981db080e0ce401781c903a2102a01ac1050c3225ec385898b0796072c0a185bf0bce16242c289870cd60972012c98712f60d641c68087091e10541bc40079316001c4be898100a200941c58009020a262c1cd8007130200944be814100a226141c68087006a096c161845f091e1af42a8804b00b2054c1df81890a8e02741f484bf03e6074201ac1051316001c4be898100a2009425689850736123c0a08087130e05e421683390b0e127c09e81bb0d7a13cc1ef83ed0cb207b425b4025820a05644c58c1107362f440038b85048609044c08b1101e20b344e6863b12fa01444bd870b00a602140b2829d0c162f9c353898706b201742518afd0c3200946b48ceb130a33fc242856109ce0fec1d0803511761b2c048836b00be0e6c029898b000e25f44c08051130a261c042835903a201744bd802501220dac1098531000214ec2c98483088e105c05f86230252260a02fc8a51a1208944aa853516522c9c2d885e7020a261c1ac874b021614ec2c984ed090607443d88263130a021c1c6823f0dce09e4248846f00be04ec002819909f616f44c18507047604fa048c1050a760d642c9848303a2260438585610d4e128c30c8087071a071445685f50d8a1434084805504f20364237805f0276177c00285bc810b26042548159131630441cd8bd1000e2e14121824113022c4407882cd139a18ec4be897b010a0a743058be70a2635ec4c4805d09462bf42b7870b004a35a40288ceb130a33fc4c38091019a1b3c3a384e7193a04441fd87410742024c68a8d1700b6211c4e582a1044606fa049c1591af6262437188bb0d96256c45288571a12079c30880dd008d0246082898b130225ec289805d000e25f425186190e1601444c2838d00a612b41cd808708be261c456824b0bce16640ea8699047e0e644c180d910ea049427980d50cbe05dc1e884df0acd021628989870c820a0429e407982b235ec4c4806f11761b2c4ad885703ce011c41789cb0542088c02d8451135101be121824101e20b344e682370dc6140c68a8d1708a2211c250405d92f6217c4c34053820a056405980b1004a35a44c58c1107362f440038b85048609044c08b1101e20b344e6863b12fa01444c28087071a33ac4bd845f058633fc4c3848506f617ec5f3829d0c161c2c25185cb0d5615840e88afd09ce10c41fd8483074200d445d85ff0d96054c0d7805302b2262c608839b17a2001c5c282430482260458880f1059a273431d897b12fa17ec14e860b00a233ac35589870ac2139c1fd898509462bf401a85ff10ea044c082839b004a262c4c0897b0e16172c003897d00a226141c6837b03a210c42418619010e0b0c0d78875051a0b04132898304ee12fc0fc85f91096097c47a884e80a719fc0e08a03027605144138417114a342411289550a6a2ca459384f90dd6177c2f983da806b33fc4c381a30dc60a8468a88471a2d0096003897d130200d430c8024806b006400b898b000e25f44c08051130a0e3418588e9106e260a014c53f017500964c58d69000e25f44c08051130a021c1c68b1119d625ec67f89870e16128c014803502ee009401388690d7a262c4c0897b00a6001c4be8051130a0e3422f82c3130e0dd42b086ab05f6024404687bc806b262c608839b17a2) (ReplayFast.packedGroup 6 0x864338848d0f92046c1fa400f820a00bc011898112f600142c487b1022a1d745e88029170a00d4003897d05de35a46088b9905221f6c31d848506fe15bc11986611402182c021870b0d9e217c3a381bf022235ec1ac8263096a0d042ab853309da0fc2002c105130200bc3ae8029006a25f44bd84a3010e1c2c02a81d1001e075405987c7022a00140208982801f04144c0875d090a001c5cc8bd1052200a41bf897d0fb615bc119866114022e1401a82ef00d61d241588be712f61c2c02a86ab182218ec3058561010e003c267800502b22c4420b898112f6001c38585e70de6128c57e82ef0ade00bc4c58c11004635a45cc8cff04620e840218599008a0e344c582c3130225ec05e86e5011a0ba2022cb270202150439d88bb0d96229468482250d6633ac2ad875f0f4a0aac6bd8597041a00c2007c98112f61c2c007898b0a260352002c98112f625f4251838d13160b0c38580d90922010c2cc86e5000a23c4424830b11d21cd2021c51312f500a600481051302262c00a800f058625ec38587dd0d7a00a404385890c5a260c3678114805300a40e881c10aa214c426882130a2615da01ac9810daa04144c589810c3225f4007897b0e1600a42798009020a262c4c080150c3225f43ee800f0d7a0b0c4bd870b0052154426881c10a62084c289857680530b2c260877c802b0414007802f071a262c4c0897b0e1626244c387a506b2098c3ae87a1010e005430c86a112fa12d43a584830e6213b40e886d50ba201fc41288c5119623240e0824f0efa0b2a00ac105000e2e644c0802f130e1d745e88291090a304400a816517ce1bf429b8761139a180c14e860b13022c444bd857915fa16244c4802306b212ec6bc8c111ad2001c08a874b0ba2232c16c837712aa1d241e181be802b001c4c0898706dd003e4c38007001e00044c0897b0e161e8435085f50da20dba007c9810e6e0414007898b06460b0c1e78265000200bc25f8987130225ec38583590f421a842fa823f03a211ba007c105131621d414683cf08b200540078001071a26044bd80070e16008c28080290956021c01a8105130200bc4c58029130e1d7404384ab079e21d44c182c30646099422c800f00020e344bd823903a2158425481150776197c4a780a3115a060c256897b0e161a8436285f50b421f3c37286b1086a066c18485b713121e94056403592fa18642fa8a0d008a010c0bf844d02fa09f42b3402993021d9c082898b079e0b0c191826510ea260c1608277051a140401a8981010e08e41dd810502b2262c1918b11000e2e64011802f05860f3c132887513060b0413b8c9b1af60a3428080350052041411c8087130207441dd815080532e1c4f48c110f02261c07986a5139a2f4414e8741117a0a9c3778d690bae08c41d081d1020a05644c582c306460f3c1328c11000e2e6458887810d4a273443a8c9b17a20a743a0823913061164007802f0046253c16780a3030604bc5d5876d0e8600a201ac02f130225ec385802312fa186435d8087084a00d40478421142900d608286bb005e072403481d0805f001c5cc802f16221e0434980230a7626244c0897b0b36131c4568d7b0e1630446b480511302166c01a8625022901464c380f30c061a944e68051020a262c3ee86bc80a325f430c86bb0e4a179c035857b022a182c37987490d8a01444c0897b098e25f42b0808d130d01460df85e9041900d60828159000e2e640178b110f0222f4608898b004614ec4c4887519360a9c4c183d3051a1404161837b04ca26044bd859b098e22b46bd870b1ad2179c48380550562074408a8bd117ce1a942868087053a12fc4e6860b0e8218fc0fa8073025e261c0e485d70eda1aa431585a107422bf405d85a90a7d00be082898b0a7626244c0897b0b36131c45683d3071a0b0c3858987006a0c8c132828d0a0200bc4c08625022900be2f3802f00aa074408a86c5097e16842f584e10c7d00d64c0898b0b3600d43128114806b04141618035094e12ac4c08987071a12b44bd859b098e22b429d898907a61c2c2f3802f00aa074408a865f03aa143436280870b42036406a85eb0d62089c0578500806b04144c0898712f6166c26388ad0a7626241c682c30e16189c21485e7005e01542b0811503aa143436280870b42036406a85eb0fba133c0e480050e6a13bc478402f93021d72011c98b0586008c4c4802f130a26042f1897b0e1600d4266851912f900d6017898513021464082802308fe2c440038c1117322bf43b08b8508ce1b840ad8105005e26142478087004611fc24281d1020a001c4be89810dc22f44588856117322bf43ad8b8508ce1d842b78233139a233c17a860b130a33ac3ea86eb0e2a1d243b683fb02b2001c5cc875b170a119c3b0897d0ade08cc4e687490eda2c4467f8987004635ec1d584a917ce040439d8653117634241998691043a0234346402f83a204140038b9913022c4416180231312178c4bd870b182211fc017823f0472179c4be8b8506fe15e42b78afd00a604140038981162200bc11c897b0e160b0c01189890bc608fc2f3847f006a1b840284035806a00ba029c781130e0cd43748b2913821b7c2ae85b302b901464c0857915fa25f42b78b851822261c5cc8715035a2ca44e0855d0b66200c31b4035820a261c608800717322604588873f0472)))) (q (q (ReplayFast.packedGroup 6 0x2d42e580c5162215dc08480d10de6011c6748087041a00c441f883b0dee1b943f883470d2d013e2cb85e8808f001c33a8092808b003c0018005000e26043af89870c322f9c29682b7072208e4220803d0dba304423189cd0eae25ec289870b099a217c57e8665095200dc64e864905ca008c49886eb038e2c446748175016a0a7408480d10087069426186068083260446681d5087900de4c08561011900d64c083aa805f041401e8239072213c4027808880531bdc0184023820a14e415b8087071a08e443c847d0b71005e4c089830d321c2c289885f0d9e092c2e440159302217c34c810f0495003e2428104800f2f4429c40059962000e4c0875d002e2614674800f1622001c5cc8015170e27a405a8bd1000e00144bd8513182200a45cc873d059a273431d84b309ca182c4c0870b0006008c6b489870f4a03cc42f8d7b0e8604243a487a70349005e00a897d000a003c4c080b31316261c03e4015800a25ec00786ab13021c2c059898b0c32158406280150c6218e400b807d130d005e017897b0046261434c85da802b261c0828159000a25ec00384a31302008c6b48c1100522e6439e8bd1059a27342fd829d090a2c445f3801900361bac57e837712aa1d2441d863b0c1612cc5c281010b9e0e8409385610d56005c002897b000e128c57e8c111302006400d86eb09662e6400a4017828e224428188bb07521b2a007c10502b23044014800717321cf45e882cd139a18ec242800512f6260400c801b0dd620ec25980231ad2003c4c28ceb071a021c4c38b11002e128c2b0826f15fa009c5f3829d06ee08e43058955170a1d242548101094a1db41d08015028d005e4c0800f130a261c1c68087000a25ec385897d006e08e425e84d90af2144c2cc4015869a0aea007c9811316001400a8987006a04140ac80231ad2001441d8c110052001c5cc873d17a20b344e6863b1302262c00a89870ed20a74305897b0032006c3758b11096212cc3a18749094a0e845f387a51312155467f838d095a021c242870b002e1864251856115fa009c11f8239046a08f402a85f5170a16242cd8101001e138c3fb88bb102e1b2c35983a8806b25f4163807c802b00d400a8981000a25ec0038ce900461d7c608802917321cf45e882cd139a18ec4c580031ad200dc11c802f0dba261c137829f053a038c126401582b23044014800717321cf45e882cd139a18ec4c08b8505de182c4bd856119d2008c6b4898719fe1e942aa826f1af60bdc00a84a907420ea468484e70d22180445d40358046262c4be86dd005e08e4002803719d21d7c6088029000e2e6439e8bd1059a273431d898112f6000c6b487d1053a261c14f83450e420932017c98b000a260c1c8832c8053001c3ed4005800a26043ae4005800a261a00acce9130225ec0038b9912fa06b4112400598222f440038b990522262c0028985004626043d28029059a273431d8d7b12f6217c289801519d21c2c6b483ab053a182c0208035002a2f4400289cb134604140ac898b000e2e644c0897b162226143d484b1010233fc6088291004600a416689cd0c76155444c84850ebe33a46b480e501ce1c5c2be84e515fa182c17b83a1005e1b7c5f387430e921d542e288bb0d9611ac29f81010e1a326a01ac1a50e8200d464e87ef0d9e104c125868a808304146088bd1000e2e64148898b000a261401189810f4a00a416689cd0c7625ec28983ab053a182c5f38d7b10be1d7c674870b1ad20aac3d7802f098e268c366824b034a05c437c80c30e92139c3634035930a1d7c0038b990e821d2464e8c9b035a1ccc11c803d053d00be4bd885f0a261c2c15587af098e1374456824b005e1662014c9810bba2c4200ac987068630445e8800717320a445888781059a273431d829d0c162f9c0148023002a14ec4c38d7b0b36131c05a800519d226144c0897b0e1635a4289860509ba04242bb824b018a15642d08afd005e268c0b881a509ce1d244be8b87013d00be00380f901ee1e740f54029930e217c4bd4015820a30445e8800717320a445888781059a273431d8005130a008c3af8981130e1b6c14e860b0f4a35ec00a813b12f61c2c2e58ce91ad21aac0e885610f0e272c0b881a50cea139c3a48c9d12fa2e1c289885f020e27a41698742802b261c58880b50162008c00289850ebe33a44c582c3130225ec003870b0f4a26241558459035e1274355801506161adc12b80c5005204140ac81b7130215846088bd1000e2e641488781059a273431d80230ebe1b6c14e860b055616bc2cb8be70f4a35ec2aa848512f635a42b784a303fa139c470863915fa327427485e1170a06b415d83a1044a0eb4281821a805325f434f86dd000215140d988ab022a1a3c0aa86690d8900560828981004600144c2875f0ac202d44bd86ab055612744c587a5131206bc38585cb1386058c45488af05f2176c36e81e90d4217d4362897d03b602042d0811d0cc5003e3a48cff130e008c6b4800f19d61e946bd81bf021e0a12007c159004635a400387490eda1b8c45d86cb0c8a22940f38d09008e18444ad8c9d1af61b3c3104005930e04144c0800717321d745e88485052200a44be8b8506fe15bc3ed82ef0cc208cc500826f035a1d24082838d1316260400280b5095a25ec014897d094600d43ae801503a21b4400789cb1346) (q (ReplayFast.packedGroup 6 0x2c443c0897b130a304414e82910dfa2f9c36c8a01004206b44d882530a5a1d5c11b83fb11760ccc4be84a315fa15bc5c28cff130e002c043838d004e1f1c00f81d906e61024015401f8a7200140078007130204140018159130a021c005897b002e008c010897d09461f1c00f8ceb17322c443c08c11053a0a4437e8be70db228040d689b104a614b43ab823707f622ec1998cff09723424289870b130e217c01b88ad193a00043a384f3022215fc18e8102803f05640018539001e2604003800519d6008c00b8b9916221e044bd898518220a7414886fd17ce1b645008021035a26c4129852d0eae08dc1fd88bb066625f42518afd0ade18645c2870b130e217c67f800b010e0e3435580d100aa074401b8245004e15fc00f802b9ad201e2010c981130e25ec42f800b130a021c1c68239007a015c05b401f800e003c29c8005000605644c0801711f235a40118be70a5a2e6414886fd182227343ab8ceb0fb60a7411b83fb074233fc4c381ad136212e41298d0911761b2c4528d151a2e204c407856b12f5005e00389810046304400b829d130e007c4c1897b162203c45c380370951007e00389810046304400b829d003608e44c3800b130a00f43c1861312f6217c2ea401b92fa2e1413f40178006001c0078159000a008c5f3852d1822118c4e6875719fe261c675823707f600ac6bd801700ba35a41d0801b004222ec11486e30e56345468b805b193a203c0c8801f082e07744c08005000e33fc4c38023001626140438ceb12f62c442be8afd016e2e140374021800a0564001800f1302001c6758c110046118c4e68237005635ec00b805d17ce14b43ab83fb1ad20e8400d898919fe261c0058985010e1a441248d891b161c8421088dd0dd6110c4528d0909722554588857d15fa02dc3e9401f9302005c4c386cf1316002c4c28087071a19e401c8619141a10744bd4017800a001c007800302b200ac6bd802317ce14b46088463139a1d5c675823707f61fa467f89870e26169445d8d0906661a444528d151a2e016c4098607049235a40ce897b002d006e0ac8cff130e006c010801f082e272c16e405d805626244c5838b0cce111450140578c5a16b406f402b92f630440118463139a0414002800302b2003c003898b182233fc4c3802317ce14b46758985048e08dc30583fb00ba260c64e81b90e5635a439d83a1117617fc365802b12fa2e145888057000a14e4001800f130230440118be719d625b411782e3107e03ac2bc89c10f59015e68488a51a2a345c4238813063a255406485348057260408281531316260c15b898710be008c0058985010e0e3411c816f0d72192401e862d08820b5413484d901be0b9c1f983f7005606ac0e483b100ae19f4279405d80061b5c4c3405993021a1a011c77b1301002e4c5800b0046261c4c0810512f6217c289861909ba25f400087dd0d7900964e580308047261c001802313121b5c4bd40239302262c4c182b7001626141c6856100462604005898b0c3204c2011c6bd000209a430e8366801726044bd870b12f6261c4c081050a72217c25483ab03a202d42f3842501662614043838d01a2013c0058149090613b439880710d7e008c2da846d06721e42011c00302b200144c0800f000e02d442f80d10b422bf42898b110d2609042fe86fd182227343ab8be7016633ac4be8b8500a200dc11b8c9d0afe0fec3958d69074200940a38d7b132623e407489550d6a14d2005c0031302041429c885f095215841d581d1016a179c21280b301622614043838d131603442d080590a72260400180b510be03442d085130212013c0588985010e262c0058131121e1bcc01b8d69004600946bd88f90e9a14ec07481e1050e1e8c0b081d280172604082898b056e02d442f80d10b42144c2bb80b3130a021c1c686bd0672102400082691ad207141aa800b020a14e4043838d007a21e426b80650569002e4be8025006e032c6bc8d7b035e0a2400585c7097e054c1fc839e80b3260c36b86cf006e1d8c4c4897d133e06bc3ee816b09ae00fc32886bd0672020c1e081c8804b001c00289810a72000c0078159009e217c5888693048217f437e8c11139a1d5c5f380b519d625f45c280510de600dc11b81f1193a0fec39583a105c6190c012404792fa262c022800f000e000c4c083e5130e2e1412182410dfa25f4608827f0926273403a81d1095200dc00281590a7204144c08c9d0e561fa44c58439130e155415b839100a6123c018883f01dd01164c38045021e00dc4bd404592f63274022804680a3001c5c280f118220a72023c003000e26044c3804f10be1c2c5c2824304821bf430c8be7182209fc26689cd00ea0a7457e81d10952011c02880590e5222b202cc0031302001c0ac8005009e3044121824104fe01d430c870b099a2bf42b081d1008e155467f852b074212a4395893110be144c3af8b1100a2162445683870e8e1e24421811100b226043858513198e03ac2b28793022e0a0a02cc4e3006222ec06e871d0d95014e001800502b233a44988cff0a561cac1d08751034a22ec39086cb064211aa028c0050006001c4c081591822090c120827f00ea1cac49886190e1613341c88055053203443798077041a20fc0184047800a000c4c081590a7204142aa8cff0a560e84395893110be1c2c28987a50c32) (ReplayFast.packedGroup 6 0x14c42d80168023002c00887a5130d004600982b713120b544be801112f5004e4bd8981001604140038003000a05643998013003e009c2cd897d02de262422d85670616054c6bd8b870a92326c6088537048217f4153860f001a35a401a8463139a24c408a850f130e00bc27f885f053a0d6c3958721006100be005847b0181009e0828539004625f40b7898908b6159c1858239001a0aac0cf88b1071e02e4426894903a1007e00587a5130d004e005897b001a043c4c08987011a1a8a008c9810016003408786990ac20e1c0f781c4801b002c4c387a513120efc006845b087625ec0018007000a0414011800b02b2260467f89870aaa30445c282430482006c16689cd12fa03f414e80750a5618643d28d7b13121fe4027856103a212a401b8c9d0e560044005853913020414011898308720adc1c889870f4a2624006845b02a605040138087091e059c15e83a70706102c01f812d12c6146c11f83d90a2e160a008c75111760ccc3218011093a062c00987af08462014400841d08d6241466287c1198d004e4c08023001604144c18439056e0e444c380fd0f4a262400681530956127424d85830a4a1ecc07d8213034e0842008c00b020a14e44c18439056e0e444c387a51312003422d8153077e214c1ec83df07ba1d9425b400d9302009c4c3800d003e0adc21c80db002600440e84013801a004c4c3800d003e00bc11c8139007226044bd8037095100e621581968057260436781bc803f002c003800502b226042a48b990522261c07e86fd118e1e946bd855519fe326c304860f007214e40018007001e00140058159130215245cc88c70522261c07e86fd193618243078be70f4a35ec67f817b003e24c402b8c11035a1294389844b069622ec015403999d20bdc3ed8c11139a0a743958751007100be0e8800b1302041429c8023000600344c387a513120efc15b8439095a036c39980270956004400982390fba00bc1f583dd098a10143db822b0e9e158c3c68777083100be29c8105027208e40f286ed03ee09ac11589d28027000c003800b0a7200140ac8981130e155467f8b99118e0a4407e86fd182227343ab8ce905ee15243d28d7b035a06544d8825300710046082853913021b3c043848f02f609d400884bf018e0452008c98112fa021c1c8895100921bd420e897a801b001c001800502b2002c29c81051302261c07e8be7001a055c0088b85048618f436c8c9d0ade007c4988b99118e0a4437e8757130610e415b8391004e1e946bd855519fe12ac608837f035a0bbc256822112ae26c40e8870f11760ccc0264011930610e415b802705661a7c01781d0801b041429c807b001a029c1f582d0801b002c00181050a72003400380050016000c0ac8539020a26044c380fd17ce25f45c282430c7a1b6464e856f003e24c45cc88c705221bf43ab81cd130610e415b8391004e1e946bd89890aaa33fc255845718220bbc1bf81ad04421cac4ab870f11760ccc026400d839a004c008800d13060adc1c88027130e1e944c483bf09560e940be84ad03021ecc149827b080a0f841ee84b6809b1ed41a58469091e03ba013c00b020a14e44c387a513120efc255883f081a009c4c18c9d0c920e4415b843904e2134c050836307fe00cc054809b06261014319845b08ae08d4026800b0a7200140ac89810c1a183c4be801f126212944c380fd170a090c31e87a51af6155467f85c719d2279439286e30e5622ec23583330d210136279804d00f6057a026c1050016009c4c189870f4a26241df840d08720adc13883ff0136101415c842b0789009e00589870f4a2624026805903b20044013803712f5016608280231302002c02689870f4a262420683bf0d7a016c0eb8059014a12741558387106225f434c897a80b304144c081cd00f6261c367805900ba14c420d850880bb003c003800502b2002c00185391302261c07e84c900ae2e6446382910dfa2f9c3d2898900da1b6450087571af6155467f8ce905ee08dc37188bb06661f7c1d485a5097202dc0d6405b9302261c36781c103aa045202bc00b001e001c5f387a5131201b436c805680b3260421e4057982220b2026c105000e003c29c800302b2002c4c387a5131210341df8d7b0aaa33fc3618267012e0ca4191840517ce33a422e845b0a5a2e6414886fd009a1dac28886fb0f6e01b415486d91012280429087570efe0bdc42286e311761c9419985a507521f7a026c981130e1b3c08a4039917611ac015c3330fbd009e082897d0fba0132011c75f00150086003800f03fd007e007800712fa007a00bc0050006005c005401f970a090c120863d059a280436c805917cd005e3ab821480170014001800f000e14e40ac8987002e25ec289885f0016260c1da8d7b00462f9c2968b9905221bf458887810db228043ab8ceb108a0fec64d89310a9233fc4c28c11053a1c4c2d2872b117634241998691114a1e6468a8d1700b60dfc409860702f604aa005c00f000e14e40028981000605640118be70a5a005c5cc82910dfa2c443c086d914021d5c4bd85130e16261c42f8cff19d62614608829d046e0fec010897d035a18644d884b904a6342445d8333001608fc20e84a90e8e1b3c0888c9d063a1b2c3488d691af623e41b48259031d002e0ac80030a72003c4c08007000a33ac01180171732))) (q (ReplayFast.packedGroup 5 0x2f9c36c8001182220b2000c003001e001c002800b130200240088b9905222c4438182cd12f6144c4c383ab17ce1b6450080170d9e327449881d110be1d1c18c8001118e1d5c3d28d7b13120adc1c8870b001a35a43958013010e00640238239007a077c19e862d0549005e00780031302001c0028023001600444c38b99118e0a445888703059a25ec28983ab17ce1b6450087570f4a35ec42f83910e1600346b484a9115a16640848c11053a1fa400b86dd0036000c0078007001614e408289810022261c3d2898912f61c2c28984a9115a166442f84dd0bea16841c8805507562e641488b110e060b345f386d91402231c3ab810918220a7400b803d05d601040e881df022a075404384530232020c13981c8803733a40214017801614e400287e90022261c3d28d7b13122e640068d69035a011c4d880188023002c00887a5130d0046001800f000e008c0028011084e10b44f8898907a20f3c0d7801b17ce14b46088463139a1d5c1e9800d1ad2261c15581d1003e2e1400b86cf0e8e260c64e8391126200740018007001e008c082800b000a05640068d690022261c00b86cf1306007c00d8c9d1822118c4e689310e8e0f4c4c484991af62f9c296875704c225ec588841b00a20c6439586070051007646682b9009600b4019880b0c9625ec28a829d04aa217c088801d0e56006200ec4af093a25fc4bd81c9097e064c031806704aa261c3c5821310be0f1a00bc003000e003c0828023130200140ac800b003e25f400883d3131212640a9801b130e074414d84a9095a12ac0d78d7b17ce14b46088463139a1d5c0068d69008210f403d8261003a260c64e897b162224c400b885f115a143c0288531040e147439582130a3e00c420887210fee272c27e8816803f000c00781051302008c003800502b200441e989870952262424c842708b6054c6bd801b17ce14b46088463139a1d5c0068d69003e1524367804104c200745c380ff061e2c4407889cb07fa026414e84c50fd2326c055401f804604144c0823900220f4c0e889890932109c21689f1095a12ac0d781530036260c3248391007a00ec1d8820f0416197412a8213034211dc09a807b0392012c466401d9302075c046897a8037002c00883d30f56261a008c0350016003c0088983056e261c3d2898905aa2e142498007001e0014001800b020a00444c182b7130e1e944c482d512fa25ec0a9845b005e35ec64e8c1108c627344988be70a5a1d5c0068d690e56011400cc00b02b2261c3d28d7b03ba006400e85650049005e003800f1822118c4e68be70a5a004c00d829c8027000c00589870f4a35ec2aa875719d2) (q (ReplayFast.packedGroup 2 0x2c0018159001e001c00280111732231c1488b110e060b340008c9b0c12260c2a4860f12f61c2c289800d1ad215543d283ab0d9e00ac4c48d7b17ce005457e86d9170e280430b802112621cac38485cf074230444aa81cf1122140c45d86cb04922294341882f060d00064c08007001e004458887030756) (ReplayFast.packedGroup 0 0x4c589871302))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400042000048000000880000000000008000000084000000420000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400042000048000000880000000000008000000084000000420000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400042000048000000880000000000008000000084000000420000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 58, 86, 91, 123, 175, 179, 207, 210, 229, 234, 250] 0x400042000048000000880000000000008000000084000000420000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
