import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb7d68236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf05d9256)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x20220438861) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb212423809) (leaf 0x124818)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ae0e264)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d432835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xff5f725e)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe3dc024e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc568ab)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11562326a)) (leaf 0x1f63746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3345686d)) (.fork (leaf 0x19623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023e440879)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x110619268)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de39c63867)) (.fork (leaf 0x106a0b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x122814)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x131832)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x148860))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1298a2)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11c63126e)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x202384688a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbcd722e2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13224444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12589a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1d239c53867)) (.fork (leaf 0xfe1dc39867) (leaf 0x13666527e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12222408809)) (.fork (leaf 0x16629451883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1025fd260)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a228448889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe65c5388)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394668c5)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x11862926c)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x4e01c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe05b9370)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee35c5b897)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1358ba)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x104a07) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123816)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1328b4)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xecdd2254)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11a804)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x139842)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb9d6c236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722644a889) (leaf 0x14b866))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf25dd256)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f23a472869)) (.fork (leaf 0x18622c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd8daa248)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20230440841)) (.fork (leaf 0x1d22a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1005f93f0)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14224446889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x128820)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x116e2626c)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc2d7e23c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x5)) (.fork (leaf 0x17e27c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1962ac45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x17e2bc4f88f)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11161b268)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e43b839) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x107145) (leaf 0xd1d9c244)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeadce252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc31853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11d88a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12d82a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1cc32863)) (.fork (leaf 0x15e2b45582b) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10e615428)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcdd94242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1035ff260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16625449883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe75c738c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11a62d26e)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc32835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc658523e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6a054)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12f82e)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2444788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe2dbe24e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394568a5)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11462126a)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x104147) (leaf 0xd55a3246)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee5d53a8)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb5d64234)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12263d272)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb8d6a236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644b889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf15db256)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd7da8248)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x133836)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d432855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x150870))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xffdf825e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16224447889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c124e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1722dc5a8b3)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13683c)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11e80c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4d897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19623c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12689c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc4087f)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x110e1a268)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x10c177) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xd0d9a244)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04262)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe9dcc252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1388c0)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbdd742e6)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdbdb024a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x20238440861)) (.fork (leaf 0x1762bc568ab) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14426)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de39c71867)) (.fork (leaf 0xee1cc33837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca15422843) (leaf 0x121892)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x102dfe260)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe6dc638a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13783e)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10613f) (leaf 0x11f80e)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6604c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfcdf225c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19a2b44680d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12781e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f636c5d89b)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x113e2026a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd45a1246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeddd4254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb4d62234)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0x108a0f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbbd702de)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722844c889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c8a8)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239454869)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd9dac248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcad8e240)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1308b0)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc5d8b3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11762744c)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21d439855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc357f2fc)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17e2dc4f897)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x111e1c268)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e43a839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd259d338)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x149862))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12a824)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb2d5e2ba)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c848))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbfd782ee)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17627c4d81b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf75e725a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdcdb224a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee1cc33863)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce38c53867)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca15426845) (leaf 0xced96242)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x103e00260)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16626c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe7dc838e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11b62f26e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfedf625e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe35bf24e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17e2dc578a7)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x114e2226a)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd5da4346)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0x10815f) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12b826)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12363f272)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb8569236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644b889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf0dda256)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x20220430841) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124898)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10ae0e41a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xff5f73ec)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17a2ec568ab)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x115623444)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc157b2f4)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf8dea25a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc738af)) (.fork (leaf 0x13623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f44087d)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x110619430)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c53867)) (.fork (leaf 0x108177) (leaf 0x140850))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x122894)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105603262)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe95cb252)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x138840)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc31853) (leaf 0x128649276))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbd5732e4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de39c718c7)) (.fork (leaf 0xfe1dc39837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x121812)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1322240c809)) (.fork (leaf 0x1662ac51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1025fd3f8)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a22c448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe6dc6250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x118e2a26c)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc4d82302)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe0dba24c)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1be36c4f89b)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11361f26a)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xed5d3254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb4561234)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x126645274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xba56d236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c828)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d239464869)) (.fork (leaf 0x14624c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xba15426845)) (.fork (leaf 0x1722c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10ce12266)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0xea1942a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x130830)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224446889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1288a0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11762726c)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439865) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc357f23c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdf5b736c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3545a895)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11161b434)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e43a859) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109145) (leaf 0xd1d9c336)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e2644b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeb5cf252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb255d2b8)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbf57723a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d8aa)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3946686d)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac33863)) (.fork (leaf 0x1762b4558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x134838)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1dc33837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xce595242)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff3fc)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe7dc8250)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba36c6a8d3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11ae2e26e)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc6d8623e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfe5f525e)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe2dbe37a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x114621440)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x107147) (leaf 0xd5da4246)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeedd63aa)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb6565234)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x122e3e272)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb956b236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf1ddc256)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd85a9248)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1338b6)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1d432835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xffdf83ee)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe45c1380)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1368bc)) (leaf 0x1f637c6d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11e88c)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e82c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de39c5786f)) (.fork (leaf 0x15626c45883) (leaf 0x144858))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3345688d)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x110e1a432)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021e43b859) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x103145) (leaf 0xd159b244)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb155b2b4)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11d80a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x102dfe3fa)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12e25449883) (leaf 0x1478de))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe75c7250)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba36c668cb)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1378be)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x10a13f) (leaf 0x11f88e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfcdf23e2)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe25bd24e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x113e2043e)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x141852))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd4da2246)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214427849) (leaf 0xee5d5254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb5563234)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x121e3c272)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021c437851) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbc5712e0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b22844c889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x18628c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12581a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x2b5))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10d613266)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d239c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xca12422843) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x18620c21803)) (.fork (leaf 0x14e29451883) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x101dfc260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16228448889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba354668c5)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x117e2826c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3a472865)) (.fork (leaf 0xf21d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc3d802fe)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x87)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe05b924c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x111e1c436)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10760740c)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12a8a4)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb355f2bc)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11fe38270)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc05792f0)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf7de825a)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb2362)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023c440871)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcf597242)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x103e003fe)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x129822)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11be3026e)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d432855) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc758730c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfedf63ea)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe35bf37c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c578a7)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x114e22442)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f861) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd65a5348)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12b8a6)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11b806)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13a844)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c7c5fe4f6d9e3e2fea7b5cf1f17f13da678f8bf69ecf3c7c5fa4f1d9e3a2c5a7b2cf1d16293d8e78e8b129ec33c745884f5f9e3a2c3a781cf0316113d767818b069eb73c0c5824f599e062c0a7abcf0316013c1e7838aea9eab3c1c5744f539e0e2b9a7a8cf0715c93d3e7838ae29e9b3c245454f4b9e122a227a4cf09150d3d1e7848a849e8b3c545344f0f9e1e29627a1cf0f14ad3c467888a4a9e0b3c445244f1994763c647828a2c9e833c645144f3f925a09da79ec92904c93cee49482629e7324b409f4f37925204aa79ac92d010d3cce496804c9e630a441ef4f2f88123cb62b985d89e5717742b185b69e5315142a389469e4f1b4443d883a9e4b1b4443d86f89bc7378c76b4f239dc213943a484de9e43303c3718c109e3f2fc47728bf29e031cc439a89469df724cc117857d0c793bf603680629e1724d41638dc1059d3c1e56f8ee315c13c0e57e857f15fd3bfe576897315dd3c3658c859916353c765858eeb16193c4e0718ab49e373c6c5628ab51e263c6c78b8f09158a3c7453d8a8b153a3c6c5638aa5155d3c4e547896d15213c7655a8a7112ca29ca78dcf1b1e3a3c245468f1714fe3c4c5378f0f14be3c3477f8f031e0e3c2c77e8efb1b32365c4f74efb9df627f277ecefd14153c2e7858a149e0f3c1c5114f039e0628ca77fceff14853c367868a509e3b3c2478b8f151e1e3c445508aa315222a2c53d8a7d14e629ac52c8a4b1e3a3c147808a2b145a289c50d8e4714313c7651d8527146d3c6e5528ab29e333c6450b8edf14313c667808a1a9e132a047748a829e2f3c547898a6c9e2b3c5478b8f091e0a3c0451e8a3f146e28ac5168a271436391450c4f179e22293278acf0f14b53c4e7898f111e1a293a789cf0f14b93c465228ee7148d3c3e5298ee114a93c3677f8f0914813bfe7818eff14613c0e7838f0314413c1e7858f0714253c2e7858f0d1b2e36544f64f0d9df627ea785cefd14113c2677f8f05145d3bfe7818eff143d3c0e7838f0314213c1e7838f091b2a364c4f54f099df627e2783cefd140d3c1677f8f0114393bfe7818eff141d3c0e7818f051b2636444f44f059df627da781cefd14093c0677f8a0d1e023c0c6c78d8d13c93c0e77d89f29e033bf45004eff9dfe3c046c88d8f13cd3c0677d89f49dff280c77ec92d13fd3bee49489f09df300244d2800a9def00244d1800a9deb00244d0800a9de700244cf800a9de300244ca800a9ddf00244c4800a9ddb00144ab80069dd700144aa80069dd300144a980069dcf00144a880069dcb00044a780029dc700044a680029dc300044a580029dbf00044a480029dbb24bc49589429db724b449489409db324ac497893e9daf24a4496893c9dab002c49380089da7002c49280089da3002c49180089d9f247c0054ecd923a002a765c91900153b2648b800a9d8f24540054ec5920e002a761c90500153b06408800a9d7f203c0054ebd901a002a75dc6f7000d3ae637a80069d6f1bcc0034eb58de2001a759c6ef000d3ac637680069d5f1bac0034ead8dd2001a755c6e7000d3aa637280069d4f1b040014ea58d7e000a751c6bd00053a8635d80029d3f1adc0054e9d8d6a002a74dc6b300153a662c780069d2f16340034e958b16001a749c589000d3a462c380069d1f16140034e8d8b06001a745c581000d3a262aa80029d0f154c0014e858aa2000a741c54f00053a0628880069cff143c0034e7d8a1a001a73dc50b000d39e628480069cef141c0034e758a0a001a739c503000d39c628080069cdf13fc0034e6d89ba000a735c4db000539a626c80029ccf135c0014e6589a6001a731c4d1000d398626780069cbf13340034e5d8996001a72dc4c9000d396626380069caf13140034e558986001a729c4c1000d394625480029c9f129c0014e4d894a000a725c4a30005392625080029c8f127c0014e45893a000a721c00709360012720c0070932001271fc007092e001271ec007092a001271dc0070926001271cc0070922001271bc003091e000271ac003091a0002719c00309160002718c00309120002717c003090e0002716c003090a0002715c0090906002a714c0090902002a713c00908fe002a712c47b0011388e23c80089c4311dc0044e1f88ea002270ec46d0011386e23580089c3311a40044e1788ce002270ac40f0011384e1c280089c230e0c0044e0f87020022706c2890009382e14380049c130a140024e0785060012702c2810009380e13f80049c0309f40024dff849200026fec247000137ee12280009bf3090c0004df7848200026fac23d001137ce11d80089be3053c0024def829a00126f6c14b000937ae0a480049bd3051c0024de7828a00126f2c1430009378e08d80009bc304640004ddf822e00026eec1150001376e08980009bb302740024dd7813600126eac0990009374e04b80049ba302540024dcf812600126e6c0910009372e04780049b9302340024dc780c200026e2c05f0001370e02d80049b8301640024dbf80ae00126dec055000936ee02980049b7300a40004db7804e00026dac025000136ce0028023000d36c60028021000d36be002801f000d36b6002801d000d36ae002801b000d36a60028019000d369e00080170005369600080150005368e00080130005368600080110005367e000800f00053676000800d0005) (ReplayFast.packedGroup 6 0x251a7d2cfa5127543fe49880df12b2036a87ec15d040a07ea87dc93309f63f2287cc4b10e4543de11486af126543d610581f4a1e7082c0fa50f189f614c278cc42112753c4e2be85d09e1305740fa4f178ad641d278ac9351cb6398c3904f1b86761e7449c4f4b897e3d3617289369e0f3b7c2554f038e921d1476c4f1d98c60c146324eff8fc2276c3ee50eda1da3bfc78e8f031eaa2bec7838f4d1e963c6c78a8f171e122b6c5648add151e2a947898a8f1592298406289309e2729a453e8f1315222b2c2928a729e272a2c53c8a89153e2abc7898ac09e973d2c54c8aa515593d365528f4d155e2b0c78d8adc9dff3c3459250ed966e2cd48768eff164d43b67aa8af71eba3d94788cf0d16453d567aa8f111e1e2b0c8768f4d15613c4656c8f0f157a2ad456b8acb12de2b22787d0ed154a2ab2877cf49152943b67a48f4b15353d267a490ed21de3c3c78890eb1e3143be86d8a66a1db435453b50eb946e12fc51a50e997c63bbc5f250e7983a3bb460f50e59856424c61650e399ae201466a50e19a62227469950df9aba42dc6ad4f459af63bdc6be50dd9b063be46c24f4d9e962a7c7a690d51e2e29ea7a5cf4b21ba436c7a250dda1aa29e286dca61126201e453150d9837624ca86bc9330afa1a8432150d594e213f453950d380de018a868c93b0e8e42ca867c6d30ef943362b985d6a1973abc7548834a19315fc27e86390375431e68b83cb1a31431641d89d31079430e3b989389d17174474585d4a11324cc09a9088a183070c4994f3188023cc285fc425127542f628d90bb8d4a14c285cc359126942de46c843d127542d649d881f11863a1441c50b391aa205446450b187ca0fbc4a250af87e605641ec50ad92c2066a855c1c7024a0672854cf8b1db600dc07050a78886072c0cc50a5827206ea851c93507ca0c1c16750a1838e047c0ce509f815602bc76b509d873e0e7476b509b87ce0fc44a25099926e202c17450978e5e1ce476e509592721b543f7874711aa422a849c2a3126d424649c877913a61dea847c5351ce214c2846cf730591422e3ba89389fcb1e447f28786a113071c0e05087837606fc6f3908583923b6a841c69512620d9c840c07701ad41fe68b887f1a3141f63d887b51db941ee49c8edd09c63e5c3bd50798fca26d43f34e9f9d3e3afc4a350778bda251a83ac19712ba066a839c3dd13220f62838c933083a06ea837cb9b03aa2e72836c5fb0bee251a7eec7611fb941ae308860f20d31bec76c50678ebe1bec3ef50658cae194c4a350638bb226a42eb50618f5a1e9c76e505f805a24c282ec2e3126d410e4039042a0b72d445b25059973607345ce505791e61d6437090558f2226bc3c55053872a10041eb50518efa24e2735c4f71cd63eea827c8a7208141367348e851db13f7e1c58fdea0971e444d8878ea09324cc35584f50c2e3ffa823c59b208b157c2ab50438d624082820c3d7132e0f6a80cc40120313cbe2038f2ea07f39bc73b8536a07b35147798d469fcb39d47f2503b9dba1b3c3be503990063eea81bc8c3139a232281acc81192540ce6708ef119c5409e6b39026a063264c213502f8c8a24ca816c38b084540ae206827aa05324dc20382e2a00b40146b85027a00a35ba812c87910ee251a7e3c5930af23f1a811c371128940864878920a03f23bc4748946a037406c29b501d926a3ad475c8720a03726a429c5019870e0f5a80bc93708020b927ffcfff126540562b28edca02724dc20382e4a02318142ab500f887610927fec8fd1ff940364798fbb1f9639ec76e500b8bbe1762804c5df0bc6251a803c7a9128d40166b58ef51ad9400e30d86191db140067d588be9fff23d47fec57d0c753fce3ad8ff29ff7178c2ee8fe71f963b727fcc9330ea63f2447b8fcb0c823a3476e4ff78c2e185476c4ff58aee3b627f9c7591db13fc64998645139618f27f7ce7d1d223b727f6c5d11382174a79fc6e31e7d3fae73f8edc9fd316c44e085ae9fa73f4c4994fe791d623c44a34fdf9fbe24ea7f2cebb1db93f8e5cd81cf17393f8636a88d5106d3e667cc89389fbf10e42134fdd8ebe3b627edc9371fb226341714fd985ce24da7ebc61312753f561bb82e29fa7184c7e44fd185260a3476b4fcf80f613a449c4f9585323e527e6c4b30bc216e27e5c7871d5a1e327e4c93311ee18ea7e3cee30c1615742ab4fc5926604cc0e14fc39262081c03580da9f8317cc2fb8f969f7f081c0fc4fbd8dc21e1a7ddc78f13aa1e327dcc8f30e7e1e1a7dbc5931f253ed648488d3113e246a7d9c6630bf21ae27d8c6970d32251a7d7c93b118e277c4614fad926201dc10380da9f5720844118ed89f5323cc49d4ea79d4e206476c4fa7872a3e9622a84209f471ff440089469f43116448189329f2f1e5c7cb4f9f8fe21fac4a34f9d86260c5476b4f9b91da1b7c440886a9f333dfc3bc8f978f363b727cac2951dad3e4e2bc88230aad3de62738f7912713e462ed89bf0ba93e3e22a84570c813e361c583a111ca3e127c5c0fb01fa3b6a7c4c9850c613e1e47388db084d3e16369887b10713e0e39e87411db13e0649981c312f206fa7bfc9390eea3acc3bc4f7d861a0c2476b4f7b92620d9c03680d69ef324c41b3807b01ad3dde188830f1dad3dd620483de9ee70bb41798eda9ee33b84191831b00c53dbe6c58d9a9e3f)) (q (ReplayFast.packedGroup 6 0x206477185790ac24042823cee3103e18648235235847204c2919c37f04d548c61bf808aa45f103413450df88c205027a2c461011143862388278a1ab11bc0964f559eaa2ae486a90e115a13d7e7aa8f5f1e8a2aea81ed03d21bd47d68fa90dea3f340f48fc522da3ea47e2915cd151a4548a66898d22a44f345469052259a263482911ccf71a0d488667b8d04a43f3314782521d994a32da90dcca3196d48666528cb4a42f328c65a521599023252909cc831925484662f8c72a41f3184639520d98c231d2905cf5118953c7e5e08f1ea4132f0c78f520797322eb2902cb971759480e5cc8baea4032db45c051ff96de2e0a876d0ed16bd3d268768b5c9eab3d547a48a969eab2a4c5554f6f9aea3dba7a9cd731edd3d766ba8d789ecb35cc6bc51fda3fa2d1a788d1fd168943b68fe90ed16913d867b08b2ea3fb47f47888f651eba3d4c7aa8af8a3fb3d8459951fb9ec22cc27b7cd771edd40166b49004a1bf356486f51f99aae437a898cd55226147de6a99130a07b34bc81e51f59a5a40f2875cd2b21d5438e69490ea9e83349c7a04f0599a63c127a1ccd11e8540ce667903321c6336a819d03319cd44666288f21a1ca30f27a8cc0d1ea13d666058f589eb730247ad50e7980a3d8a872cf6721ca439c6018f211825439e8738c20a1cb43946174f1f97a63c7a7b6cbd11ed93dae5e78f6aa1d32f2c7b44f67a3e63d9c8748bc922322f62874d0e917cd47ce5d991f1973e47be5c491ed96e647ae5b191e9969e3d3e59d8f579e1a2ca27afcacf21a93c368708f0d1ebe3d5c5788acd1e9d3c367868b1ca1c32adc7a2ca93154d3d1e5138f46a1bb28947a34f6f9ede43747a28d80a1bb43746c44f6f9ede43847a28d7ea1c343746c3503da07a350c8708d38a07b40f46a650eba1d635048708d36a1d740f46a54f419e8234fc8708d349e8340f46a44f059e0a438c66f4f05a06633aa7a1cf4321c633727a1d03319d1436e86d90e319b1436e8198ce49ea33d4486d8f211835436e8738c289ea3439461b4f599eb23d447908c189ea3439c6134f59a1ca30d27adcf5b1eb23c8460b4f59a1ce30927add0e518653d8e7b18f5b1e4230527add0e718453d8e8728c309e3f3c7c7b1911917c13d8e8748bee9edb3db47b1911917bd3d8e8748bec9ed73dac7b1911917b93d8e8748bea9ed33da47b1911917b53d8e8748be89ec33d847b18f5315ea3d6a7b0cf0d1641435686a8f611eb23d4457950d59e1a2c7a7a3cf4721aa436c7a18f051e8243aa8f3cf0f1261479669d910d1a79478e6658cc923c633241b48ccaa3c71fcc49c50778f321e5483b8f96a10f421c4994de387b60f7c0b68de2a3c33b840418062a3bf057487a51dd9dc2138c26f50cd8bba43328edcee100d6018a821cee10142020c03150ad838e049485690aaa08b3b8c82250b3a16624ea77ccef92085408677c9020a3b30a4449b4efb844a3bea8ebd0f70465407610381fc9e4b3bb47924f939dc63e4a7dbcee31f6d3e9e7d3893aa28b3ad449a8eb9228a40728eac5210c0e3c8a8e9c7df13661f9a8e8c1f512fa07e279ac3571dee0fbc2394dc79b8e13f479a4fc790463f1a8e7cee9013d4736213893aa397108449d51c98c8624ca8e3c63f126547163208932a38718f449951c19dde1ae28dfc327127146f677286c2a3773bcc45451b99dda1be28dbcef708e546d606d8930a3671dec49c51b18eee24e279cc57f1e7146be2bf892d027946b627e892d010946ae27e8f34a3533b9412551a78ef224e28d2cee709a9468e7788812a3431cac49a519f8e5224d28cecee30239466e1928938a3330ca449c5197865624e28cac32f1271464e1968938a3233bac2c8518f9dc2018a8c6c0d51261462e06f8930a313035c498518781b224c28c2c0dd1261460e1638934a3033b7c015517f858a24d28beceed051545ee7798410a2f33b9c02e51779dc6155a8bac1bd126545ce0df8932a2e33bbc11f516f838224ca8b6c2e1126d45ae1678934a2d30b3449a5167859224d28b2c7211269458e3918934a2c33bdc48d515f8e4e24d28aec2e9126d456e16f8936a2b3230c49d51579df224828aac8bf1275454e464893aa2a3231449d514f918224ea8a6c4231275452e77084dea2933be423e51478bc6224c2da514593ae1c9a877c899216e20da787c03d096a24d27a9cf531e1e2b4c56a8acb15922a944988103156a2ae455490ef225f2a3c28f8a909e1f3c3c55a912f12622a9455490ef151e02a45485143844a07fa8a0cca720c232a289fc29d05423b5a89ec0bd01723b5a89dc7dd13ae1f8a89ccb4b0bca2d3289bc38f1dad44d677c847c9e5b17747964e8b9f223a2c2f08edca2671ebc3d98946a1d743ac51c4f0f9e1e2af286fd0df1ac144c686f8d5ea25f3c3c55f50dba1b6299286ad0d514e944b63928934a1a70304869512b833225d40ce51298daa1df2893cc6305ea3192869cee1061a434a892cb9b0ca22e72891cca70f3a32a2890cb9b0caa2e7288fc935058e381c164511da1260a7c3ef511b8be2063c76e8eed1db544665eb90f717a9445e5d48bab17362e745c78987170d445631d8932a2270b2c49a51119262035c4b380d4a21f1fcc3f7893505220b1a886c409126d442e49a82cf12b20b2a884cf9d0851441e201910587ba263c1eb51039f3e1f8a880c7990f2a) (q (ReplayFast.packedGroup 6 0x31ac6369127187248fa9d8c43920e94ebe8e189c522294eb6059820723a143b603b8930a75323549d5c6cd106d3d2686e8f4927562ce498d93a921d94eae78890eca6374d24593531d99da206c67750dd95da15ac5774f479e8e479c86e52f5a5ea4c7449a51e39262478c98d8934a7533d848fe52c7a58e24e29d3c51509ea452a990c0a504564c829d2c15d08020f829d1c519097a4a329c4c15b27114e867558eb70f1d417e01f905f23014e7e446888b1db94e761b0836b12894e6e929835523a54e6628c84bd1e0d4e5e565810315913abe7578870a72b0d541a653938d9620da9c8c5150a323b62985c939261624d2865d38d21963f9441a5325926a1fbc992538f808e4e229c6ceb31d521e429c5ceb71d561e429c4c02f2301395e72b8e610a654e1e92983550fc9391e7238e450a614e1629b8e550a614e0e75b8eb123614e060b3822b03e54dfe44c85691fd14df68968eb122c54dee13991a89d5f3abc4345379885610a29bbc5410a7e251a9bac15d26e70fb41ec53718bba15c42ed536f902a45629b6c8f3268d4dae27d8646a6d30bec76d53678bba158c79589a70b714d9603f92faa5e7088c9795363852e24d29b0ce731cfa14ca9afc5dd1db94d762ef85d4a6b713ec3c353598d8a46f29abc07726614d565cd865917393d565528f54a6a73c3c8c45351a1ba3c3c7a3534f98d64d366218c56a697345c4468d189b7f46d46df9188a6932d2c0c38b4ca6334c644995077a0ee468c4a353479f2e41547dd86df09e23b729a2c57310e23a5c2ec53438f3613c43c6534199fa342a99fc65d1db94cf636f8edca67713f488a53399eca3d4a986cf130afa4c3299bcb4b0be22d3299acb7116f13a5649985710bb23a548175333926615c48e48e950bb14cc60948194a65f10e4214532d973619745ce507d994e41f4654532b9cea39bc8d353299d0239e48d34e8da38a3a3488a5327a0a239ec84553258db2397a991c081239d4b6649a84b311424b62990c20b02a207da98fcb4b0bd62d3298ecbff0dae300298dccc924b6332a98cc4f30f1a3a048e253178f2239d43c353158daa2102989c20f04062512988c55922ed4c3e47b84fb21f63a348e2530d9cae1762980c64926014c2e36791a11d6e4142984c56710fa20d2952c9330c964a9274ece9d1d92251a7e7cfcf23114c1e5658ac9260b041c0868edaa60745dc76c53018c9e251a97fcc9f19614bf67328e590bb54bee032918ea5f332c466052f7853e4ae297acbff255a3002979c16703e54bc620083dea5df09d48d452ed9cb6394c29952eb844a07ca72ec5b11cba16da974c9b70b654b9e68092e59a1e3472971cf1b1db54b8691690e3200a47dc7b290271ea54b7e3268edca5bb164c2cb8ed8a5b72de45c752d9a25a273c8af52d788064aea7f5c4fb0f1a3f2c7f58536a5ab139c3bf52d389623b62749c8371d2620fa968c4af1e0d4b3e49985710c964722966ce991d1e4722965c53b135e14d2964c6d51cbf458c72f91a0a07724e47cc8f9709ce40ea963cf971dba1b3c8d952c582ba4b0e1f69072a58324ec95fc43b22994af627b914aa577059c1eb52b982ce101c1eb52b7840608740fc52b5926615f427d88fd22294ace49c84e725094a0693b9280a56315a444e883ca55f02b40588ed6a55b1b6412f8938a55724d41f9803b23054aa68ba897722e54a9e76c929b1e0d4a962ba91c8a5471a3c2ca868aa54344341ed529f8222043c4a2529d91aa42dc85f529b8b42167c76c52998b460f6294bc1591dad4a564a39025112220ea949d08f0a6a398c93b5291844607fa947c59d0b363b62946c4b11e0d4a2e49c84e511ca4a12944ce731cfa14da943c59b20894a1649c86d5249d4a0e49c87ef0daa414484588391cf649da940c83f107a1b4493fc5671db93ad641e8eb5106d49f640b88191db149ee36591bca4f3081c05981fea4ef21ec43e8edca3bb13ac8ee5275852e02c492f527387b225fc1ef5137871a44da840c93104264202938c251235149be01780b102a64602936c93b087642fa935c939087601bc8df52699262084c0359188a4cf04dc8ce526580ee46fa931c7190e3a20da930c223041605440ff525f806205a48c0525d8a26452a92dc36d0ff624e292cc2a5054e3b5a92bc9311e1e494c3f7918900ee24e292ac81d103e3b62929d2530fe60da449c52538fee24d2928c7f30fde24d449883f30076459a752cea31d4a21a2927c9390fde422a926c3eb070e3cc27dac72f05ea24d277bc7f51dee1a647da524b9262462c4af9186a49333ec68650db99e2333486d5247995632ea922cc891939490e6448c98a483319c63d50e5a1ca314a91fcc3f18a5439e61f8c58a1d343a4873523d97422ed28f5cba1177547ce8f48b8a9ed32dd45c54f6796ea2e427a7cf4f16c93c367868b429ec72cac5a151f19e1a2cf288ccb2b16793c86790911918d13c868728f2118a9439687291f11ec63d9c60350e5a1ca31028f8d1f11ed247cc5e651f1a3de47c45db51efa3da47bc5d151eda3d247b45c651e9a3d247ac5bb4ffb8bbe17847fd51e99e9e47a45b34f4f9eae3d3c5a94f579e1a3d5c59f4efd9dc2368c7bb8efc9e1b3d7c7868b2ca477367c6ce8edf008e3f44015523990160dea91bcee1015601b40314fb38d2e3bbc7d9511b8bd6063488d50118b3e) (ReplayFast.packedGroup 6 0x4532a26c9132899548e84e91a8aa43235449d551fa4aa4562a8ec6d51269546e8498f95296a1f92a8cc93b0e7e23cc9b755179276206ca8ac8f31f5d544e3f2907903ee02d4498551187d60f62a87c39726f554366608f42aa171d0427b8fbaaa1301248c0550787f246daa82c0c31dad540e39f893aaa0349dc2b38838a9ff15848bb54fd90f61b7c43654fb9d5e3b72a7cd3c922d553de7308e550bb553d62b69310a8c7236ca3154f3840e0662a31c60328c553c68c28969231953be1c883931dad53b6272949ea9d70ddc1a654e98182463aa73c0b701763b5aa72d1e32441538ea69931d1289535ea6b9123127153866e48dcd0331537e498807121fd3cf69568f3ca9bb32b4a6dd413197a40ca6ecc8851a31447614894b522394aa695489329ba7374c6ec81989ba337446ea8198a6bf17849af54d98c22183c76c4e979d2e3b72991cdb11b5e36a48429322a95b13f427d94aca9af329c1a08ca8a9ab23848b052f9a5f23d0a98ecc63263a3192a69cc6518c60bfc49b54d185fe0c0c4a2531d860624da923d2472639533e3ab87dca99b31948938703126941a637e9068a99724cc279865d299347144de91c6a98f24c4552851f15223d7aa62c15702b63b5aa61c8b71176474aa60ce0b1db552fe4998b85224a52f65c78ba4a977427c49854b9889601dc0cf54b792622a947af52e7a8224b9aa5ac7ef126952ce8378fe312894c8e7c59322a10b071c84254b1926200ec109918ca95f24c40528faca95b473c0e48932a957159441b54a98bba15c42ec54a79aca3e846b154a592664e147468fea9ffb3ff449954a3926613e430b8fc8a9431d443aa8ed8a93f1d5427c914aa93b0c3c128828d26f5526e46b93e0a93305b46ce829900625202a4bc0312305525628d948aa22f2eac88b8b85171d524e896937d25fa3b72a48c1fb12d207caa47c815291b49dc438548b8ea65226401913aa90f23cc859548590161d4c89d548384a20b42a40ced7213e46029aad355265a3b72a3fc3cd128951f6090817ca8072e6ca018b9ca8f724d4889898b22cd51e649a83eb211951de05080a31dad51d61b18944a8e7494c3f15471a8223402a37c691112a4582833d0670fbe1bf4801546d80ee4252a35c98b232d51a629185211db1519e03b9453249d51962b58834a8c723dc4655461a21a10044798872a8bf0a4449b52ada55a1b5c49a54458c12184ca22545d8d464452a2dc04b2051516692987dea8af21cc4df886ca8ab235440a944aa88b5114499545380f224c2a28cee71db5513e82e8fd9221a1b8c434544d8c12236c465544b907226e441f54498c2623d44655447806e423649a82912119511608f81c720e9510e0918194a8831b848de543f903a49eaa1ec93322de258c8ba543b824250e61098194a86f24d41b392aaa4f71bec93d5435926a00dca0ec367283950ce10c8194a86300dc8b3542f806e3b6a9c9ced924aa4e4aa16cfdd119550ae76c8fab0dc21bec8de54298b2a16daa13c81511e6232aa12d1a11cbe3adc76e54238a2a4af2a10c8f522a9507e8c48dd1230d4d7634f935ca83b24d412e83eb2305506e29a89ad0a7150660ca8deb033147be49a825722d5436e07f81011289487e2b4889d0b614b8635292a2a72f227444c83db052224d2816c93b086e40b2800c93b11ea40028f8c93b23e20e7c9cb51f1927610ec8e653979eee49b27afcf551ebe4e5c55a5351887646fa86ed0dd167224c49a88aa523e244e482d51e5a3ca4b828fad1e523e9478e8f1921ea63b4c748f190da9e8347947a05033a3c640ca8fdd0dd23f543a697a90e89eb74bd47ad4f47a1ba3d1c8f78bba9eb34bd47ac520ba5ea482a788d0dd1e213d8686e8f609e1b3d1c86e8f0ca3fb43748fe50e59e8e437497a90e4a3e743747a391f2a3db43747a391ec9e433d1c86e92f51e4231eaa0bcf4721ba47c2a0acf4721ba47bc5da4f4fa1ba3d1c7a74f57a1ba3d1c7ab4f5fa1ba3d1c7af4f55a1ba3d1c7aa51e9a1ba3d1c8f48b90a4033d2490051ff9e9247fa916d1e5245940f68f2903ca3f347948fc50eba3ca43aa871d1e521c5488e98e9222a4434c749104f43a3c63d0a782d1e3198e3c12a09d31d19e5504698e8cf4a81f04e48ce540d8a2a1d843ee540b82c2059476b540982d605b476b5407a0b22ea2a02c7b90f6e454aa01c6690cce3b72a00c60f0c221a842be8ea51db24a6c7268f12a7ff46c44e791a6a7fb1d343a78ed8a7f723d49b7c8d526dd4fe67048edaa7ef16e44dc85b2a7eb101c0b483d6a7e700c48c45173a1ee1aac8b953f1973607845ce53ef926a0bcc01b9168a7db24e403b844b23354fae49d861311ee45529f4c8f727cf13cc3c551d1840e47429f2c93311ea15f48e453e38ad615a40ce53e1902a49dc41e53df9dba1b6c7f253a9a4aa4ea476c53dd82ce4f6e11181faa7b31e6c738878ca7af1b4c76e539f9a2e4e7c68c53d5844a02940fc53d39e8e43747ab913920b54f461f9815d279f0f644cd83daa79b494c1ac87e4a797459c9e4c2ef05e225129e3cf7304e245729e2c07700f2422a9e1c6fd0fde1f7a9e0c931230e25748c253bf896e12b478353bd80e207240ce50cb8b6a17848658edca77723cc22f5081926200ec1b39080a6af112c9ab53b9844607f29dbcc4f126e31bc63893b5a24e315c61c8c42a767)))) (q (q (ReplayFast.packedGroup 6 0x45bca1e917521ee13f440185192bdf4e149a355e9838e066aae2c59920e5575e49b95c10eae0c3c49c8dfb1bfa3b94aeb8f73202e3d347ec910d10165714af495ef126e575c7b98dfb1bfa405c7a68fd92b8a57a4405910d2b82105c6d38da11f3a1d5c1878df71bfe0f442cc893122164cac71d95dd2bcd4cae99589a91e594cae49c87ef11e6557c7cb878d265639bc45791b30e0e1f9aaf7c81511aa576c49895eb91e657b42e5887110fa12ecaf555eda92243dc4799345097657ae4799346abd3202c88695c1082e1d5c1878df71bfa57941e889310b32442c0ae90cd2bcf24e43f788f311aa205444c90950daa514c828879b1f2e577c25985b50b6615a42b59432abcb4434ae08757061e24e477288d52bb64cf42c98ed91262524487b8fed0afa24cc1129391295b13dc298533d91e624e499e949112614cf686690f71f2217849a355db9226400ca1355c591e6202c88695c10eae0c3c49c8dfd1bfe57144058da71b423e743ab830f1bee37f41e895db126157161ec83f507e623542cb8931097a43349a385971c7238f42f084ad1d1616cc87b9491122619aca1355db9272442c3f786fd0a321f92aebc9372b82105c6fe8dff2bae5774aed88152b8a22d499e89312b5201c410389331ba2374ca6f80a5100612f435594ad0a6157166fe8757082e5704ae295d71bfe24dcaee95db102a5794459933d2bc224c2af2c30f127223543ab9426a64701c499155e3897a556aaf0d5a900e2081ca7981e12b2602940fc90f727c9564e49988030d56564a99ec5971dd210742b495d907be4bc488695df291e12e47c895d521ee26f42bf916f1b9a41c2a47d48f24ee15cc99e8872abbf17849af92772b9b1b7c43955d98b2e0fd41f5949b0bc212b42da55db882e0c3c49c8ee52b96576caec8ed90b265732ae5c4171dca3fdcadb95caabbb0fcc0ae9072abb3576449986ab21f5576e2bc857d1db224ccaecd4232b5224c2aebc4171dca575c45c89312bb2573c9c855d9926656a47e39390abaf105c77295d72722182c30a95caabaf0c3c49c88d50eae509aaeac3df25e24434757935f0bad574e1fa83eb219657462ee85b4ab9f38bc71985930abe15dcad255cdab923b62ae5c9332b5224c2ae4c81f20895716489830f127223543ab95c52b921824ae355c98eae0c3c49c88d51226509aae3c933082e56a449855c58c26509aae0cdfd1bfe5702ae1c9371ee6404aa24c9132891570695c8936a92b244ca4a55bf839607144a255b9814a56e2adecf872b6e232a791c60d1e4556ee49b915d12b63d327afcaa51ebd56e61128fbeab6f182c3068ed8ab6b318c84b8c64ab67158c32595b18bba4642ad7d0f70d423efaad6cf731e9951d61b79474ab57421478b55a9839201c4a7951fd978e513c5e25223a44647f4ad38b40a3fb47f45ac55a796962d344c18b38ab4b495498155a38ad21b54ad0c8352b3f278441b559d840a02fc0ae9142ab37150c2a48edc9d0f44341eb4e6d9cda3a1c76c55998732503aacbc07704260652acad10d080221c2ac9c93311ee564627d94a4a83f24c4103941eab1f13ec9c2558d869a0d6c1a78944ab1724ec40a9544ab1309bc8d455878dfa4b42ac2c93b1eee4afa978c39525e14e3e0af938eab0724c41b3803b22215606a3b8efcaaff20e44e8883c9fbf3f7c49d557d8a26145c76c557b926e012c1bb915aaaf31e1c4ec8788aaef3b6c842807529c337446e994e1239d53bea77919caaeb02cc10581f4aae724e43f991a6aae31b2478191bca54b24cc47a8603254a4b7c8e4556f8eb23ef2ab6cd1b1a1633f4ab5d4db2ad3448c6565567840e427c0fa50078f42401aab2c5dd2ac715942db556180ee0652aafcf971dba1b7c3c8555d840e02cc0fa555b8d563c4a9ebc8d524ee4f84a2a856527ad54161cb83992a0955660cd89610339480e3a39202aaaf02fc9c055558ea6200c3ee5553973607745ce51959272464c4b09194aaa311248db554f83ea25ac0fd520391aa5512903d20724062e6c5ce8b93170e261c5c2554da13a472aaa5c8d7106d55263f787470fd1551e10381fe9d8720dc761883aaa8b24ec8a789cb22a5550e48981f4a773059c9dc5541956a44bc7aa4f5198c63194893873712693d6e7318e590a714f2e49a90b127955046812894711be20e28f1d1e328213c167829410a4433c149104f6b9ed63d6a788cf1116b1488e8fe8b5aa823504491152f5a822340a819d033195632fa7accf5925ea3d44626553f9eb23122a09cf59188d40ce81994129e87330c7a1550581825412a27c21912613f6e7ed944eaa374964a8d55019c765402833c9cd20cd54f610381f8aa77081c05981672521508e39d84e5284551363a3944caa2f0e74a8b54638e7e518a932c9390896499290fc3f3243d4e8e2cb93a2a71f028c9c7536fa6de24ea9fdd3fb12754c3e9878932a5630fac95855398c0e139492e525f8532497aa9bc93106aa3eb277ecd9d1df9543e14e950ea93b0e6ca4e547f8eaa508aa1fc75f287d431e68b8d19218e51fa9ffd3ff12714e260579388aa6b181c27584e124b93cee9568f3aaa674ab449482609ec747ec7b154ed8c0253b29d7d3af126554c64799152a9f324d414890b1236e53e2a97c8f722a154b670a8944aa570e5c1cc8ed6aa5318248a75527816e463aa92c93b213a) (ReplayFast.packedGroup 6 0x197c32a84b12bda4caaac9d1fd11e62ec45b08b7124022ce47888b6b16fa481c78f920b28a6081c0ca856b283253cc49c87ef1a4a31e4a539123192e321465c8ab52a8244bc401939123f641c4ac995e1168213dc82c81cd1e3a2d5480d921116d240d45bc9217172a445c5de8f6d2826316c6378c7f191e327c658950d1e0a4ce45c390cb20b6437488c8ac9164e15249ba9282a8b305749ba83d911365162af6d1471f45432e8fe8d091ece2e945dc8f6b1886315c6358c7d1916326c65694db25ea343c9158f69247a43a491f92412486491c67f8d0b20794ce6355857d0c8d40f668f90e3207a401499c902722623d0483f8d1a9bd7514c10381950ad653cc49b893525e2414c44d85991bd622f445c8fe1075250f4a4585190a3e3fdc7df81a1126537ae49a889b0ad61fbc6f590cb116622dc7f083a9287a15fcaf680a52b723efc49994cb21ee399c9f28ed90cb21bf4a4955ed926a1fbc4019391268641c4ac984f71cd607347e5901b2af21da49af8f15109e46449a353c3917222d449a89372b723dd49e189330bba200c99554938962524a865c9352b7b4e44a454e679cce3ffa833c30f1b4e36847ce95d7126a1d5c77290669bd715ac7db5067922624e43f790672bd53c766318c651e3a4da2af5c8d5284d57be978897b20a5379618795d7212a24d2aecd1730b69419e833861928d13ce62ed85d9097e44348ad5071a7223b6437e87e4a35716e47afc9a70b6d3dd605285e109663f342da944f11364f540fc8f75126643dc98653c3814a56e44998ff72786392c7df90f71f2147fe71e8e41258d516640a8fe0ab8f1a343498946a89b56fc78b55a9a4a61fbc95555d7abae24c2af3ce4927ed45ce2ef85e31f4537de7768edca5c3244c30492e0ab8b4d0c76e55c99ba2537aaf2c07101c1575eaeb84bf126e570418789391bfa37fcaf28e3b1c7e57241ef95c5221a4332af2c9371bfe5774187893911aa0c3c3ab95e51bfa37dc8b989372bae37fc1ef82dd2216105c978910d2bcd57261fa83eb27ad45ceaf288f30eae0c3c49c8ee507ea0fac40a91731c5e15e4ae4855f2bb63fdc75a95a926be200c9a1517387d641fc67c83f522e62dc4af295c122722c9ca2688f32bae12fc49b9127189e105c3ab830f127237ec6fe95c70bc24f5c7748f7328b244342008d092bce30ec8ff86ab1e25516684c9346ab8f20548b995e5289a23ccaeb84bf126e57046d38da11f3a1d5c18789391bee37f47728f910d5656a448994692bb6232cae393c30cd63dcc9fb8f0f1c9251648b451ffa3fa570459c8f1116c22dac8ff8f6116822d545b48b7f240e2de45ca9117241234946d38da11f3a1d5c63c94a7061e24e48918c97190a32e47728933170e41645c78ba5177e3db47ac9211206a485ca7292252826316c6378c7f191e327c658950d28e2343c68e90e3207a401499c902722623d0468d8d0b19fa536c6568c9b191631f46358c5718863dac5dc91eb17623da4a34905b15223d7c88c55a992665704af295d7097e3e4487b9173289a23cc49b84171b4e36843ab830f127237dc6fd8da52b7256a47b98803268e3b9c7998edb00a2437c7a291ab20e215fc79c85d710c20eec3c8879d22f945ceaf295d7126e105c3ab830f1bee37f46ff8ee522e60f7c978910d05ba579c88551739f8e24e44019173127223cc2b48757268657628b9ced92b6e508aa26c8f32bae570420e84170eae0c3c49c8ee52bca51344018daf1b563bac25f8da11b4a45cc99585e10d563e428b9c9332b72071c799934700a217847a28f91235645caa26c81511aa3bac47995db289a51247178933038e41d46f295eeabab178425693f6abcb575c25f8dfd1bfe16642cb83d710065792aebc9372b82107420b8757061e24e46fb8dfb1bfa37fc77295d712622054aea85950b32165c1eb90531d0e57ac2e588032bc957aea4890f7100657ac7f655d5abaa37ac49c89372bba3bacade8de720ea15a48658815127223cc49b84012bda200ca31932aa1970f7c1fa83eb1006432aadec93911e637ac49b95dd1dd656f46f8943d29f257b4aef881528c5577e401932aa9f323cc775893707be456c7a683f507d6200c17782b305724cac86582070abe075c0ed94f906f24e44355958eab7b205449c88d520ea15a4ade95df12120fd41f592b1219621e443b8fa30d2e177c2db55d59266071c499881511e637ac49c89371dd641d47e395ef0afe04d4a7e8803102a23544799343268e4d7c25d95d51f22175c9589173108a13f47dc533d9ec22d045aa8b6916f6416cadc9541223157b6886893911aa2054a24880307a257b499e543d88020f226f5c93911aa24dcaee8eeb0ad637ac6f288f32bbe0fd41f5943d1006432aa1ed16f287a45d487b84fd10064d0cae992ed268d432e2be8815218a23cc46a932b1c7217848658e53095a175c7fb88452b4a13e47dc55df902a23cc49c83df25e24434aef83df221a4bc440a88f3127223547e395bd2bde518c995948f0f7257c2aefd5df07be2054479893911aa15f4aca887910ee518ca798f972656514c40090912362443c7cf882d1e1e177c2da55dfa2de57bc87b85790bb2200c9a195deabe3139c7cc532b9f2e557c2798fbaa8c715f41ef910d1c724c344d495d4abdf45bca1e917521ee13f440193912bdd56f647995bd28c6)) (q (ReplayFast.packedGroup 6 0x5ad68938c38ad674b1c4d5903aad630d6c8db56af889e5ab621791ccad5748fc92056a98d925102b53c5ff0c023b62b52ce391f2e13c481c56a3926a0d648c156a18da62102b4fc0cd0196460ab4ec93b061640b2b26cb9b2c9a2e72b4dc6a722ad5a6625f9180ad2f020476d569582464672b1fd63f26bd4d6636e9358a2ef15dc8bb4e8b9e5a3b7425d8e8aacef0724b3b56938dbe4152b48c5dd0ac616e29f3c79b27cd5a3e05f92eaad1b3e84aaf568996725a229a7cc4f126e24d461d9127269d5a26a0b9688ad1708740ff55eb8e7e57aab44d13920b54ece6278937188a315c9d956879012455ab42c6d521155a06b40919cad0738ec71f856727c15a060d0819aacff1b4cb16567d89763b72b3dc1212b3159e625e8ed8a1bf2e6cb258b9ca35f475c8d790df046959de04090c0aceb200c3f4567389fa4302b38c1212339395672a8e610ba94afe49d830b257d4de62279378aa5b080410e81fa9c2313ec47e9578a3ef47dc8135113a306444c708952ca76f10149e45651927610ac22791cca96f200c3f2512fa25e52dab27d64f2ca24eda9e9cb61225e4f4a8f2d65123c94906b2792409e8f44bc5b08f46a42b593c90a5035ac9e40d2786d12f1e1943968978b6121c947ce8978b6123e547b68978b6123d9505e8979416a82b44bc5b094149e9f44bc5b08f4e9eaf44bc7ab4f55a25e3d5282dcb6120b547a65b0912f23d148065b092009e932d847a48b6d17054016b289004a04f5944813566fac9e31f2b36cb6116d559ae5b08b68acd3593c63f56678ae621f4a7c52df8c964b7ab32c0332475598e49a835925553c865b0964f225e313c7905661a0b22e12744c9390daa3a1476c8f031cd24a12742ce851d1220da777ceef1289597e956910aacbb2e9c5b88f68acb7529cb2cc8d500ee24e28f5d1eb23f9595e01a918caa5324ec46b9528acab048c9e154c1a16e0ebc36a883e9baf375c6e194c09bdf37bc0ce55f38daa57cab29c129278559466b188ff1ac9593e63b875718f1445e5ca9116a8b7516c49b564d8ca2074c499564b83c2077476d540792662e1c5c99406abf724ecafd91caac9342148955647a4b624d2b22c0712255590e01c82f328f5590601c908cac7f16f42e18eaeac7b1f3c3df9050ac771f343de9050ac7351c468756379c8238f493b86df28ad58d67208e3d24ed58ce8f39182ac633e7c828549786ce525ab17c6232c3558b643d883eac4f0d9cb13529782be4a5ab15d23d21d151e649a8edb006e51e2b14c25d22d5589e01b82d0ac4b44dca0483d8ac47421476d80750339588643d944aac3f3aac75c9456ac3b2e6c0e88b9cac372dc482c8b7929795866112815d041602940ff56179d5a3aeca2b561584264ef2b09c6df28ae3aec82a561195962b242a6854b128d583e3c589dd0f115836aeb83daac173b64a5091bcac1324dc203829122b5581e84992b9126d581684290c0ac0744bca5b4deb96f62e3c6f55601a826316aaffc685176157f6a298194abf7266485f55f98c0a181c76c55f79ee607649e450c39272430c4ed91b0abeb0e2c96255f392721fbc82853a38dfa4e8a887c7c70faa14c2af8c3eb07160f7aa47c15d2b4b0fcc1ed55d3a1b64a7c29a529182ce4a42aefcf970f061e149c254f990de27544384df19cf24242a31c16302d23e72a49c56521894ad649986ab25694a0e1028f08a1bb47f45d28bb8a197194c8c855e1840a07f2af6d5ed22a93dae49893c12316494c9e251fda3fa3daa874d1fd21d13db68fe8f6ca41347f49044f1fa3fa3c7a872d1fd21c93c868fe8f20abdb271c8a94e67a16e454a7bac367127156e60598930a07b081caa7522b886646da835c6fd20d537166e290d8a67b04ec1e452e7840a4a42909c40720814ede6218c5d276e483463f9213191e485c64f94e519624894a8692e723c94ede62e93b6ab9724ec489875322a94cd65d49117224a4cd2aa0ce7b0ed21d9ca1253c388960652a53d0b711ae0652ac9d5d707d64312999c3f302ba0f62979d3dd12d24bca74ac9331d2a26c49994deba0b22e92ae0d5d707d620d274bce5d1d2e16daa2cc435236d575e1fa889b1269419e43489e110d537966f2830f20ce37fc20e8da71b423e74aeb89350eae37f477285691272139496e8f870fde5164ae08fcd0c423e4c83855c19272139496e903b26ce18ac2ee857310fa4642838c80320e1419e20b8de528a624c48338207032a15aca798c4f126e575c61c89352b8210746d38da11f3a1d5c18789391bf637f46ff8ee5227237ac47995931dca37fc6fe8da71b423e7418789390eae105cae095d7126237948339453040e06542b58e6925ba529c05291df2785529e8fe88b91dca37fc6fe8dfb1b4e36847ce830f12721d5c20b841d2b82575c4988de520ce37ac6848c3917622d845b89201167244e47888b6b16fa481c78f920b28a6081ca0c8c4f126e24d46928c79294e448c64b8c8519725504a4585190a3e3fdcae591df12662e1c78e8b27267a41645c98b8f2422446488b8ba5206a416c5de8bb9242e3da47b68f6b247a504c62190e918b6315c91f8c6f18d6490463f8c7d2486323c6459247193e326c6588cad2a1a536c78292f519fe343c685922b2079564e7db95eb115e22dc4849593014a56e4aa791df1f7e24cc2cc90f71eea399c9f28ed90cb2) (q (ReplayFast.packedGroup 6 0x381cadd57d59f1643fa9fac40727ea0f5cbe9c1631dad5f461b890b0af9f049c83a5275809249d2be6c1670456551abe5c38b07bd5f2625987310e595f1e5d28f6c9bef19646fb964aaea7326cba95739926623f4b9c575fa8265d7abded6032f795f166e98edaaf87427caa357c198de59a2bdfd62b224a5d22bdecf632de55476a8e9162af7757d449b57b3902a5ecabdcc38b25855ede4139162af6b24cc2be930d1d5f445475791c8af6724cc47a857d1ffe4f949868eaf9ce63aba88dd32d27e2446abd8cf1d1dd256d2bb6d76d19615ebe21c914caf5b3e5499957ab89f61e32b7dc937189e449cb7d57a99f2e17bc8805157900223ec35691569eb30a6c7ac4eaf90e23abc9668edcaf4f0814aa75545a4aa5512bd2d3551dce437a7b7c29726655ac622396b0a00b40147b7524f8d92493aa24cfab28914b3e49986a10bfa4b3abd1cf6d24115e8694b83d8af3f4c9ca129050af3b3934728955aaf3732b47a1570b814a5c2abccc0a729d55c463529710af2f0574aba5795909a174abc9d53f18b55e4673f901aae135c24ada578f843648aa967c9330ae2192c96752d58f364b526f8cdf123855e360ae955caf1712ec2f685d29e271a842d084bd1e254c0e94d9302af1337cc8d75787936240babc2c1592ce149ee93e927b1db13ab67568edca27b44f4a7557838ae24722bc0c8d52ea159ee0ac967aaeff08140ca5717a9ca5c5abbeced924fa158441b577b82ba4a0c4b5971aaef3315cb158c44aeef1b34a205663926a0a5cb3157758bfa4b7c31857738dc24a6abb8d0b711aa45327a9c57d1d5d3d967b28f52aedf1b7c833576daeba327a967d02f13624b3abb5cacb2b362b22bb4c5e70bd2251aafed091216e57f2b6fd6df29d15d9e95f899d201d5d964ce914caec70a3ca75570b84160544b8557619eaa4462bafcc5b2ebb31bcb36575b992e490a807c30b201d5d6643e8fe4a7b705449ed5757887601dc0cc575595964a7c56456ad889a5ab2ba9ccad1a1e536c97a5751902a51228bcc04122f15bde5b88b791ece5bdaba7cca119615d3647d9686ae97313c91f574996e247b4b15966128295d1e4d591b2abef57dc0eb93c8a237446c5a556ed82ae5bb2ba2cd1710fe3462ba1c4bb0ba9485684f89309eb30c4c9bd504ba202412aa77cda329dd56066d18da52b0155c637d8e372ae1573e71b86152b9d52666d08d9f293148269048f589e3f3c7c7ac520ba412482a7aecf1f241540168028f5c9ecb40147b25669acd24852ba0d669192159b6b348c8e9e233c44b365223a44659b27b6cbbf1ed959ae5ab966aabb71d4caed5721ae4224eaaa6d54d12755a16b428938ad8b5b1449c56afad5e24eab21d6431269525ea4b8934a983226ca6051ff9c8647fa970c51b25c1540671f9500a407480c49d548586ee52129ddd3bb12755bae3a496eaa9ff2064a7f523b814648eaa7ac59329e943a630788190af64a1a79bc56b1e6d5c1eb83965c9bd737acb2e4e6d9c9e39b2b32c15b2cc948f691e90e8ae7f24cc30884f90d423ff2b9ec0831dad5cee25d8534ae7315eca2e573780d60652968c4b925a15af60359042ae0b2b2c5649705260d5be65658ac92df24a7cadf96bca8bb24cc27d945cae6b5cd476e92771e4e3a0ca7c573590fa15bca7c573388724532b98ccb1192e327ab97c26d2351478603791e0a3cb01f48f252e782a24b9aa0ad41521d15cb6350972b8bfa1a2ab4dc8f92d355ca65d291eaa5f3328497c5707ae0e37aab93cc9719355b3e7cb92772d9e3b72b92d0032bd55c8e2b58194a3fb3b7477690849e8f3d1c8fe5721886e3ddc8a6571fa4ee21cab8ed0ad087655dab8dc20503f55c660e68198a66310e49985717aa1a4b966848cf920fe4b92b8ad05b1ecd5c4e3f9836721215a9671f96a4a47b47cc82c923cae2312f42e8570f89ee406ab67c6df0da646e29d7c93311fa13ec355857d275d59be636966eae0f5c1c5d2534fa69e5b3ab73cacb15925b9c983570d9ee6442ab32c0bb2cc95c2e11581fea03f2b2c564854b0a9a407ab84ceeb1e395c1e8928b86ae035c0487457059dda566a93fd27f21895c0e97a8d0eae03409c91e54ff8bfe53fab7fcc3b126a24dc62791272d555bf684f90f4adf7315cb7456f99596044456455e1844a5782b7bd65d20b22e92b7acbbd1ed95bce5aa966aa2ff45fc8c156f1a66e4d52b77c2ed23dd5bb6090940ea237446c5a656eb89ca4e9ab74cc6b2cdd5b9e775959aa2ff0b4c8bf56e59e5249dab71d11920b545c61109170adc31fbc8e956df834606729d3c601274d45f6176917cadbb15d443e85670c964642b6dc19712e20662b6cd05b16f5409e82d8f689ea3318c6328f510e66251a898d131204d5b5e6228c56adab536c6218cad18ae5b4e64d96d198d65b3eb378c8aa7674eccb37568591aa5a129a2d30d26895b3686f8eed26a959765bd8b85297e2e3cb2e56cb99365372b64cbb923f95b1e82d8b7b171d4796033918ea9f7111c4a24f33897e3cca9a2d34529f54b96912947125ca4792b62c6d511aa4c9ab61c5dd0aca16d2a7fc57b29fd497e02280a324bd5b062788fbaa47700c491d5459842e0dbca2c56bfa83242a28a1c0a5040e450aac3c4b92b0d5af62178198ad773e5ca8556b99db254e627b9538ad6f4d1c9a18e3d1d1543968728f212482) (ReplayFast.packedGroup 6 0x3b5ab51d6a3126a6044c03c73b1cc95a8e49a98110e764bdc40d96a32f9a4bdc1cf839d255e206c39d89350fde226436a8407100655ecc039463068e3e7420c804923024aa481491e70e724592c03c73b302224d43f7851b10061fa4b52839f073a4abc40d88990daa601c9378e98ad4724ec46a97f9229e186c79d51618d264582c08d8111266244c49d96a3073e0e74afb8930b0331a3c2b485b6b02f159443e90c4abef059cafb58159036601c80a92770826274c47290c52a6647f68fe8f16abef427c1119546b023101cc088167272d579e7dd8fbd0f321e548808ed92b8e3f04af35811936a5a8c40d891312760e2c39d98110f8e24c4be694929fab3f54afb5811922624ecb51838b0e76206c4da98110f7224c4be69492b023604439d880320f15dd62739774a9271a8ca4958138dc64262bf6d7ed2f3d603639d88032fc144f639d88dd0f3257cab51d8110e765a8c40194b4ad47101c95d5777902e5ddaa5ad093052252d483c54ab8bc216d2c08d811122624eaa12c9350daa2354a8e942509624954a555811853e101c3eb87c325ee0e7cc08946306963e749cb80492302479ca8e92751261604649892f7073e0e743e887cb136a2444486829f2fee101c95798112bae26e49cb8899112205542cc97d3126a5a8c8859609227a479c16a82f505b65a94c06893326ca570c77596cf301e13f48ed58118fa24bdc40d838b0f960a7c203957b2025603e9c290390d3a4402c06c6a309f614dc81c87990f2a3a7cc05d5c70b714b269648934a0db1e648364dcf9b9e3b6a9f3c8fd27cd6026aeb83deb00f49dc80a90c5253a15947d096939f2e5a4c76e55a391ca568ac02c93329b2517280ad277107a59fc80a5803a79242c48b55801913215a47f055a39132568abffc535211e5b92a70d08529c23b6abfec3b1075a41d2bfdc1a90335551649d88d52a895fe644c855f103e3f82a97c93b0c2654babf4d085021656fabfbd7f72fd2521abfbd7e9122624eabf9c1c72fe55fd6021905cafe70724a3c51618ff24582bf7c10b1db53cee28d88031e7541b63ca8f97096641b279dd0692a915b4ea6d96d3195948be0d6912aa90f24ec39f9486a2c3242c4689160a1f324d437e90f8a4732514adf8211033138960699418ab831cec96a559fab3e5702b04d2af06b20d328c2d10120a953b629094ec9ccb200c28d913aa1c341a4a1256b9abae0f7aba3d03b1f2e5d1a7c1cf832d715f4e0b497d2ad1b1a3ca194fd583be076c76d52958bea4402b56c3952d59438e69290e2a27b0d6489e53258abe3c9c76e506da0da16ca8e3d1c3238e27244994dd99bb2345a700c5230a4249eabf4d7e912614aa6a998f97009224cc14f8fbb09fa13c49548edd2d9e071c0e48eed1f6a3b6c82f8345205154ce2b2887d10755d8e27d8f970dbe23f43c952419f6a5b3ab25d64b20e93a3e2b28e8f10695d2eba59240aaf723f487484fb0d4655e47de86e32afa55eca49c4fb270a23f49a194929d3312cc7ad9164a9c301c4a7057e9a55a5fa474c881b1bf20e541c5839f255e5d8c49a88990e76200cb5295331c021a7435493250e765a94401838b126a22643f7881b053e146c203926f20721e643ca92950abe15948348f971dc212cc84e916500921ce47ea8f5aa64b4c9493b944b218a4a742b2968c9c035fa474c838b2ec624d439d96a51006226440d829f0a36101c700953b2fd1380649984fb11fa55e4371957b270a524e93b94931fd554ce14f840706160d1c7ce95330092099c70090e11e7e456a937c9350df60e2c44c881b053e13f427b91db20d24a3c84e855f02d20124937883b230249dc8f391651cca16d2bb1ce99073e5fa46fc92af053e146c203835924ea42747ce806b231e5d8c1a684fd10161cec80986a311fa5fac29b93852af23facbf38eeb05623dcc0839184a02754ec4994ec3a77e3b6294ad295112e4a5447088369d334bdcbf44e8f9d1e3a648e157f189ee1e1abf4c73b2fd243dc28d92ad080e5fc41488ec3103637e41c596a51006404c47e84fb2fd640e4abc86e32fce582470382ef1c4a03e491c938506fa49dc9178f3b2895404ebf4822312653cee3b78f3a9d875fc4bf490f70a36200c76184fb2fd60a448094ec3afd2088c49957f1926a1fbcbf89093100641e2bf8d7f1080e3b0abf8c9350fde4ae4849880320f15fb649a89db0e923c0c83490f8afd31cecbf451d589f623f4be1cfbd1db15fa6bf48df9073e5f0a761c8032d4a0e2c40d851b255a24d43f7913b121a24447618ee12a1613dc8ea909d02d20f6cbf697f128961db495e86112fde24cabf8c935113249dcb7284b30a7a39648b257ef8f2e2264956944b298220ec3b78f170aca41ec0e381c91dce4e14beb8edaafdb1e54488890d0d3a19dc812947f0eda512a761c9350fde41e437d913b12222264bf0928f0abe4314761887724ee12cc8b28e650e62571c2dd56e590ee21e4b7257eb897e012c29855a582aa5692bf4c51b2572424c14889350fde200c3f25013880e0f7c15784fb20261b8c47e8786afcf1b8c7a657e58dc6570abf1c7651f2e159441a57e18fde41a43f254bd96f252f4b64545987de5162befcf6322725bcabeec6a321e15f0e0b397c2afb73eaca2057cd814a5f32700ce011c0e0baabecc89d07bd5f3e0e397cea62315bc98857d79c02))))) (q (q (q (ReplayFast.packedGroup 6 0x24d41489632ac8761bcb214f119e222d2c9118f61164e26045a658359266240422e5631ac6224e2c01c29130055fb6bf68938a6d34da449b583b9c5e60ea93ac28f24e95f8e3b197e2ae8f5d1c49c4f4f9e9e60d2a05cda1281561567a79854afb738d4bed58cd92760c2c8e55441902e5102876c68f21d95fde14897f6a96b0a7ca5a56adad5a24eabc7c36b2f1d403e807893aaecf5d9c49d569b914a5a6ab54c73d2d5157ceaf98938a9df367ca775031927640c48e554c9a99224ca81bd0371275410e1889042a5f7028497d578792665e1c8e45161913e458289ed13d127137de32e8df6a71f0a849c74f5987363d62a9cc7412a7155c67189570a5c74b8c6535531aa6224eac65c57f02fe175ac64cf0f231154d6a9a8ed8b18f42dc46b9659287563161eb897b07bd630e85b88b1229963062ad957eb17f205446b9280b17b0fac78558bb87d60f7aafbc2092bed3d0e7a18cad195e448c6439242b1734d7c7c858b7914646eac47d88f127162d640a9530b1674ab49e258b1a3f65f7cc348b2716822ce420395a4b0a30cdcc2858af8d4a12ec29a8e611f213e867d088b523955a060f281eb2d014e369c68edca6b723f49ad58ad9dd64502c55c8450f0d62a67269002b14f4e1476e58a5a8120f5ac51c56b02423fa2c50c8f30f21627e19b9038b13b206c84e893b2b6e453ac4dc93900ee46fc8cb94191c125382c0ac9311b7e6052c4cc3f12aa1625e0378194b12b4ab48df52e39952535c97158938aca4f82b21c2052c8655da85dc4bd0a2e42eac48c93904ba4992c47c251237d3aae7548eab22bd3f2630a90f7044a15dc7e4588d92720d5403691beb1171e848d1588984a2543ac43c3f328f554bea97893aa157184c30490ab1265621628f9080b1071654ab258818ad2235c75a5605ac0a24cac3fc93b12264fae3a9952faa5e278c9f5587da4aa24eac3dc8d722b161e60b1839f2209548ea918ed6a08701b482158778ad2235c41e5629926a0facb14587580ea5b6ac39d727196561c62af8fb6b0df0814856586dabae0f62c35d0b711ae4532c34d1392de5619e2cc83d8b0cb0e741cf96fcadc72ce459391392dc55586103843b2ac1618e21d9418b0271e34c09878ab0c31e8c3d58946b0bf38c47168e2f20e161767d088f7239551063659440b0b74434af85859a7463f1c76c58579276180c47a8faeadef448c6435589849a5622b83d7072ded6156c1a96c8a84b24e449a87ef11aa2264af996c52849614e03b8930a1db513c8768194a467095c1684f3d9e6e3cf4919812eb0a30cfc858584f90063ef2c26cf731fb544464988367006244428f3d2ad04aa09448f38836b097513c0cc5641926a0fcc6d48dab2c81612617b95beb08f514ca0c577f8ad65dfac22c2132ac1552e2b4954aa8571d4ca155463a27e518a97dc07d25f5610e9648edcb083235ca13c753284d60fe43f9454ac634404b18583da21a10042bc8868b07715e4981583984264214a70812520e94666498807306c204148c6540ba8165422a35c93928d64662c1bcb79280e2e5499a5835ac0647ec5a096f316f647a4b838f46b06716549b3583186aa5e62c17c60722954c3e49986a3261d60b64258d08b0570f9c1ed565d9eda450cb2e5415970e50527afd0090b2a602cae38f5eb0171654804980aa51724e43a4928ab0530d7449858279b3a3ddc037918eaf57200cbd554219276184ca1050f58c1243d2c12c93b11e6572aa0ed41d1269608e47a84ef0c8d598610393d4ab0724c403b82132b0553563f894d49e8f580c8fd8b412de6446482d96f716e247b47a3966123d54e961f993a4b04324cc27d9028b03f50248a1581d89664fdac0dd5532e095cae28d972aad475a8cc08851b0e7644728b6c935113254729b4c0fb1f164da4138916cad475a8cc089486a4df01ac8c55815af9e5382b58c3e9042e5ac2a1cc129287155ee0919074a6d30c149b44e038fde41a48e956758e7659d2b51d6a307164ae28f2ced728ee479289ac37508a644d282ed05d1c06456a74ccfcb25bd479e44c8934ae571a8cb955013900640a2a49c93b11e6454aaf3c6d32c4157de2248f34ad475a8cc089486afd713f4bf557818e8e5e02ba6d035242d5a8eb518930b01f42dc80a57d3a72e4ea2bfbc3e505e2442ab04c55f103220da9facda31b4e4fd293ac3591f3a5e627eac2ed05e63f52b51d6a33022101c93a873b0a36200c3f187f12c12206c1ce96a52fee3b8427b950b213a5f4c3b1876524be4e5ca259015270a21dc354980eafef49d439d9609073e0e7440d98112fee146c40187e32b523bfcba695f712655d363f888030e761a8c87484fb11fa384481c8fbd0ec61d94947944b10ee2114ba695e6ac135a8c0b38407220949d6b51840706b249d497b881b073e3e74bcc873b0a36200cb048599272e524c8095609a5ee5a8c1ce839f0e7649d47ce909d255e476c27e90390f2a58241ba83712d4a200c28d83592f3201ac40d97f723ce4fbcb3194591d32101cabd8167272d3a6649993651d32575c1f298152b7e4e1434e86a924de15a49f18f17042210bcc014e9986b25e648858f731dd63e5c3529384a4df575cac98e5d0d2640928f3c40711321cec97b881b100655ec8095029a70a3faa9efd2cd27bd4fd61cf93f4ad475a8c49852a9a10a0bf4adf5463a71e) (ReplayFast.packedGroup 6 0x14740f78de10166029449988032fba41cc27d86a3097a15c4a508fd3127664bc8299093131e52d449a893932824b02c97c93310fa64bc47e927d327e3b626f0d21d03e207bc28e81e9126202cc05280ab126e3784401907307ae4414c829093126a544ca4a8939299e525440190932a2624e49c3875725814e1e33a867d0d0e1a14a4a88032126544ca208931100624e484993871dc6644449d89392062114c22795d7100624c427b947f0a6e514cab283f107ce4a7c0bd918cb2233b6425e9910a99f533c960593d8ae65c426f0c937243a264488692b90b2a1a9479657f18eaa5fc29b5c6a326d555be49d84552061531e2249506a43b48741ce839f213e24c2ca1c6c71db163de76c906931ed51ce65383371951487649d89131276147490e8935291602cc498521d926e487449d8753103642dca98521d9006147449d8753243a5a8c49c9473328607a44988077032a377ca63909ea3b33dcc1388f4cb2430bb4c905505927201dc21d988ea98f37fcc47521da43a24ec1cf839d213e24c290ec913243952ee49d86193049487690e8935297602cc498521da43a02cc498521da9764874ca194c719725414692881b1b7214740f4875323b255bc28e91d90ea623cca638cb92a0a3494ca1881b1b7207a42bf8de1100664f43f192532c360e7484f8930aadf55bc20d948727d624e4499961b100651caab7c1ef2ade02ec05b909d27d603b486c556f8a3a206c0f786a52ade0e741cf909f126155be401955511e660949f590d909fa55ba90ec93b073a0e7c84f8930a977525449d839d073e52eab0dd05916e2480459c8f1116fa481c8fd8b4130d260dc61d920b126e449c62792110ea6353ca4393eb2a6224e46438b87216e40d4b0d8f6d2826316c637966d243a322cb7d8c4323d63da4b7183f330de590aa82c1ef077a0f0c1e083bf072a54141cc839712761d4c48993eb1cca42246e2916f21b224d47ca8ed71b9a24dc6da95acac87590cc5491eeb29320fc4dd883ab28f1f844ee87deb287650c304893b073e0e7484f8930b28b15a42dd5943926202bc055909d10366092ac8d27710d93bfe8f9905923d54856c308ca8b1530bb41799576aadf55bcc5485309b7336e41c6838f242964ce1d183a7032957a609395e89b7336e449a9933052224da6dcd9331b720a7c49b4db9b26636e484981f103de14740f48eff014a24c277fd495100624ec4988eff0d0a19f4a898939206240b447f87571eee56448188123233a06a4a5c55138fde1ceca894effa99e3bfc8168938b283200c49d8757299e544c342867d0fde24e481888ff08aa5646ac88932b27f1b84436593b87d6101c1f0593d9266184ca2e5933b26602cc4985933926207a4c99893903e2544449a9853089664f4c99893903e2544449a8123126202bca4a9584b27b067c057993d25c264eac9ed0312582561447f87572d2a39942bf81a90d0a5172c9dc1f12a2224d4c99893903d2614cb2a8931015e5254ac2572f849e5cbac9cc8ff11ee4732c9bc73f0e865cca94acfc1252964cec998930b26b3a1c2ec593383e207bc0f480b3326641041f5910d126a1cec49b96a32c771a942ca8f2d321e1fbcb529693292a601c4018f971d1623fcc8495130d9e40c485b963ab26707c41ec5931a21a6312a07c123281d64be27b89330d4623f43088e8cb25b226441a592b8d1e4dfac94c59907ad398e84785351cc63b728bbd2dd22ed649e2b4928eb24b4ab412e9277102a20e2c91c291126d484e1489212b2275934c89592184ae45a2c8fc9c30b5d44569c890690fc162661b598989ce736c46d9893705223dcc13884012b7547268e48e732229647614b97ca9f4340bc7d091c2abf723fc47995fab2370d549a95919abc624cac8bd2ad2cc56456258916caf970facbe5552992762054a94559f913a567ac89d125280624cc773961d1db553ae7be835129d54a367169069251964468498291251a24d292ec4b90bad42e671e8e3926be16cc49884b32171403627b900d24b9643e25d85e11f2144d611384052269643639a85ef316d642e89f92b8b21323fc8e6590789e61e6c3c95905a27e0f5aa05c0af0062502ac27c4fb11fa613ac81c93b08a64732c80c4fb10061a8c28d8536b1cf1d4cc7351b7841e46dac7fd1411dce4b8ac7ed0f70d4207dac7dd5d720e563e647f88f7206163dea5094409d2b24cc7fe84f311fa15f474a930d1dba49dc36f8874af6b24cc47e97b4b0c701dcc31519f9132552a896d12d13a2467ac7ac39f1f3963ce49a83f30076447ac78c8471a1163be49a87ef2a3963b612d8f1b233563ae8d89453231163a64988207236954de4998ff711ee5292adcd5b92a6d5c5e87b86ab22dd4f1e9e38edab0e723cc3c3547386a251ca90eccf919424874c399716b127624c76e54eb817e53aac73c8f32a62271c8aa58e5840e07f2c71d4db2eb75d6c65758e1853e635ac6fc077032a596c21d9152a51b1674946576592765d9485f5303a4fa4c0a947d28f0b61637610281feb1b723fc7ef58d987320f5ac6bc30b30616356118804b03094d5e1099356b1a71384275914aa77b081c9de5733ae6624ea73ace811cea470aab9d573255a460ac68ce411c7e5daa996d059265a24cac67c81b0716105446a86d50e8e568c44c883728ce15ac1038194a54f3b6425e92a6ac67)) (q (ReplayFast.packedGroup 6 0x24dacb9c899302d65c6821909cb2df101cb5198791eee24e2cb6ce311c5a2264258928eb2d7513c34781f8a3c302dc8f0596991fe23cc818596786ee02fc185834cb2cb39447268f90b2c719640e68932b2c3206c1c38838b2bf24ec1ca956eb2bb0f0c86c595b872a55bacaccc4f126e483490896b528254ece64d93b319155a1e352891111f25a1ac15c3fd30555a1e4529686a14b24cc22a90a4b2af0d9ca82595585f26122ca9c03501c1645e25d91a4ad0b24e4b4288d5322d579607d95e4b22f645c845511f926a00ec1f98359052e447aca8c15d03e9653e94b83dab29b2ce489c8ec4b29760dcb7a51ef913a3cc2ad6ce491ca216d26dac73b0eae24e421d90bea2df0fec1ff8944b1a71d84c694dc59b5236c4abb4ea19d42397ab21c0b319715a26b448f68a3d760242b495a0ac171b84b0558adb15a4b8a90ad215194d49ae49c831124d548369068c4f18b55bee2bb9804aedf23f4bb78fd2b147101cc825735ac06446294fc93900e60cd41b09192b2231b4443d99489d8b2d04b794ebd86ee24da765cecb1d7a3b144a351a9852a46a2722c81b072a515a805c69f2015586e88699289ccf01dc0cc97571ccd609640a9824b1d724d414c9496a0a324e482887f331d5381e036918e9baf375c7c58e0723354fae47f955f0bba3e42a36d45328d9593e479873f11954b9610e822712894eae40b93aaac77184c0fd5861a21a523a907c20703f15ade8d893ff322d62f6c5e8934a96b24e439d90509f431aac27d8fa0a7172e4c5d44eb18d3e1ac44a355b38ae256ca878c6ab21e14a4e945977c9cb724d4055909f1f2a09449555431a8624212933c3671272494c3a387e2aa2742dcb2c91beb25f0a44a4755a5880e0a44ad24db98522523aaa8c3652aa1529e8ee93d6a8cb15aca3289e3107558b640a86d11e4e58b42b594a6ae7749dcb72973aa43b13f485d500da01a0294498500da01a48746dc92f7126d5b067cb96c11db936e6806921d03e236e48828407126d378648995549b73487480689371b72264495c4db9926207c490e83dd2bae14740f78db91bc240340f4992f126624d4b0394951006544c49c893701566414771813724ce15ac3528e5b097e12f40c294a10b9217340ba8e650cea16da72dc803211e14c427b893324ce15ac77195d7206223fc49a88032596396c73192931d624e2c41a87572969396e72d856b2bae24d43688f2722be12c493e4e5b9dba396c8af86cb254d52d685b914cb15f13c429b8e7f0f114036c978b871266378490e8db903e207bc0f48b391e2240344988aa501660294b018cb923f62d04c348b7f280e62bc88294b5220a443459c8f111e92580c8fd8b4130d22dfc9038ab51aa224ec692893720e61004aee91270b2a0ff420283ef164e5b8c89c8deb1eda4824b5b9031089e5d5477f953f241e618464b86a5321e450465c8cf92c76321c81a921729ca4b94a868cb1193e59b46378c4f18b55ade49c873b2c7552d661d94b5080224daa5acb391e22580c8fd8b4130d22dfca038ab5170e24cc6849387126e41fc59c8f111e92580c8fd8b4130d22dfc903920b220a443440186a51aa224ec6928cf920e657742ca83fd080a575c1f78b272dc6643c6f591411eda504ca5a9139192e2ce447f844f2d6e5d54643964ea96b40c48e68939216e3e5cb52950b20724054864971124f962be49880b3014a200c05580af201a24ecc9789331bc248746dc81f10a3a62bc7d3956f0eae24e4a5a8936b15f24d4401893731f662bc49a901127d6404449a86a5206223fcc308e652c361a1c7229911253e1b84a9a53eb92724a2cc0658afa70e399434398af27d63b8c40c99052b0a443449c96a52e694fae49a93871cca19d4498893b27d640c4ab0958511fe586cc51564f9dfe593a9f5c803127260347cb950a9c8b1bf49cc561b8d4a586c401908f09e2391480d94a11cfe3eeab0dc93527464a7e40199110dbe1b8476e8ed909ee4e12c88c8032fe249ea9c3c73b30c224e2806d00d126a4e1c49856178dbe585cb0f8f24a70f02cca4a500d922624c490e851d03e244148868de1016602948068401126d403640187530d4a165440a88f3321e4034479881510061d4caaa86a51c9a423cb098edca01b40343708fe510e540363a98803200661c48068ed8ae730ccc12b919aa15b24d485683f32c825bbc76d57fbace20484bfd58618ea61d5c9604eef994e32a419b8eef30c164bec9780a5126164bec9789390e76378428e86a309f6200c9c28f97207152d6a5a9052b25f64bcb9c92b49cfb13ec3518e7cb25f4874c7c8de10a3a64bc3a99013014a24c2809c6a309f6404aca0c4013281533e14f9052b27f13ec4018fcaa6b7200c9ad592fa43a63e428e956f325e1b7c49880a510065fc4bee857d29fa12f493e5941853e0f5ac97d21d206206bc49d98f92e72378428e81e9325e0294498592f8d4613ec401938512625d5c2be8fd39dba4b7c27986469cfb64044018e7d314d44760d79756ae735ce449c8937243a07c488e88fd1fa5447639d86810d0a48740f8851d223a0f5c95c9777221a578ca6c57398c261a1490e81f10a3a63e496092bf0eae24dc7e988030fb93f4e309893b21260f5c95c9053221a50026f0cde1126d3a3649986a309f63a326f0c9311bc224cc7e9860f2e713f4e90e81f103d2) (q (ReplayFast.packedGroup 6 0x4a32c73d8e7127553c6a7889309fe738c47f955edabda24eabf8c8032fe15fdebfb8934aeef1cf4bbb5869a01a4ebcc348b271ec26044ca6997d2fbe19f43438675122224349ed8c3b306624dcbd18ab524465994b71829112760e2ca88816d02d6643cb9089390fde1cecb5296b2adc7580cb7199cd24122c9c7b0994d127615a4c958deb0e1a1c6cb0196e32cba05b40b592752c5e1d5cccc57a3964e3d84911994d2cca44e459c997d12764f6c61d8f552dc667345bd97a3297e5c1ca2c8aa523d266d4bb59509052224ec1c597cb2ca20ff42029754aa1315a444c86d12356402444388df10696046bef81670cea1a1ccbe893b27b630ec2b48899332e604449b82912a1265bac08c93702ce0a4495c9811080e542484e893907b610ec1b3806d057e46fab17c8990ad224ecad195a1127242dc82195249ef312ec9655869b0d2082c01d97df0d0a1a1c33e997d12764f6c61d8f79052224da7bcd333291e226440d838b221a644480893a31d163de4927d47f31ed61a6ad28936afbf5f7cc3495a5126d5f7eb0191fb24462c9cbef8b7f2cca1a3cc3493db1876493c2fe86070c0a1a043418933170e501cbd1962f1bd649e483499469bd71c7c38e85b0a4f3059c1119278a49f1a9428d92a2b0d3146c3529869201a4f6c61d92a30c0e181484086250c4e24e49d18f03249e3b62c34d60323f6488c59c8b4130d25994b71868f0b2a6734bd18deb2e562e1a80ed4a11cc94cd62b492770daa239442059458b2a4d7cca251198df61d44a204f879f0e40eacded35f0ac616eac93c68f324d62c640a9856b2fb65f455a8f5523f6488cc5899bd170a24cc88c8937316224cccbe8ab51eaa47ec91199bd170a4b845d88f1f2dea4cd4ad2994ca2332c9c97097df17624462ca5d207329562c649b881532fa2ad47aa91fb24460a44c589665203a40345d88f1f2dea578cce690f526660574c3288d730ad43d6b3092f3156a3d54b71501db2fa2ad47aa901d041605740fa90f51226610280ed2e1203965461059950a03b2ec48fd9223164e5f7cb328f1f2dea6734b71822302ce4072cbed2e132fa416c9908b27225e5f7a82dd94d25c23d84593815d20b565f6cbe8bb12cca2dfc78f96f52cc2672a99bd6f51e3d652eca58f1ea0b7081c05281f4a2333c7c99a96f4abc72dfca0359c792662e1c82c9204b3873d548fd59cd96fe2dec88b59bf92662e1c82c938aa7b724dc9ed99bf1ec2488cce699bf1ec2488cce199bf1ec2488c7a499c7337e3d8491195e32f9a6534b328b7f2416445c5bd96032dc5671e5b88b7d240e482c9118b7116fa671cc1b59c392662e1cce1905924162ea45c98b7f2f9a6532ce6cab51eaa5f7cb328b7f241660dc88b940716e22decce599cd040e1a8c2fe8ab51eaa4034148929116725b8c88c992f2bde416c8869337263e15f4bb759cd9ec2488c55a8f552fbe59949058b7f306e2dc4970893ab39724cc5c291252715672607d807301c1671ebe6994cb38b13ec47e9338abc74f6c2fe9619256966ee12c910aa7b766fc7b0922317623d74b3299bd2fbe3d54b308ab4b37f24dc1488937337e580c8fd92231e924f6ccdd89372b4a2c9acddd94d16fe481c9059407266a60dc5c28b7125c217f43508595201a2c9ccdd8939164e0574aa381b92dd63f7cc30857d2bc6176493e856922ee16b49d559c3970e24cc7a49059240959967a48b7f240d66ee8f8815d0372551a99acb7f17264cd29edd60323f6488c7a48b2717623d74cde920716fe653410593dab3835af476b59bf852666fcce099bf23f6488c7a48293337636745d8940b2712599459c84bf1682146cc348b7f240e482ccc09406b3833d748fd92231e9236749038b7f28166532cdfcf55156a011ca4c59bd970a24cc7a49205240e44945b88b7cb37747ec9118f491b3a2c9cbef8b7f240e482c88b940b2dc62deacdcd6a52d255efe21781e3033547b68f697beb36f15acad059b5959615345645647926243fcb2391b4a92f265ca4b9136b29f0fccca758279b46609acd9d3f71ca63e42823c579208d66c66f2950ea82b01dc21d943aaf7f5efca0a4e259f1603447125497926a0974a4b59afa21a5f2aca9d8450426049476d8f8b32a566b67cf8fa320f166ae03b943ab3534ab4a9159a79cde39e48e25569a48a55a2cd2d6a31271668e034807f061a53a2cd0c3412335452622d9148b33f36c46d48207210a01c4895599dab6e508accdc93b2fb73ddc9605299a8125242939d27307be4a64886930cacc74ab436a96629fe738dc7f997dab333200c83c59979e1e00ec2d853ab91ca4eaacadd95b1275665627d88030f0d52e609390852971664e82c962aaeb7321c922975aa70302949c0599191ae2054c5f8edd13a25402cc7c4bd0d4a4b2acc6ce932f3d4f0e03b93c2a2bb24dc17c915cb3171d7449d51779db215748bb59899276180c39f93fab30f10ec91fc395085159beb378c4f247d661603b9418b11f0d64bcc550786de086ca835957b2ae24e2c48c93906ce62427bad45309ca3dd4c47598382da414a87dc9330d5615dc87d5981900643c2c8fd91f0b6965fe2af944b0d963b62c60c87d318165f6911960323f54fce498807706ce081c9f9593b8522059cc9d597b873e59c2961d13725855e564229794b2f301dc853597791ee3fdc8aa5975853e) (ReplayFast.packedGroup 6 0x4d32cedd9db2c5537b66f6917aa8df2434a37578f87e25e3ad12c9350daa2394b069a252612610a93fc8e52cfe49dc93f50cb8aea432ad1bd5a3127168ced19923cb46b321cbb65a33b45668bcb735a31973a658c5cd5a2f9b6636c478e5a2d9c7238ecada5a2b9c82390cada5a299b5236ac78e5a2791325f6414a8934b44b0f5cb06904110366442918d231046d46868d089349f0712f47c1546f8fea51bac17c4ed09c260ba72cce591ca64592d11cd171a3237649cf888926ed68867cb86d320a1687e55a923cb3275cd48139992b433059cd0c868f0ad224dc203939728516866d0c89352b4a24dad0ec7ef29696866d0c868f113215a4a145a1982aa4ebcd0c8930a38b24cc2fe84f30c9a4712d0dc44f08514d6639d99989e073c0c9ac5a198446082c80681feb42f1b444205715ae2a67b2bc3d66f191547a65a091e8a6034c04bc35261a01a4982d0ac609127567be5c399ef1265684e47286cd289565c692f9970b423088c80681feb41f18244899840b41b58bc89297c6a8531724a14562fadb258bad05cc872eb94c467d59310b12b5ba4ba05949b29242dcc4a59ff92720d9c03699feb4135e4cb365a07994e0cfc65459d998866762cf7d6d933dd6816b6c9714b4071e7cb075a0190863f92b8fd3172e3d59765bc965ca46b48d423259d9b39a67627a0c81b30d55d7e893975ea20f0e54883537387164dca898d1311a4a3d02943c819250d67fe49c825d086e46facfece3b1c7e390ccc859fba01a2ec2cfcd25306aa1f9ac43d887126967de39f88caae0324cc5c390592e0167d637d86c91fe550ae364942aacdb5d749da966cb3e74164a5e59f191461762cf7cb8f33db416486e54db96e24efaab4d56929b567ae39d903ab03b2264ab2935f303a3b72cf4d90f2d254d4603b9350a587368c6cf81592585672ece58b71306d5b8e62196e2b07738cc717927d3075679e9af8edd0966647aaadd55b127160ce3479832a1cf3114873575ba0865022ab4d5692eb56796226842f247d6486c908934b3c7200c28d99e18d46563a99ec40326795a5e49996972c09677e68b88891a3156d6ada8935224e24da78ecf1d126d456e07b915ab3bb44e4bb09026b0eb0724c3a59dba272409acecd66d189e315ac39d60509fa61ca6f0c51b1bc1502ea058ed6b37724d417699bab3af44341ef59d582ba08140ff4f7f9efe13949acd06926b23b62ce9c6a50b2a3a2ace8d44f0d1e07d2ce7d0f70d4a07cac5dc38708020a44c5d55a787160f82937c931040e49bab35c56911c6225cad051c5a38a173c8e351ef913247bc49a4f3d9db600dc01a8f3ca9f71104a7d4e799cde39e48e35603ac065bccb3595a72e694c7e0c88193231144be85b88d7217d4c8647f845510e5416e43e92771f2e139cbd4515f889e114c9e456a19dba49dcb50591b80ee646abf1c6d12c414efeb8a90dd2d923c6682c94beaab70d549324e51a32e36fc9fc51e9ade64c6c7aa59b58ffe1fb43f4531591324c52bd4c93911ca46c2c8ad91512695da63cc97692f515c462d09710b233205c40c9919272266d440a885b10ba216442a89e1103647a442d88592fe147a693e91e92126394472692d70ba2175caad852d0bc224cc2ee956f1f4e24e43a58f18a3d347a4401893709f624ccab78fa712721d2cc0690550fca24d48828291249a05bcc0493bf2fc53c6698b955eb233646414f8936b24f2264c935919b232100449b5919b2323b8440a893b10360f5c78c831328113c66cda9919102a24ec40d84f91266115478c5919a4fa206c8f49929323147a62008936b233215440d92d73232205449d881b08aa472c1898315314a100449b59b5b36a24cc49b91e910b6216440a881b22be424c148881510b6216440d905b25821d5ccca505b926a226442d8859127263bc25897f124f9457e49d893733060f5c0b5999b1272200cabc4eb79d663adc8af50f5a01a07faaf1cf77330d49e6bf8927cb09361241809084a5535bd4cac5849b0924aa2cdad9b510b621644019578aa1344cc9af59b5902a206cab78938b30f1154cc350c3ae6a409a740ce791d02430ac93c4b1324d468636a87ef234147a62008936ae0f658c8c854bf970a409abd0c3f32f4156c62b295b0a19721f42f990caa0cb1e5488090650be64642b17c933170e4164b2ecb8f2f8d3d567aa96f32cd6569cbb0520db3866532bdecb2722725ef299bd1392db1652e900994aafbf3d9cbef9207280e4cdaa53c74f294d3c36ce18f0cacdb31c4b36574198e25d02b34cc712cd154fea9f920cb39b54fc62e5413a8264832b71d41318b93db65d38f6cad932e9cb64566597262eaa788cf1116f95e8e7888b7e9e933c447a45223a4462df2befd22316fd3d9e9118f48a7a74f4c7b34f69a7a63da27b1d3d316f5580eb018f62a3f7580c8fd4f559eaa3d8a77fd5d7221a0f7ac01d80312694cd644c9334b37b38fccde4f4f9e9e3bfaa75c28f29d54f1e9e389369e77244c79d5977b2ee24ea8bbd6a722ed36d66da893ab2ff65fcabf58edb1da24e2953d57d254d60ee71b983ab023165434d868d0d15630640c98c0b11f0a3cc47597b82b265eac5ad8b5127537166d78dc4b1a71454c695825b04a24eaa89c8d52a255bbeb778934a4cf0d64933546f91c651bac84c8f33211626610b9898a8170a4ca05528d9c5e)))) (q (q (ReplayFast.packedGroup 6 0x4834ce191e8a1c7347c87150eb9a3e43aa8fccd1d23f150a668e9428ae833474871521b99fe342a924ccfd2491673662299ccb1ab3494c6a522d9a4a48b28facd2523e95f06be0921aacd359a490d5035a06a486a90bd7c1242d445eb349216a43359a490c4f639ec6445ab6cd6d9222d59beb379740afe759bc64656e9add23232c64d8c9126143968728936a2374b1449b4f0d9e1a446ad49c5fd35253bbed038eeeb4d769acbf954db9e1a536aab9d3ff2ae552e66d994b8a8f369aca3c536b91fa4daad39da73127569fe2009a7eb1b723ccc6d4e319c62649a786cf0d266d539e0b5940929ce609a8f0c31123c141168228ed8a74b0e549d257a98d9a5ea2d50c93b119a23ac8a95a9fa676466ab39ceed2c0a23cc27e8fca9f133e24b395a9da1260a5c6f0517d84ae45f2d4dd5b729e961ee49d860330f569d60909a74a36312f48785573aae646c2a87c2512a1d6a6602195c2aa13177c2f195089e1b3c34d2a53a585224e928aad51119f14d2627e90d8aa2b24ec40a9514af67443420397b2a9b7536c9a493bea08b15dc822548d927652348aa5421a84224ead4bc401070e6312754c93b11e6205446a873f206d638e4308786a91b278c8a8550f8612543a894c93911aa44a296fd7431f2d3d4e2be88f51ea64b7ca4658b19276235cc5856f7a9ba5bdcc714eab9c824b7e30192dea6d717f4325857526d53ade75b8eab20a93ace7598ea920a96a56a508feaa99324cc279864d299148fe216844d247d6a4e47e857d0d423f4ad48d42b2b6d4b7e2be86ab25bd6a3eb93950cb5170ff41f183dea137251484d9a8ab51b10b422790beb5170d4c106922ab43710b4d0d58e3a48a638ab93d727240d6a263709804b50f06bc5c2533fa01a4a42cb1d963267d6a16499861325696a0e447990cb503414c49b5a7fa21a599ad3ecb2722725d22d3dd4e725d53f067e09100b4f33df41a8834cb4ef048c8ce5a75834e5562d39c38b2299476649b91d91db569c63a988f72f55473e03a81df067a473a87dd0fb12654efe5b88b272c062de47ab8b7122724efad1dda2934753c065cd8b9d22424d5432f8f00b4df4d5486e593b871664ead36c933170e41648619728b4d724d41f5829104b20bb48b55a699ba23b6a800ce330c2a4002d33d409227e4102757c9330d5615f47f684bb1d5d6996bf88ed8b4c713c480d5a61853e0c5418998a4a1f7185487d566daeba59b4d179a2921be4372861cb3921853db60b691f09e335f1c78c8f6ca1872c9c89c90c2b4bf05acc6c5a5d82da030c0f9571f902a5c7ad2dc30f06225022d2cc5591db1508640a9420a38b33fc8e2516fa13645bc1ee5715ae025aaa88dd11b22725c52d2bd07f28e15ede41497b6a4d749ac7ca4f09840a3c2288dcb85171e24cc86e911b277d69568fd994cb4a75e8ca03595d877e65728a4c3752291589e1799626b4a347dc7b2542f89ee3c8a879c39d073e427c87951b7886246da791c5151e45563e401958eaec7200c39d9762a9bf4f04a6f942eb49f1cecba34f299e523b7298dd31b2c0561e6c3c92f3275d62ae42198aab08356dcc20584f8ea2613ad26d0b72a49692e97797f0b49338a4d23c3712b1969162bb94a0b4874e4489d5a4185de0d8c1685a3f9cae4bb42d75851994e61446544ec3a7223b0ad1ec6e33329441e0b39106aa4f5f747b2517da2fa4cee1998339128965266538ca9066e0cfc9894fb3a48640ca94ad2951126440276aced526ee3eca98dd31b1d893c367aa931b1e194a568368563252a46aa913d1f71ec965c667e9970a06732b481952f5a5ea489a8e2d2f51a2151c6a389226b2e351c46885207994232ca90dcc9f2435481664f8cb2a40348049024f679ece481a7a4cf49240d65be9009206a45b353c91651f99a9e47e28fbcd4f23ed63566a8922ca85335448fc57dd9aa247da8a5d45322956126489893aac17582c76c505ba0b624e2a5ccdab297165163479944aeeb38e4bba5a01908a6802bb4c7952ed166f672199bcab3f0facacf5351a6a224e2c93ce2d324d6556caa98489b6b1d4c6da50cb8aca432a9e9cf6327a5634e30698d2a81f0e24a07528d8a464a32950c59925416826d0489369ec7580c7b15a1990ca219c82a56f380d642a2786cf0d2de5685e93b9a171db95c2e81a9218a4c3040c8d157759c825dd2980c9330bfa4c02c3cd87924c25c2a919c2ed24655c2e499970b10066864bee570bae1661e29acc7ef26b161e6c3c868f0ad250a42ca91ab0b8a1a3c2b4996d20224464afc9469254550a6c3c868f0ad265b444c89b5122624ec9bf859528523c3c8d585e50b8a24dc80891191db23b84b9f81672426101c02598d5026e642c89f839d2901484e40194aca8172a948f65879926a24dcad2987902ce24dca0588fd0bfa24d492f96a312720d9c2b4868f0522101cd07893b220a5834909996f103665c484e91c500da652443d8e970afa19ec99d9526b293652441e540bb41e24ec20396a3127224d4499997105220f5ac3cc937126a200cb5189390522101cd07893b25726864c3c839d217a502c27e8311246d68eed1698acafbb146cbee5a398ee2321ac75c93504ba63aac21d5d71075526e72e949ab4470fa4222982386d646dace3cf49338d4b7e96f9822b3bf623489b4dd99bb2677c7949a22a59b4b3441a53099876) (ReplayFast.packedGroup 6 0x3fb2c17c93925161fbc36a933521f249f2b4ccf0f2d316c3e87085dd2dba24ca870c93521c26c3c88c9877b1a66162d87d0e11226243c4848935361e61da94cc401320961de46b88990ad2205488c93e130ee12cc2f09a45014a147c40198592dca5c3ad87db0f21c13b4e47b993eb61f235c4898935113215a440a9119342e12cc2f09a45126e029428f92c30b6a200cc2c859909ee524487b9384a1c34ebc49a8cb921c238e472098d1361e4384c688e411c724ebc49d9879227230e449a8cb9167241fc1c58c972b8224e46439a23205a1d5c187831128123b4cd4992989da724dc9629073164e0f8c7b08aa5329a3b4c4da90111c6260bad87ccf92b82450449c8c87192e6c3c49d995b20fe34248a09879227230e459c9a931762640c1ce839f213e65445938f61154a6534d5d8f492e6a3d74b6c96f535d6615455a9043303d640e81881b9292205b40b5999ab61f6c3c4da901127466512d87d8791672671c65c89352b8224e4643995b192e41fc68498d1227230e45d88f5d361a586455a920d3572501c55296f5282e6c3aca2d4a1305d6c3661c8b39338e3d7489c8b271ec26534d5d9735280e58bcd87d9ef35d560bec1798f6a1c324d48709b0f21c224d444c8569361a1b7c793881b32d249e2d86d0e1126a4ebccad95a3190e446483f8d0919f261e459c9b0d338e2e1c44c8c3919723b749af84b3328a69145d880a50a3e3d7455a88032ed66ae4a0396f528266ba40ae949121ee4e14c81990eb61f568c49c5279a74649e2c81c4f725b96ba689c8c3916722c9cd7d8aa533da48f4b7199d935d1438649d8935113215a41c5911b21c224ec9d7902d06220c3ca04838b086e6424c818757344661e449a911b164e3d84ca68aa52ca241fc64b9b0d113215a489c8c3919722ce49d1893720e60f8cbaa9b0f100624d488c88990ad21fbc36a96931c7a12cc2f092c91e2a679cd2285b50faa0294b8792dcb61f321c769901133ce6c3cc7b50e1927223943f7873b21c240ec2c994ab896652aad87c6df2fe13b4ecad8d09338e6aeca03920b2e6a58bca098b8717625244cf79ab3044a51cccec8ab525fe48f4a869ab11e0a3b4ad86c935361638f4d869b0b0da222642b4995b11fa24dcd87893b11fa40b41c59299258a1d5cc9f99e6b61f585cad0881b30d61d5cc9f5b0d92722394cf5c7ef33d56c2e44c8edd26be12ccca29a45014a147c355958ea1c324d449c928b2be61fbc36a90e0b48b22642b491df26fe16d42cc99d0a8bb24cca2e9a45327d6c2686e91df35f56c1eb688ed3a44a326cc6a94dd1eca5c0c76955c191ca1fbc36a95c0a8574044b9f8e3131ed4d9ec1980a5044a4baccb5859926cd508e2ee85630ae66aa49b390cd11463ec27c3d34711fe65a47c35a919f8e1cec3f7985f35223f1c39d87ef30be508ca159858b5231834d48529992760e2c816903106220c3c0dc9298b60b5bac35588030e7623f49a3984f25ba643ad81c9350fde1bec364979eb603643c76e5aeba8266baad62d117312a6b12d7fc8031d1613c481c8fbd0f4239fc3d49009203617642bc9390b5fb64fcd495a0782d6502489f8ee504aa692cc2c5473a8e6681c9725a1facc2687aa07d40f2acd4b0e105815d258a4b0c0fa838d213d3a6630190f7044a613cce284fb10064e449c28e98b4b7696c0fa5afba41a2ce459391392ec25b1ad7cd66115696bdea8691f9a9ca47e2d6ccc9b240b4814d6c5425926a24e43a397f920d25092d7ad1232e9d52de28f94b6b5e72ad4593976135e55b863a396e0b5e744e48135af19276235ca8a587b927623dcc3d5aefaeba313cb004e9991ee18d474c50f5840a057487a90fcb5b35e6cd6c5a8facd25394b689a8f23f16bb649d860d0eb6456292ece3926be4972d75d74d33b26b12d74dab121ce6ba2ad9c87d2b656ba6b939ae7acd23b52d72cf8d32d16b8e1c59510aa4f4bd4a935ae1872a3e9c2009a60b5bf41a43965add840a0574aa75adba81207d2d6cd22123f358e4a3891f8b5af3424c5d8cf8b3b76adcced5ad5b56e58aa802d03519364bfca7294dd2f36489ecb89226b4a34bd48fcd74123f26942913d07f244d6b46b819229245a6b448024ef991de3be2913d2f5244d6b4eb819229245a3d94d68d1f7359f41fcba05227a45a5d049135acda0fe346ad65d139297d6b26d04975d297e58045b895a318756b0eba69ac2b58f3a1cc36971124fa4052d62d2ff1da96b0ebb68ed4b5835434d5fd6392e813d26d5d8f48b57b3c447a45abba6365e8ad5cd1e92f4541962b29064a97f6814cf694bf2d916aded179a2921bd3d0e64b8f42a66f4bfcb939123266d3d0eb74972719363d0ab4dc8012d355ea6bd48938a71b4c5c9c65841a2326102d5ac321190d52ce88b9217269a534c98e94b321b96ace81a99d9227267bad58d0e72f0d6abe27e8fbcb55b0e9c1db914cb557448c90c53d9a7b2557ad54c66511064642d53d6d1354b313c9a650cda19a26a479657699f2e17b4bb45aa3a7920baa99bcc872da13b56a868f05244a635476a8f64aa4f5d04a149526a1d7346c8755669992e59a2c93da051e314116a6c90449dab58e4769d7412fb93c365b88f0d277d3b467688ed31da93aae71c8eaaaec738f47219762a98f0d9410a94c6a00324ec7179000a293102c1139148a63747ec98d9a54a3d3)) (q (ReplayFast.packedGroup 6 0x41fc8b583eb31d654440b59720a2d733e4bb099ef2dc66b9c627934ca2bf0a441b380a5208608949ea92b725d665ac107915f0b325024128916b22d23c3c90f5179806e0bcc8bc5651a1ee65aab26d5d1275e40c40dc949102da05acccd5a1f97625dacd0f55d1aba261e492b8937127232148708c3b176232e4aee964d30f2574449d893724ae57745938f61329a51cc8708c3b27b62ec459c97a3280e5bd4a098933224e0a4449c9123190a32e492695f12ca234241fe8405189e3f8cb008c972eba5d3497f950d1e0a437483f934d360d5936b0e8cf922464f6c5d88b392bba2c9c7b0994d2f46501cb7a941333b25c2ca72912720fe325c97f950d28e263547b297dd2e8265c4a6e8c9b2da2313c9a65af9b5f248f2b0ed879164e3d84ca6913916725cd4cf75473970e51cc4994fe39fc65874b26947528f14b7e35594a925bd5746c3c89392b666c12949d07f2e8151ced7c9afaa1c3495c87087070df61bf4385893b28e60e2c949839f073a427c40d870d275e15a4ca88fe9106e6744cb5816d28123ddc77e81b5225d51ce49b947321c224dc92b95dd0e1a1c2c384870721260facc3392e92ba26104d275473ab4651cc9d75a4fb49e24e2ae8c5632ba14a4e49c88e5252543868708c87127224ec5d89257197261e459c9139275e63ec49b8291224e3b3c67c8899192e51cc40d839d073e644484f9951164e3d84552994d35763d24b9a96d92dea3c7c7639119274656cc8bb9b0b0eaa13849d34ec7970e67bca9f95670b3250249749043156a4a04bb591411d8d51cec3c925712720a447678c9719f244e45d88cb9167257745938f61154a6534d5d97352db25bd4a399031037252440b6816b333551ce5c399ef28e605b40b5999aa8e72ec47a48f1f2a7e24ecaee8b27127240c42278453224e0a44c7d8c87220a0f64a4883fd07de0894a399755156a3b1eba6923d316e6734bb64ecf92760e2c816830f06225024a884f8789763fb2870d5a321c224dc92b829112760e2c39d83eb0fde61e496183df30ce443486694b710061f947c3990f25d243dc767869f0a523b1ccb592951f75438639d90e0b08324ec1c583eb20e605b40b58f77205943863f791d2ae5b4094c865257a4ae5cb449a90e12516404483450e1ae5a24e449a87ef21c21cec8e95257926a495c8709840a4af5cb449c873b21c224d492b948932a1495e9d7972d305f24e449a95a30e76446494588e50ad22264af9982f25ba52ac7cb52e98966178497494aaa22b5d84a5f572dae5a24d48709840a583147ca455841a7466102b96d72d31f64b0480690e1126a446480894692bf2082c7328803203a12f43aa91150dfa168492b8f06abf34464808946928de38c42ca868f11325284afc99453032446c89d92a3303a45cc2de8f9aa23738c4c0c868f2bf2170c345572da58224ec87089352e5a446c49a942b25815cb649988fd0bfa435c2be969b2e7e1a84967911928de404494d906931ee51a4b96994725a218b431487ed35264c04368888f2b416b9ec4a933735cd6a068499a80a58324ec8708935258210dc1c5914d0eae200c89d851f34b5690e4019a42a58324dc49d893521c24b04ca8815d0a3e43cc401938722754b06c3c893521c224ec9d798fb1a1241fc88c8cf9176230e465c8b39164e44e444c95a327463d847628c8735763d24b9a8f5d2db25bd4a09880325820294055851f015e2ad489d909d0eaa1d5ca508ea730d66304c8891772ed62e1cd7452c1964e61e459c97351ec244e47628bb1258267bc1038fbf03ea06e47b652c1b0f22ce461c8b27227224d45d88f491eba3d847629abb2e6a5b64b7a941331f63424cec8c97206a6bacc5b8ca71952535c3d69709266e313c9a654898a3e5222d2dc93b040e696c960542dab6e50b2c7dc93b072a55bad41c87735055df688c977d126e63dcc7d8ee320220e74b7e521d90063b8477e921d31ed5b7625e8f90a2370e2c88d58b79a1241fc76a537f8d0a477a9b3c933330243ec9c85aa98ffe5ceaa2ec803126639f48d8945cb3fb209c4128cf91a323b52d87d30d2edd6c265d89b08af73468c738960ea1c3438449a97b9361e67f2cdec89924aa4b7425896c2b61f4384d8799bd2f716a6ed4d8ed8b37b235c4ef85dd1c7e38ec49a88990ad220542b988f3223249dc8c899bd0bba15a471f8e3b24ee15cc8c8866111ae24d444c881510826aa488c8fc7121e24244ef891311724d9c401893730b24e4496184f728fe5c3c81c862b1d7e4dfcc5b8946b37b4564d7695b70c3a4b7425899bcb16f1c3cc5b57b9926a61e487093a32f72390c71f95a312724a0440d96dd24fa65a492799d2adbb6c3c49d97b9126a568c49c881b2062113c2299969103230e4c3c8b3921c21774b6e99c717623d74cad8c4f126e342464b8c8719f24d2c7758cb9274649e493e94a110a613dc86690390b3241cca488225043a2ad4d5c94072dea504cb009b0d2f1e0f9ca71947335856c3661c98791672671c7ae9ab9280e5bd4a098b87361a6ba46538f1b260d493e42997f0a50317742b48e3f1c7649dc2b9919127462264940861f0c5e53d49275367ac324d9abdcdb0f21c260be71f8e3b126a22642b9982f12760e2cc3c85dd205a40c41878311281224dcbdc907330660ecca4890f7036253bcb909a67227e427c8869a452d32) (q (ReplayFast.packedGroup 6 0x4ab4b1993f69e57443449d839d0716206c401987921c21654352990f24ae15a434790110a364274a048edf29324e5ca5084bf1e56680485e908f107613dcca18edcb57324ecbaa838b19f2206cc3c913935262ad49068b393572495c87094ed126e40447bd8b272ec25b6428d86a50b2a643c4018c97224e4034c348cb9219a6c3c8a0962f2bbe61e48708595219a200cb4386a5321e495c2b490110a363b7ca4c94a1097e3e4496590bd211e4d742f184f724ee3b7476c86df2c261b1c3c2966b28223b048dc55dfa13a3bf490e9a0309fa30ec4ea90bb2826313ca5096010f1e485caef9a35316d5d5692b893b21c253b449b829120224ebcd498f7b0a361a942ca88030ad21a3c8068367206265a4229844f34065d54ceb8e871dfe0fbc1f281e7332e60642e395d3230d5d56c3c90e124ae24dca768291352665a4baa88030b2a1a94c8782910a363b7ca4c8db7097e3a1c85e908f219a13dc93b8edd24fa5732baad02d19f25d540b5999aaeab61e487085950d4a433459c9a93156a495c49d94ed126e40449d78f7b164e5d8489c920d35725b6428d996926d658bc5c39031089e114c64b856920fe449c6849869197241cc1f783e52eaa313ccac95f9121a37ac61d960135ce4d345528f4eabf341fc89c8b271a1232e459c95f918765804d73934d154a3d3ad01cee11dfa13f485d94a12f853dee806820b00765774c978f7b0076200c1488edf293212fc16e90bd2e56621a7bdcf7b21395cae27b98f6b52753b49d79257126e5dd48f5536bad0e1654352990f0d1e17f49b599c509f66a4cd87972b0c92193c36f88a3121a680c4a34e5d927652740528367072a0a4420085951e62414cc5297d920620fbc1f2868f0ad2079c036999708a2113486dd0db01c137ae808868f0b2a2264c958e31235637aca5599450e1a1c6c38b94a1336649dc83c86df23721e948b951eb9276410c84e981f1b4e5612ca2ce3132896c3e2ca85fd0d4256ccd87592d8da264b2bbac047293140b649d838b2a2240b41879408b3bb2c9ccee54ed927224eca7690e124ae16543478569126e0a44806873b2eea4434c9791eb072a11548f79053239a3cac72e999703ce3e5cd1084e72e2547aec3c893b126e495cbba910d325e2c9c14897cb19f224e489390e130d2568c8f58c3b189e48447b0994d16725e8ca038939224644e46428cb9192e5d34c5b92ff2eba5804b9a962eaf532a947a74f838b2a1a94c87901124ee4d7cd098f831f215dd649c873b21c224dc8069257052215a43478595127653b4bba839508aa4e948f79053239a3cac72e999703ce3e5cd1084e72e255dd687086a530f25dd440d9667127624e42b48f8d21c2404439d85952f5224e449d977530f2206cb3385691f1a438439d868f0b2a53b4b0c96a533655ea628d88032e863a2c7cb84e7211e5ea47c15713ae264c7abbac9390e7661e487085950d4a5d0cb52987921c21654796893911ca67ac61d8f972246325c6429257126e449cc348291189e4844ba6893b0e765dd459c95dd164e3d84ca697a3280e41fc684900d0ad21a3c89c94ed197266cc93b96cf0dbe1b4c17a93832b3e52d4885973507b2494cb1781e71f9e5804ccb975d25fe3b54cfe8cf926420ed48e65775852215a434798790b2a24e447285fd0d425dd4a549b0f20a6079c1ca9a21a01a15a4347859512722394aee91ef30323974ccb9a20b61f15f4d8751eb8ad21a3c2ca88e50d425dd4ad999b31f1a1b4c8f559b39dba4d7ccd9576dae9a5db4c5b54eda1c253b4347893911ca24cc2b497750b2a24ec92b9125072a4034967873b126e0a448f7905330323974ccb81e7344368849af512592764384a76868f1272239449985692eea44945c2987916722c9c7b0994d2f464e2c642925730d232e4ad995b5126e0a4462792112d8e5f1c891942b18765804bae970b2ede33e4c5b8c9725fd5dbe2be86a10bfa0fac1c5985b24e65dbab63cb271ec2653489c8b392e6a5b1a8dbc36f07ee46daa2fd45f33ad53b692b893b21c224cc2fe893930f253b4bb993a5126d5dce49986a10afa23f449b82912bba618440d90672ee65ed2d64c73b2d495d0e2f09742aba313cc8e159ed970e24ccd7d99ecb3d767ac49c517981fa45e2870d0e11876495c9ed9879127657441ce839f35925934499975b156a483459c9ab9280e427cca89139164e5d845c39afb341a504c5d899ef2dc60e541c5907f1a1233e465c8937224e325cd738c4f2699593692b8937224e24ecae8839530f215f4d64838b20fe34241ce839f213e33e440d90e118764f6c5d88cb9167244e4ad98c4f24224ebcca88b271ec26534bd1975b156a5d84b6c96f52c0223f4a7e976b192e5934d73575baeb669ead64dac9127657441ce839f213e65441ca838b19f2438461d8bb130f22ce45938f6122723b14bd1940724ae32149ed96f5127241fc6848cb92246587464b9aeab593495c49b9127127657441ca893910360e2c47295e730f256cc89c8c85073a0e7c84f8cf921c230ec9ed8bb119722ce49d79951164e3d84ca697a32246313c9089661156a5dacbb096d92dea6b24b8598b72e9e5b44b26d34d154a6152ae8d25712764384ae8964d126640c449b915f156a449c1488c9731f63424c3c913918764f6c5d88cb9167257745938f61329a5e8ca0396f52826) (ReplayFast.packedGroup 6 0x43dc9e588032a965154b9d8ef511223b447cf92d4b2274d348fc4fe38ad2495c49b912721c265f4627921112721d1c46d8bb1197261e483f88151fc633e4ad18f851876644cc2b92a133120fccac9887910ee5874684982d31e221448598ef920c6402c4848f9f26be44cc8d35989a542438449c88db102a644cc2b8fe32b4630ec67c907f24ae24dc893997d189e4844cc48747176232e4d4d92a121c224e446d88151fc615a47c29257126e0a44c3c874700760574c30949121ee3a2c273879b2ae56a6eb0e8d092d4a3c8ab0ed87916722c9c7b0994d34a65bd4b0091f92c3a4d328fccc852eba47e449c4f23a1c2205446d85691f0a61e49af8fc724ae0a442008f31279e697c1cb83bf0786502484f8ee11e46205446d85690ae6540443e91910d9a0734d4d97172db93c8e76e990f21ee6574cb584fd10063c8c3708fb8a543644c7f190e1102a15a449c88db24ae165c95083f32bae564c97c93ab305a3aba950c5970b323f8c8708fc70ad2495c49b82911272619c9e78d0925f216ac95098d327514a86870925705224a8477c89c10b2e568c40a85690e8e236cca885ab0b5202ac05793ab2b4220f480a989d255a12ec484910b2dca469297cd0e11272236c40a991330ae3f8cad18c3b19f241fc92b8937224e65f46279211331261e46428bb119722ce45938f61329a694ca3996f52c025d7497c905921b9644e49c8fe32b4630ec870881511b615a47c28cf920fe61e47e39257126e449ccbe8c4f2422662489c8747190a2ec465c8b39322661945938f61329a6154aeb9593302e21e443b9af91c723aac27398d3280641f45c39a5328e64ea486e96f5097a68249a68aa52e165b44a72974f343e5434b7f9471248a5374cb8974123ea3d948988d1b268263c477c935d1f3e3e62d7cd3ab21c2236c7c28fc726be40542da84ad275256dc272947eb0ab61e492b90e1126e61945938f61329a644c49c8fe32b4630ec40a88db0ad23e1467c907f224e65f462792110522662489c8c85176232e459c92f11a124d94bb598551c723aaca01907d170e694ca3990dd2dea68249a6970b2da25394ba792252a1a58e4ba091f51eca44c468d934129ba4914d7c96feb0ab438440a893911b615a47f18f85331224dcad1991326ca5dac92b829125e23424c3c9865164e3d84ca68c3b19f241fc7e3912732fa313c9088747190a2ec465c8b3926be6c04d2996f52c025d7476e84bb321e43dc358869f292205b40b5985529365754448889720ae632cceb909d1dc23b643669a1310f258c282bd879321e43dc870881511b615a47c29b011f8e415c7728f22a0af61e4c87869f0d6243dc2b48fc71dae427c770996b2936575444888971db2440482b5af9954a6be2c2acc4f18762ec4c3c8b271ec2653459c9a532dea58045c38939289e61549ea9225156a5394cf6934d3555615661d98792272321449c8bb11672513c9ea8aa5156a615491e9ab12dfe4914903950d2c725d048fa8f652ada44c2791c8db2baa3b64adb8f2309ca3e229b2d25705224384c3c8eeb2a024334956910d33ae442c1ed839d073e107c7b99409213e4d92d80c6ab2b666c02c32c15d30ca5772c89c9391fc643847e385690b2e644caeb93ab275256dc272947eb227166492b89370522619c1ce839f2acd3f8e870881524ae24dcc5d8fe311e658da7f1cbb130f2662449b92c3164e3d84ca68b3921c224e446d88151fc6615cd2996f528e62e1c92b98bb1a120fac893997d189e48441489139190a32e49458c3b33765804c8996e72eba43749a69aab2da255acb7f8aa535f32c9c5d88b3935f155ae6428939248a481ca8691e32ad66b4a945c8151f8e15a449c874711b64a2c9d187ef25663bdc98a933511321b54834927b26be21e443b84bb2f923ac4bca4fe3b0f2662449b92c3164e3d84ca69257317634241f590e1102a3f1c2b4912732fa313c9088291227224e43a388db190a2ec465c8b39071657c4c2d907330ce43347f19a911c7a3dfc7a9907d2d4230ec8378b8734a651cc4488897154a325c86e96f52e9a6824cf5934d2a1a5b448f18c9b29ba486c92392432dfe58acb308ab523e6407cb495a9182d661e492b829130b60e2c8708e8b21ee6a44952909f040e07e27bfc93927461fbc7bf4fe3a1c224e43a396a4a0df10141fe906f1fc54be69a691f9b5565b448fc912325f14a961f5829104a64c2416b910aa34b0bd48d257b3ae9e6bda9e6d44b34264ab49c88ed9279a58cc9cc4eafab6e3ebacced99d1db1469e27391a6add7687cb5553099bca094c8d459eb9272390c71e907d34563214ba796d133d64c22cc4d0e11272495cc3c89371266662446d89330c065bac2b48eaf0d565ecc2b489330d56236c40a857d321e3e1495257b3852262ecbd995f09d5f0a4449995cf0b2e4b7492a86cd1d5e62ec20097d29d5f24cc47a959f25423ababe9c5990b2e5f4aba3c9390e8e4a2cba39801103a66f28c1d5d72305438e923921aae8f15a449c88990fde1b54a559746a437471490d922921c647d47b29acd2261438687086a50a3653b449d9257352663ec1ca89330bfa24dc72e92cf09f640c4c7c945d1f1d6a4e49d90e124ae53b449b9011201a0d9c2ca868f0ad26a4c4018f7b2eaa206c1c59ab91e560c4477e921d340613f447f8843217a44bc41c85c72562)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23cc40a88d710060a7c3a980b320a64f3cce798b525621f6c484890f109e62bcb9d527f900643848599aed0fae5ddc761927f24ee575c9e65149816605b42cc829f0802697c47988030ea645247be950f316a50243ed89091c0e13f47dd8787203621844338ebf1cfe3fec83158319efa60c2bc3c5970b264ea2d19cab5170e24ccb689a332f0d48fe1f283fb07bd45268a4829f01660c2c97892b7247e5f449ca4e0f9c1e2512870d0e1341e621a864d35f1d16418c87b90c89e534ddc7944fe3ab363eb2c43d3af21c223cc3a9988724ae3f8cc588937052261e440a92a5014a5dd482192eb27aa42742cc816b2812513c7bb8251293a4bbca2b963510fa200c3c393170a5e66ca952d0e1254a235cc5888f3310e3f1c3a992571fc615a449b829110066a44aeb959f2d065c7c95290e1310e20547f1893731626a44aeb988124ae235c958880311e661e47e387530ad23b840558efd09fa3ef481c878731564e4496e8ed9109e213480d9aff097a175c73f963eae3f5c7c9db94091d3252429dbd409276e367cab353b79fc6495cc43893731624a94d4883ef07ca5024a488227043a43dc148905321c22054aeb988111ae15a4acf92ad30f23f1c1b3909d1dae3a1c9db8ef9082e10748cf93ef1c8e25a4d7f8597285e01dc8cd933b210a067c6ed811f1b9e45d2723c20703e95c7e9568ee5073a379497797f1271a4b7476c85e12b5b56b4761542fa85e4ea2d7fcef91006205446b88f31f8e1d4cc879aff1d165c7c34c890909e21b847f48e4728596a4687088f324ae0a441b39a9121c220543a988f324ae0a4497896131006235c7e383671dc202ac0368efd22fe13f47de903927223b6496e901b26ca39fcacd8edd236a513caea5a91b5220e741288de524e24bbc1ef82d72fe245fc8855a91a8126a429dbd25721c2235c40a836735224ac443c88770ad2567c95683e507de575c14898a51d0e686c77c93b7128a467c8b48ef11e1e3ec47f45a91a1c2205492b829107b60f64886909d1df200c4a4c919f33ff0b748b352a5b1623f8c92b893705220e2ca88816d02d63ddcaf890e111e64a94cff9257126e62ec870875311e62054b0998b107d60a441c598672a2257c4b529a90a54b05b40b58f770716438492b9409340e4a92c58d8b133dd65f6b00934d35ed67be499966133de342492b90e132fa2ec4c3c8b39310e2c9c7b091391d8a694cb7a8ab533da54fc83f8937224e32e4d78860d22fe30ecb7198e707d633e49139af6b1cf2ec4c3c8b39310e2c9c7b091391d8a694cb7a8ab533da4384d78860d22fe30ecb71881531ce243c48499ef11e658dc3a994731a123f8c49b925732fa54fc83f85690522449c1b38cb92dde5b9c9139af719f20974a4b946102da61e42cc8c9716722c9c7b091391d8a694cb7a8ab533da4384d78860d22fe30ecb71925732fa54fc148912706ce32e412e9137317a58cc0558c4f269a6254b3493372a1a478cd69923d0bc2643cb2893f6a8c358cc05583db209e6744ce78fe935fe20bc96e86e128c1489e8bf8c3b33da313c9a6523d98762ad4cf68c4f269a325c5c3893322722c9c59c98ad29ba326cb7496ff154a48f2a39d9ef1a123f8cc438937176261e459c8b271ec244e47629a532dea2ad4cf6925721c265f4a9f881520fe15a48938cb935e223ccc73860d2c6e2424487917f18765b8ca3983eb19f26bdc627934ca8e72ec459c8b271ec244e47629a532dea30ecb7188f30ea6342455a881520fe51cc5c389330522449c65c83df30ce517cd3f9aff2ed61a7c913912706ce0974d118405192e44e45938cb9167230ecb1996e32586313c90a94b3269a625499b950d23c66b4ca6e8c9b2dd25bfc552923ca44f33e4d7b8c4f269945fe88c9858b3df24dcc3c925705221004d2f99ef072e427cc5d90e1102a15a446b875311e6200c8bf95d72b3e4f441e992b12d06673c423884f1f0e4e328bfcfe3310e495c49b8bb130f22ce45938f6122723b14d2996f5156a67b4870881531ce6bc464b98bb121e467c61d96e3121233e4cbe953f224e0d9c65c917f312a59a499b94e52a1a489cadb8da91b56511aadbd87921c22ec4c438fc711ae15a440a893733de23cc92b98bb233e30ec14893cf0b321004d2f8397213e1d4c8bf88032b6e61e492b8291279e166464b880321c223cc3a998bb1266449c65c86e11f7a4c5c27e8f2332ba321c87b96d1321e326cc3b55b7ab6e4e4425e996121ee483acb0d7ff211e3e44cb08eb326bd61dec5694dca2ff2ad4cf6917eb3df100492b98bb21c2205446b829130f23cc48f7992927a24ac4b4188471096213c8318753100617847f2517f989e4d329cfcdd934c64e7ad7bcc97312a4cdcb349af6a7a3205442892b0a58722442f185b4b10f621c92b8fe3176224dc14898651b724b0c9e88d0932a2495c870997d316261e459c80a5156a4834d2996f507e62054cac8c4f221a3be483f8cf9224e235c643803b06ce32e489c919f187645fcb0092ad2eba5404b109a8f2ed64d34cf78aa5282d467e8cf86cb0e22235c2b498772fc6467c77b957f33224d7c38d96e5322d621e92b90e1126e6194c58893302ba0fcc14888150e8e236c01d820b1fc60d9c8398db9258665448868405014a147c77c94871212568cc4394371cb60bbc95683211bbe07eca96950702fa) (ReplayFast.packedGroup 6 0x16548078f8330b60e2ca88873b02da05ac7ce95fb33713e0eb4e8939201e24dc9708f83279d66e6352990f219a66e27c1d0e1053e61e47c1880332cd3e0e34785951c7e3e0acb3d5390b2a1a94c8788e50ad20a7c7cb99670e960c5418993471f7650242788edd1f1a579c42b9ac6b2cf1cecb5293471dba23fc7c691caad3b438449b829f25c261e49e78595201e02cc1aa969d0616659c9ca90110ad2202c352990f2d0e146c7a0987921c24f3c8078937053e4b84b4e80b306aa659c185939510166b942ca86a5321e694c28d96870d4a15a4808868f0b2a60cca379119325638c48d599452e763b6438b85e31dba64b4b8786df1e4a237c74f5a53b0f24f3c8708355126e0a7c80786a512661a3c2ca9a531dd6620c2ee90cd2d22575c77f8f2f1e1e0e74b069a372119694e49b912721c2325cc3c93cf201e24cc6278b39164e3d8489c8ec534a60d5414f9967156a5d84b178c3b2c02671c9049959190e5d74be08b8701665a1c2ca86a5321e0c2c9ca880b25c25a7483f901119f26b84684914125fe488491298d51eca5f74ba096392f36326cb68934d257e206cbd491b7216e44bc47f9a032a4a3b7ca50913916722c9c35285952f5246dc89788ff20224c8459c8b27156a643c89c88a3340265a440d91b711be238cb088aa51e9d65a6d00910d0ad265a4c3583df2b3e4ac4429938ca6434c84b0986e12a6a674a7a0c935306651bc44c99451dba5cec7938f4132596b962ca86a5321e15a4347873b2d4a3e0c9a39ae51db93e0e7219883219a3e0c40d8efeb46f668ca0457a9956a21ecbb597a8a36f512c9569350a5c34b849e759e98b2a1a94cf4500f92764b849e7d0e1279e5572d46da8d12754f3e8708933279e02cc49d92b7126e05b40b58f9d201e46dcd1b91b7192e05ac0b698790b3224cc87093cf127624dcd708d09053e02cc95b8bb1167265445938f6122723b14d2996f52fbe60c4b4e8ab519f2568cbb099ed0ad2226483f8c872a7e52ac5529ab3113215a487080b302da05ac7ce829f272a0dc4ad1983110060d5489a91493436206c84e92811e4e01b470398e909fa566c80d87d3207241848c99a0728d56ace61c9ab333b2313c9a69a332e4e326c910922531aa3d94bee97412c725e6c6538ca922821e8ca11500f927644d414f80b334e60e2c9bc84313516691c4a25a07a55a43ba8dbcc97279e24ec870816d02d63e74c3c8933126e6b846848bb1167202ccca88b271ec244e47629a532dea5f7c49a8c3b224e623c8db9413156a33e4cf6907f2dc6681c49990e1016624dc9e7893b02da05ac7ce8935053e0d641a68371226a4adc8a49a1b213a381c80781b51f7d681e49c8c8522465d7481a92ff24424894c6a8f652fba5d04b1c979b19365b44627934ca2ff41fca935423a19a2294a1153cf926659848708937016665449e7893533ea081c0fa59f59f8e4e8ccfa8939100623cc3a9859922fe05ac0b690e101663df4d038ee11c0e6abcc2c517fa2fe2264c6992e9317d67d6cfa999cb40f05b489b9a06a36f05ac0b68359053e02cc1c59135236e57c47ce92b707fa0d349bc9022a79f4384aae8933126e4f3c40a88d721c223cc3a980b332a261e42cc816d02d6584ca17917f11324a2c770860d28fe634cd7692e91efa50247ba8437332150be40a875311e624cc49b93cf21c202cc1ac961302d605b42cc92b710060a7cca8942f07d6677c9a1963307163e74915834ca85f20543a988f3126624dc9e790e101660d64b09816b02da166446b99510ad2200c14f8fc7285e20543a988f330f224cc49b93cf21c202cc1ac961302d605b42cc88d7256e200c14f8fc71efa69e41b883752c164d0c9af927f2292686c84e8efd09fa3ee47dd8fbd0ed66674a2a84bd315621342eb560ba1c224dc059816b053e05b4d3c837506e23df440a875311e661e449993cf06b2584c2cc88d7256e200c7e38c872c164524d0d909d082a3b840368efd232e623427e92ad1f763ef43c3950128963b64422884d24ba4182b05d879167224cc87080b332a22c9c7b091391d8a24dc1ac8c9718762ec4bef9a532dea2ad4cf6953f2ec26accb7191272eba05ac14f816d34f20dd467c88150ea623cc9e785991a12235c83f8fc735da62d43eb960b21c2235c40a88f335da61e459c8933016665445938f6122723b1449b8c9717625f7cd2996f5156a67b4a9f976135665b8c893975d02d60a7c0b69a7906ea33e49e78d09256e41fcc289205154a326c9139a32ac17489cb68960b19360bc41799205329262b40fc90f7321d50be49c934326be49fc7ce834d285e575c915909d1dc2463c87080b330f212f47c890f732d64fdcaea8e4924ee4f328c7ced91f7a13f4035918ea85f50bc9eb93ab1c5a56b2b19c81511ae200c14f88f30ea63f1c8599aed0fae5ddc761999d268e4e64d3f9633074a0f7acefc3eb02d605b41ac829f016624e4d11825d2c523df4d3c97f705de0b641ba894507be10fccef522bb0f24d7c8708359053e02cc1ef945f05b23a2c8b390f71e1e65ac9fb5a1b87be686c1fe9313245625128a4c3d3343642c2b05d10b22ce4ab478793992c154f3e46b90e101666544c3c924d279e16648a4974721c249342b4881511ae200c14f88f30ea661e47e38599229224e47c2934326be49fc97893d12562211c83153cfa1c2)) (q (ReplayFast.packedGroup 6 0x47e4627934d154a4efad52d115354945565d88b71164e3d849118f55306e5bd46279600ac4b24ec49c816b21c253fcaae874719722ec41038b71221a10042038d091672205483f8f112c4a575c1e7954f03ea524455a920d306e652cb7a915520b24fec5c392db21ba54fcb4a8cf91f0e15fcbc2919d33ba15acb158fe1339a24d461d91272b653e1e49d816b21c253fcaae9625079e52448aa820703ea5a5467c8bb116e2101c59c8f112a9e2ad490698372dea652c82c89390e8e443420095d727f62e1c96d90dd2a7e43dc28f907f1a1232e446a8f871c5a38d47f684bb189e5e4ca538e89322624d27c3d0e12c4a0f3c0b5820729fe07d4a4891552d2a2ec45b8840716723c44aa78ab5241a60dcb7a994b20b224e449d955d0e8e443420095d727f62e1c96d90dd2a7e43dc6848cb91dc63fb467c95d720fe24ec40a89390e8e235425e8ed9189e1b34bc9883f1d263e1cc899b02ad2b048c1d79680b22730ec8939912a7f743dc49d8ee327f615f40d98617233a5a542b58fed097a4ea28aad4ff176243845b8840716723c44103816b2c4a553c55a920d306e5bd4ca5910d2aba24ec200949121ee0f3c83f88151a12264465c8933170a23dc2be92db2c6e565462799591f0e24d48aa9a6e9f0f24e43a387ef2d8a3e1c93b5625a1c22dc42038b391e22100483f893b102a34244c8910d127205aca7f955d0e8e32e45d888d51b4e367c6d182072c4a24ec20088151322443449c816b21c253fc3a388d5040e598477c951f11ee562c9fd86ab0afa58dcaa189090c6e56541ec94910a3e21f443b88791bbe069c794819d0a6e51b4b4f94053165547ea7f8bb121c22dc42038b391e22598455a920d306e5bd4ca5816b2aba24ec200905920fe342465c893911aa367c6d18ee3040e2e1c96d90dd2a7e547c89b8cf903ea147ca8a9135126a30ec89396e323f2313c9a6562592662e1447b958b0afa58dcaa1890f12125654aa794912c4a147c55a90f719f24834c1b994b25b6313cb7a995934de1fbcb6292772f166aa2d37c9351876449cb008fed23f212ecd37934ca26b24e4c068e69212967469569454aa3f26440b583d8a7fb24ec46a93fd2a3d53fe7548938b52b2264c8793d69bdf0a440b583da9c0724e484a8e691c0537a66f48dee9fc713ec7f18532a53354ac94c4dc3a1c224c2a5ed1e9297937066e08dc32495663649a8c3b224e4f6c9085443a8863b5a88acf55167244e488a55e5814a5792b2ecf552cb960a6c148355331a24e2aadc93904aa556ad07cdbf2b923b6acfcd9f923115e5e49a815d26ea61b449c87ef33196c164899380b5c32ad45b894bf21ba505cc0dda3130356c3e5b891391e31650649a88d51132663649a86d53319649e5b899c324464834c1b8b39164e44e4bb09926a55f048495780e0ae932a94ba45275ac064b6c8708b70ad6701c407d91b4a99324dccec829118716bf687b86a103f15a3e49c835526a1383e03b82170892066270bce171c3e383a827c8ff253961e6bae96d130f15f6e0b683d302d65f6a9f2d0f7044a4f92d54daa9204961e6b34972730f1445eb6b96b4a263488489856b5b12a5ad4b3753b5a42e4ed488b5429a5fe5434b1c97412fba3d94a14922529ca59a49da97c0b3bb2ce4cee57af8976395496555a3b21e4caac6bd9d9269a4bfcb68950d19365374c6b5131a44a5e6c89856d5989e5b52857c39f215d5a6e488969ab1af3c14b8192f531ad61e6a72950d244a44c6b1c98d7b1aa635a8fad1f522623d92c6bd7412fba3d92c3dcc4f24214ebeb6b900fb5625ad4b68538d8afe418a7f2cfe5271a2102b45c2032d1556ce87391f8a1c34384ad9900ea1c324dc87093af30f624ec14f98d712721cec80788fd30f2568cbd7904f35c624d43f7968f35fa17f4350859529924c34b595afda1c25ebcaae568fb0f624ec9d795a321c224dcbd7829f30f2413cc6b89390e76403c47e968f0d4216549869afcaf5f61ec49d93af21c205b40b595a307163e74bd7893aab47438449b829f31ae24e480798792b4624d4c47977524ea63d40b599411d0e6c3caae53afb0f624ec80790e1126e0a7cc3c93af35c26c140ae982b2bea5e5cd079a9512716c16c3c900f360a4384059987b127661e4a7f99d10ad24ebc49b9ae1226a403c27d86ab11fa15f414f835506166a341a6880326d6613c1b881f303ea06e40db9313319a48dc1fe881b2a9a5834a7e8edf347e5a9c7e95b05b60a24e2d4adb0f2b46618449a54ffa01e61e4355859929fe643c35588fd1006613c9c891b1352961eec3d900f1d561d4c47e88152c263b74c3c90e101661d4c80793af0d56643c7e385950b323a640f9587bb0f2403c87089370ea60a7c200987b352e493482099f5126961ee755829f323261ec97890532bae1664c409b00a6334c647fc4f6f89e63bea8bfd70322fd4b8607380e0a01f61e4807893325c224dcafa8f6f279e43840ae829f3056683c49c9663127254e447289352022446428d873b0fde5704bbe906925366894968910d327a40ead07d0e1053e082c059815d03fe089c10e830b272a683c1b89a8d21353dbe9e7987925c2403c49b95f520224384499820b016605740ff90f72c323dbc40d8f7b1272598c49c88e50b2a512cc87873b20b54b8649992e12d3a60bcb4e893921c224dc14f9879279e) (q (ReplayFast.packedGroup 6 0x64dcb588439126e0a7c8d080b31f3a24c4c6d8e431c7e5ac41c58937053e4684b518595305212fc25e99d312624384c9b820701664434c2d88a51146675cc989a61126a5ccc9979161350a114c9178ee520aa4bbcbf399552ff9415682a95790f2a1e6427b9a591ebd48bec52806b245e476a7ced55d275a3efc0b5816d0b323e7488498292e66388425e9a8b23aa24c49bc9a46a3ab24cc87d904923a960a62ee8f90a4b724c492d953b12664eb492c99e2a4b724c47d0990f234324c40599240b1c31664c8758f5ac26674a920d0f70d4a3efacbad975126a0d6401d83f330c2459c74590cd2481509e0e69963126569ce93b9707a6be3b742b99706b23b0a5c93b8edd34fe1594c8e97d921896a66d4c8edaa4b349644985045a1ee19f47df5259a4b2411410380bf2f9a69cc49a8fa11132509c36a98f531c224dc1bb87ef23426384d39893524b222648228937284e1b5492d80bf0fde60a485b963d2f325f34ad0856521723e5a8d0d1a131de4b2478790bf126e0e547d384012ee224ccad7873b296a3e5c7b58eeb26e212fc9b450bfafda42dcbb890bf10360e7447f99732d7a587c4998edd2b5e15f473a89330e7613cc6f852cd8aca4b3285ccfa11cb243dc7df99d50cda42e2c14d0450f9269cc49a87cf24b2509c36a8899017e1fbcc7a97cd1f42453485f881b073a23fccb996bd126656bc9958e598bc239647c857ed926a2264ad096090aca5fb2c70d8e1126d509e49c98e1126d63d6d39893531ea496446a893731c2509484a87d71cd2509ac7ac73f24b22354d3989351132081c05f98f5102a60a2c7ac9350daa2264c7a525b853e24dab5ed6bd303d69ce822988f126d3e862cc85952ab9496682290e124b210e403894f303c2667c1c589330afa3e8292cd045126e0a7c1c5973331c224e439f8377017e4964aae859934e624cc47b97cd2b5e496c2ee85711e721b8ccca525ba08a24dcc478935053e5e6492d90e107165cccc7089390e7e02fc92c8fbf2aba05b40b59a73126623dcad782072d721e6c27993e90dc6669cc6193291df5669e49c879b2996669c89591b300d666a2b5cd04534e624cc87097cd017e56bc92c955d0b323efc10f822d126e623cc70829f2f325ae41a7893524b60e2cb9989390e7e0ddc99796b1040e4f947ff9a8b09fa56348aa91db2f7e44aca04812728a65cbca2892c6ad7324e449a829f07165ccc47b98c30c2e22f430a90692d7258dc2be8edd268a4bf496c99d6ad7324d492d8939053e0e2c20096b90daa5fb292cd04524b241141c59357126e6384bb88938a4b324d4c478936a6af4114870838b2e6669cc499861311ee02fcad78439040e4d5c2ca92592ab6638449b555bb4e624cc82290e107165ccc47b861329964d5c2ca80bf2b5e10e410389390e7e458449b829f1226556c71d8e3d09664ffc7e684b30bc224cc309873f0b2a1da49fb8673293e561ca244fcda8ce06542b599e71f9a451c77f868d22ae44029ffce3d1c764ffca2981950ad6679c44d9272aab724e43f794cb1266556ca5a86cf32c65e0c76e5259aeae44ac9d88f171272514c03581230e7e45849ff92590f361e643ca879726be46ac346980b261e3e5ac05c595096652ac8a3980b1dfe3e8c8105357a08a43841c59733040e4d5c99889390daa1cfca33555b8f2e24cccb197831f2d69ced399045311e24dad39c935208a5af4b30843934e6607cbe6851b2ab6604448987ef2ce94116189831528124112c23c9392e123c743cd9327236642dcc234f1996e22c9c7b091391d8a3c64b9a9a049e332dc47888b271ec244e476298372e6a3c62c7ad46726a663bad87da05361d533e8619728a08b4114a678936a08b411414f8936a08b450c49980bf2a8e08acaae857d208a43dcc7a955d1c7e390c1cf859526be64d2c7acd9f31ea24cc47e857d061624e418b8e870b2a419c98686df1f2e4cac76e87bb1cf24242822c30b12720c541898f9d208a496449b80472476520449a8f0f11321fbca8e5045817e551c1159143126643dcaae830b12720c5c8499045087241041c59939221a1654a549401203224daa00c933280215f498691c90f92557a822d0931f3a3b7c8a189332aba0c2c49c8315062e0c4c75e857d2e7e49f447e8937008e48eca408fdb126a165444c98171e1e1b543f7904522ca1b849f39096a10f24cc22a9589210d604677287cf0f921f643eb88f32d4a67a472186fd2d361654801916133a6604445191012a164c448345a4781663efc95b9a4725c945566f98e191c4225126f7d3a331ed52f682c8b7117625984b7a8ab5297a6822b2ec93320b22e1c5b899c3244666fcb2e56258a3e146c0fc536391324d8cc3658d988026362a7fc937127624e40b594ff2aba1d1c6d38da31dc6081cb128def127620548aa893b127205aca7f955d0e8e23547718e0321c205aca7f949121ee24ec49c9155040e07d428f954f28da47e43a388d52be6575c36a8e930fde5b1441f8ebb1dba243c48484bb2dca4b2a6f7cdef126a1fbc40a914f2a86378c84994b6a29f24ec49c874711aa380e701914ea3f3369c6cf8da3075e510a8aad0e116e224d41f98b271ec2488c1f58cf918764f6c893829102d6575cb12893b127253fcaae8cb917622354103881520fe605cb3f954f34be2ad4684976b1eaa4554c1b96f52826) (ReplayFast.packedGroup 6 0x342483f92ab2d8a24e436a88d51006545489a88f32e7642d2955c93518764aac1f9803b291e5b8ccec836306de033455280c92216385488995bf159253ccb448e1b2c56329c8739ab124325ecabcbd767127256a40ae977b2286082cb7d91ad26ea23544ef890f1212369c6d297ad30da24d436a96c5102a5e5c41f87c72e7556a66d38da50fde56a449a8df92f595deebb3893911aa082c0ae8ee5126623dcbbd881b073a3ebc7fb963b254e24cc2be84bd274624d4a47986103063fb2bbdc9332ef64dd4bb3893911aa05744ef890f1212369c6d297ad30da24d43f786d52d8a2054bcb883f0f8e1f5493b96e50976506abbdc9132ef546661b091992fde4632bb3d76712264384105815d25ee5c6c21d9757061e22e4af08428a5ef5d9cc62815d07b24bdc65c937519f2626449b55e1834a4ad2c4cc9131b4e3694bd68c39313243845b8820b02ba2ec44ef8da12532628c2028d09167241fc40a9abd1e22200c4799a7f1eba578455a920d306e5bd4a099597235a5bec627982121c201dc5b8820b17624164853952d29c665f486e92db170e18dc8145597a1c2545485b81792b2d57860ae80a52bc24dfc95a576792266b74772937525ee206c1ce8df91bfe36846d2952b126e5d9ca1b919324a6277c772893330be3fdc95a51939dca4dd497b881b073a37e46ff8da11b4a54ac49b9767126623dc0ae820b2a263ebc7fb91ad097a6602bb3c91302ba60ac83f8d09286e32e4c4c90e100ee2dc41058cf91762277c82c914327ba61bc0fa9767156a2ce4a698361241a3c44a8988f3306e652c7d796f5189e65648c986fd1fee2e1c96d90dd348230e4cbe519386c201dc10594b70fde464c94f83331c26595c76d5a4187e600ecd2052f792260574aba5375871a4dd2bb3d0a725ca43f2789d6c921ba606c7b44f9d9b4a559a8ebd8951a1241fcd4752318a3e146c0fa51ad8a3e1a240fa576d92723214891976ca63324cc3a984fb26314a9e87b86a329215bee87b86a529214fe628f851b23a14cfe103933f25e568460b39a1127b9374e8cb8dbf1ba64fe2d5bd9d92eba6adcb94504b8dc6412a71bc9331c6e5bea969d2d3254d37366f981a31b9a46b491891d6a3434454b688c4f2699496eb6899db275d5a3e49890e1040e02ccb47925b234224c40598937053e3e74789839508025d9c49a8359274a4bdc8f78fa134c25dc439d985d126e24c4bb3893534c21cec1ac829f01660d341ba837110063e7478983952ee267948f794590802496c10399871f4a4bc491f90b1348e146c7ac8931016649648ed8fc309fa043c80d4f59b14a3d6495682bd20a21e6c9eb585d926613ecc2e97111dd63a3cb619371255a3c3c25f93ef283e4762b47c939061610ec1aa975700ee618cadc968f1baa3942d30c9371e2610041ca9a60aecf24dc789839508026984789839524b65d9c7ce8f13072a5dc444c925b330e3e94cba8e3f27ad5d9e499976712663e7478983952ee2226436a91a123961b54749893311ee22f496651cba39623fc27d8e8eaecf6174b88873f1e26496c1ca97710daa5d9c7cb9a1ca5ef3c4c1ca92f69feb24cc27d9a8921763fd2b88c4fb10063e5c3c659758daa3e5cd0e5397b02e69fc9cb4f1392623c4ca9d8fa11f3a24dc14f925b32ea0c4c18b831528125a94aae88032e224d8c92d8937053e3e7449890e11e2654ec7d09975062e0c5418994092aba200cb8896a5068602cc84e841320be47f4aeb8899272e24d4a4c803133fd4d8e743936331e947f693b981723fa43129b1d363301e6422b88c81b1d0e43347cb93472a16215cb88927cb2eb24c4789953b1f42496c8d099751036205439d91cb2d4a200c47f93eb268e12f4796924f24f965d64988f132a763e847ce8937053e496c8d080b332ea24c47ce8937053e496c0599973202a0d641a6932510165aea80acf9d32e624c449b829f24b602cc80a939510163e5ca8550159f3a496c9925975926a0d641a6880b0e765a94cba901524b63e7493b893712620d64789953b1f42468410380b31f2e1e5c7968573302e1594d3f85dd323a22944518897272e46441ce910128123a6c03598c90b7140567dd84fd23b640543699621209e584a80ac9371f3a496c76e991d302e69fc1ce9409272d4c96cb988990e7637bcb529324a72b65cc9ca9015253a23fcb0b88030e76571280ac8990fde1b5480a97ed0f9e4c9a789c93712623c4cb5193ac9e2724cc47e925909f6448c64b8f1310362e147ce907f1a1233e449b8c4f24b6468455a99c3126243845b892231ece081c059920d0afa60dc96d91c329fa4d54a1397c72eae4824cac8c852e9a384425e880323624d8472793711db9384640199c324464834c1b8b8525b65f1c95a89330afa23f48918c971c221b84c028ff717625e34d8499dd341258ac97f93af193644c2789cb8512663e7483f8d0919f224dc14f8c4f24b6468492c8ab5338624c48708b7124463d9c1038c97224613ec47e92f7241a15f495a983725b6470c789815d0b32649ccee920932b2200c70886df0dc24d54a1397292eae5e4c9da8c8534124bfcd448bb12c564ebc64d91310e7e3fdc9a384bd26e144c68919130b51324cc27d90bb30093c4e499857d11fa55747438f133512419a97bd2f7126d3e761c5925b1f3a64dcc6d8803268d3e76401838b1262)))) (q (q (ReplayFast.packedGroup 6 0x69dcb408df31bce388c8d74f2d9a1224e487b8f2d321e41f45b88ab53386488c90698372dea652c88a953f2d1e321465c913919f2557c46a907f1876579ccec970b189e53949a692252da26bd4a86963935c65dac59c8ab5248a5d24b7f5ae3a9ba4d0468d90eb23e9586ed4281eb341e559c7718291015e02ac84e851f12721d1c87b89c10b2e586c40a9ae330da3be446a97871272605c46a95e70e8e43dcc535787af0e3b642b585a50d9a4674a2a857f10ee21e47f684bb27ae3a0499387f11f3e4ddc8e058a7ad4a200c27b98a6b41f0a4405780ab213a07acb47851f1dca3794d0792dd102a6b8cc369a4b12722354af38ee525ba605c4e090f7255a515441b85a5100624e446a8ef90e8e477443c887712725354881973b1e523a048e05a4b91e6692ad07c0af015642740f59a0f221a4412d07da0f21ee5d0c49c83eb2bae1d1cb5293d6a3bb242445c91dd2e75683e05780ab213a07ac8395865b0ca6a1649899f712261d4cb478e653246516449c836703de10ec8708077040e06646f99863350a089cd078936b3ef24dc148874703da244c87b9ae3102a414cb5188d533ee24cc11288032c9e23cc340963711e6643c9cb8f971dba13c485d87930dc25c92aafc7470fde5b14d4a59f791aa23dc309881533ed683e49c9a0f2abe095c1f29a9eb1c307e4a48816b213d5c5e25d97172a3213f427d84f721b224c4111822521ee22dc48789090976200c10398e10a3e07ac05780ab25965ffc84e89371cc241cc7c888d530e237bc96e89350d9a0faca2558e1b1c2550ab8bc9311226598410388032e2e02ac03581f921ee443c29892ed0a661f042a490ff22d95c5eb8b990b2cc224c2b8bc80311aa5c5c28f851b1262081c9dc81f92462477cd6d90f709761664772951725da395c2998e5529ee4e448868e83344e16d2b8bd717122657aab8bc93110064e1487b873f2a3224dcaf5890f12123b9c71c9717208a524484280af02d65024136901b213a546c6f295232dca4cbcce8590b922657aab8bc8032e2e4e12a82cde52a0956761f79550a0276464c0b4e8d92663a348095563aac641b279cd68f1e725674499893b0c2a642aacec51b0a3e081caae816b2d1e05b487087db2b3a24e41aa80771efa36fcc4d90b71f695676b4787db290d433e49c8797219d400e801893ab5b7081cd6d4f399e725a3c479893aa097147c9f94f398fb61f4cb47948ca20344e45938f61329a2ce4b9a94beb5b3325c8919ad8b3e31e5ca8499f12201447e2be911f0bb23ce4451904aa23f17842ee932a9f6724e464291231f6537e64988df902ba55726fccdf9126e24c449a83592c82438488f968f2b3a24ec4899421126660e485b8fb49bf35a3c49d88151bf252ecb9585a109ee52ecc7b906909624e62acec7532d1e24ea6fcd68f127637e4ace86191e761f1485d8fdc9e7724c4b47893b2b3a18241098f3b2156514cbcb81250c2624cc0e39075216e5adc77589390c3637e4352851b2cc65a143df87bb21764e1429b900324aa39fc75691bc9e775e5c49c89312d1e24ecace86090426184c499861b0c3237e449b86a50a36200c79d90bb0a6e24d480183f306b200ec772908d00e2585408392aeaf2f5674498968f12761824309893304260d5430d8df9126e244cbcb88032176400c92a9531223242dcc3ad87521595676b4798249bf337e4ace89329bf35a3cc3f5797853e24dad26c06b349a519aa96c93b12263ed67da893aaaeb36a46d78db129c15dee10383b50772094cb9b8ed69cf724d414893eea50b42dc21d92851cf657cab83c8fd2995655e49c8f7732ad68aeaa1893ab60b6c1449d5a1db2f24e72afec81b26653be64528ef8a53336d473258a3b24242129a8d231291538267049350ab53233449d58c59f2e69c29a3c75312753b36103953b044658943ee590bb09e4e4284cd561073e3cda7dac75331695f9677497e5262d454647b9150a7eb101c0b393f507ae0e74ab351519fee4542aafc93100ee081cb779a0eab2b24e439d857d11fa56547218e3d1c8253f4b67955f04e610047da9098ab2b5d9c4988207127236846d2909d11fa1aacaca90651b4e642c47e873b10065eaccca96a51d16643c7668eff268e3b24ab250658b3216540fa4ecd8afa3a2cc878ecd114621148329346ab2b15f4870873b014a147cac78803327e5a9493b93472b2a1594bec83df218a69cc1d993b0a4b72dc492d5375989e5e4abb3cda11b4a5d9c49d909d1b4e0574ccd8205127224c4870937526666314c3683d92b5224dcc5190f525321a1c87b910d12721cec49a86d502f239647968f972bfa687294cd0e116e236846d2893b213a369c0ae893731462ce47889abd253230e449a8cf9333624e4102968f19722ec481e8f5d156a4834c1b96f528261cec6279601192e5a94bb68179345a68acb8495b524ee01c42b2970703395d9e498891326ea33e40ae8bb113be243c4848da11b4a43841058b712ece24e4642977b2aea41648a193dd03ea54b465c8ab51672483487e91ad2df63c44c1b994b044e5bd4ad4979702ba5dec8a1820b2df646b4bb389df121e24246fc977b02ba450c10596fb235a3b947fb8637097a200c2984df9926e23dc49c8da11b4a20542be936f213a4cccc62893510065654b62973aaf2f2e1c96d90dd2a7e5e5c1ce8df92a56) (ReplayFast.packedGroup 6 0x2a94b1c94711e425fcc64d94dd2682346c87591f4abdf40345d8968f25ae2dc40528ab53386488c979920d306e5bd4ca58b3920e6147c65c9139281e342449c8c852bde586c7728295292243f464b8599164e200c89191152ec254fcba68937189e682497f950d1e0a564c9778ed9301a46c461d8b872e024d3492d96ff21c557be052820725e657ba6f2c36700ee10ec6d38de532ae0a5493882510dc60cc43ce98a0a5df200c479873f2d4a0a546f2950b2fe213dc3cb86e325de4d7c98492ad28aa62ac4269062ab275a3c40188f30e7e5a9477c85791046584c9af90631146517cc2d8eff295a61c42af869f1172564c43c9102a0e7503c49a8c3920e616640b3815d319e6a94a04955f03e22ec4af4955f20e66a94a048de51dca633c49a968f27464b5cab0856b11e624dc960829d115e22dc45c91e71f6e4bbcd3255e99272321449b829d2d1e4b5c5b88b39357a3c4489c8b271ec23b14c1b920b014a2ad4c939413222a6764b718c4f269a6aac49b873f2ec2147c65c8d09192e5a9447988032582448c45b88b925fe584ca86935f1e0a57a42b593bd2e125b4464d94dd2436491c92196ab2e026714355958f1d223faaaf4c8b9116e200c479873f1bca3b949d18ef9040e4b5c7f08fb7235610e4af4972f1db25384b87950b1dce4f6475f8799219a228c74e555fa0e66a94a048de5319e24d4103968f25ae557c21d975708520694907555fa0e616640b39241321e6a94a048de5319e5a3c96b89351272557c39f8439265e683ca4a89370bba3efc14e8f2f034a0f7c1d99074b54b633c61c968f25ae2dc4839816716726af4788913902ba2c9c7b08ec5306e482c49a940f0b32081c65c8d091b4a02ac0359241192e52545d8966131c25bd455a94132ec24454d52843b0622609c0da8428b54b24e4642955f22466764ccf84392bd244acba68c4f25fe3c740d39aa52a1a5c04b688f052d56438e64d92431f66438ac67d07302d605b449a82072d1e4b5c1ce98cf083e427484f893923b65d5c0d1920fa92a483a839c93526a35a3c103923122864b5c3a98803292a4d44a4881f51212243c45788b711725bec49b80af0156427483995d7320a081cb4792d71dc63ad4ab0919d12720684c0693930339641676b913f320a3b946f293a3298215ac7db8ed92e1e13dca3f9385229639dc9f0932f034a44aaa60cde5126e5a3c40188f30ea6081c96b956112721fbca60945328ce51fc956980d25de60f2a60c1952d8a5ceca60539389ee452a75ac8030ad6048c75a883d10fa21dc43c973b1e52698aa07c395126e5a3c96b91ad1272661c1888de512625024c0f82072ac215ac40192312df66a14ab3940f1dc647bc9c98395080244129c9c93529164e8c45788b7117220f49c9947f09ee5c3c73b938524ed6a1680694952a8e6a1449a52d7a1c224c2a56c8d52bce643cc49557daafa52b476c4fe191323f828d6c937235a424c1ca92d726320e548f7998327ae46b48498401072a64a4c878ee7235a424c1ca92f11006495c87b86ab0d4a24cc22a90892b12619439f890911661ac434f886111464612c32c5e1235a424c20083953252495cc329062ab1324c4103962531c2499c6f295893362421c76d82bd1b92372ca7859839c7238fc39f9a0eb4c7200cd315a5fab9e4e44cc055efac36638292bcc392d1e0e548d689352c0e2ce4498925716e26af478890932bde2c9c7b0994d306e482c20093192ff21bf437d8ed91dc262941399a5f3306313c103946d0daa1fbc8918cf923de235465c91390e7e325c9b3845520b2578c6428f19219e504cb008aa52e9a5cd4a729a05208a4ef40ce9745308e5d7497f94cf035660fca1e54cfaa1a2e1ca3894cf269a5b4464d94dd32e25d048fa8d1b2492491cc8c98172bb65bac921536792664d9c7fb84f9014a56bc7fe50458ad6568298cd1ad21265a3c21c98bb25e224d44989257076651b41038194ae1b24d421c90e12ef6667cbe7970ca6cf200c499936711ee3fdc35584bb263167decfb9546ae2f157c2db51ada35a441cb8b51ad90065a3c4988207072a1cfc49a87ef2dc241e43f288b91166147c8d691df208a16640b5816d126e6024b4789352dc224c410388030e7e1fbc3f291ad21c205ac2cc88b9298624dc89f994108725cdc2b596a91f264e42c04c401328260249858455126643ec98c99951d424e42985c4392d1e24c439f89350fde1f94b7088b3117222bca6190e1040e4cbc6f28f77314a5cdc2b59343126a1fbc98594ab1dba53d49c886e12ae16506401873f2d1e24d4b7088b3268624c43f787e50a3e081c8d6816d02d6411428c8515117222bca61839532825fe4cbf91ef2592578c9ef9390ae2f1cfc49897170b3264641ca8803126e47bcbbb851f2482643cc5d981726d95dde39f968f2e2e0e5449b91ef30ca5ddc40188f30b32646446a9555317622e4af3981730e25a949b6935f1d86418c43097f0ae2f0e548828401126d61962008291072a4aec428886510ce218c2bf85730afa15e4499845530ca100414897cab0cb515436693910da61b3439f880330ca5a3c401873f1f2e1d8c3f188b92e2d61963c984f109ee4b748645a0f90064db2b0dc93703d60a448298291015e02ac84e81eb1d0e2054b0d9a85341e559cc328b27224e43845d88f2d07d610e409193b12b4e)) (q (ReplayFast.packedGroup 6 0x374c8df4e2b9c56389cd245a99926e0a44d4c5a51b4a241cca9359579b42369ccab4f9d9b463e72c31c20721c2618a8fbd1f731aa48b28f2d47723c96b168399ac4abdb57b4c6f893a9fa300ec7e854dfa9be24c298dd31b35c1624ec49893a9dab41cc76a56dfa1c25b7a8ccd19912615dee870977aa8874384a215a5ba0e6696aaded5bd1275579610395e49c6f38bc71b52c181664b0449d53b5a76a24dabedd0732fb552de05994b6adc35b8449d4ed39da624eaa6dd4db1e19666e839999aa5df206c97754bba1c25952ab7c39520e655baa40d48129755abe83996aea9e74384a794dffa1c253ca8a6d0732299429e87090a6a4db0c44839926ca01f403c49b5117a22e24da9d7d3af126d667e870999eb0df4384c375561a1c255826fec0eb156947ee8708b7123f6488ad87cb71361d4aa6c1b994b25513aa675489310d5624dc1848939062637f46ff8ee5257655742cc990f21763fdc25e9829318942ee85d8309062646b49b78938a577101c95d4ea9861224e41898ea89ecb2c9c88a4f0d9672505c78651f7a3ee3d9285dc31733154bbe88683dea3b70c3418497dd23b60c2c97751db92720c2c186830930fe5f76a04955ca1c3438449851f7a3ee41ccbee4ea99d5224ea7e1cea912754bbe754893aa6db4db449d58c5b18a24ea7f0cfe112755db6839976ca2a3454449d5a5fb4be24eab59c815127546b647b893aa85341cca1458d7a0e6635ac3cd07330f145fe839917ea08f205449d51eba0e647aa816d07320593be677c893ab55b41ccd5658d5a0e66352d4eda9d127559ceb39893aa25344a449d4ecb922624ead38da71127561cec39893aab0b41ccac24de19bc224ea7f9cff31275657e839995ea8db51b449d5465a8ca24eab16d62d12756496c92893aaa27544c49d5267a4ce24eabb2d0732ec961c6c38893ab18f631c49d58a1b14224eabfcd7f912755ab683996acae4341ccb9056c5ad8a24eab2cd6591275596eb2d893aa92b525449d4fdfa0e63f7a7d1d0732b09573eae7893aaaab555449d5549aa9224eaa42d48512755156a2a893aa87f50fc49d548ba91624eaa51d4a3127547c683991f0a88b511449d53e1a7c224eaa06d40d12754126824893a9fff3ffc49d4ff79fee24ea7f3cfe71275473683991cc9d2b1d7c49d5751903a24ea6dcc8ad1275394e455893aa61b185449d4ff18c2e24eaa82c61b1275435e40a893aa94b233c49d52a7903e24ea838c9e312753a36487893aaf03242449d4fb79f6e24ea8cbd07322995206411893aa98b186449d56f3ada25b2a754d0731d51479676b91e52de55b2e64b91232d955f16a0c97c49fa33f44a629480a2234444b2a8ed6a0e741cc8cb97811266184c47b87531d195e06bc08167232e41cc49988f709f61d4c4019071117224c495393f9294941c640187532f0224c4b4793f90fba24dc84993f4a32f24c4be697809c1338248cb4efda8ee3bf4a3150fb8ea643ec8384e8d8a363a32a7ecf0f24955e06498978112724b5c03b843b0ea641cc49995cf0afa2054b4782072ac253cca7e94190ad60e54a9b80a52b5e4194a51893723de435cd6e9505126a41a4c7b84b129563fc4776937d1f16591aa7ed07312661d4cae795372f0224e496b89312ac215ac03b843b29e6081c83989330afa205449b88f729fa1d4cae780a52b5e4194a518ff1261a17848868f910972394cc7b8ed9126a1b846dc950528ae16d44159750a1af20543a9893311ee184c28d90d72ea2244cb4d8e950cbe195446788a310c23e8cc508ecb0fc53fc6499857d32c669cc2798ff0aa0b24e4839893311ee0d9ca82820731c224dc1489459207a08b4a738fd501e603c47ed578192625e04b4790731266573c39f9537102a411c8d68803309e4e443f1553792661aac40184fb309e4e448d89536a35b46b496b907312661fbc49a9253040e15f4052903d03f25acc1ce92eead6724dc10380a52d660a44839893311ee50240358fc301d203940738fdb23b63dcc20b9418a08f41cc45c92b4af0341ccbc08932ab0f63dcaf99587113212c4d42d6c31f2d374ea0c8dd2b0eb24d41b39874a5232b2c56498d10a9269cac3ac21330e95e46bc8878cae1b24d41f5970cad7b5d64a2b5073926241cc1ce839f213e107cb5e84152d1e1d4c479880325226a14a048ee123b6411c27e90bb2f854a4610392912d7a4b5cd6d8fbf00d6476c1138dcd29e541ce839820725e64a449208dc51272503ccfb8ee1341e23cc39f968f2d4a3784c91859533d21774866996530b63bfc7d594acb41f683c1488936b3ef5024cfb9adaa81f41cc6e28939040e4bcc948940f25df23cc14a8ee50e7e4904b4796a5126e683c28d8de10b2a67a497795930bba659476c5a0f8e7e5a94920820703ea1664c879a0f219a616c77f93d69b8b41cc3a988031b8a36846f24dc5840e5a3c96b975725e63714b478da302d657ba6e2cdc51b3a05b4af74dc588763b5c7bb9827035a10a2af7da8535b54bce83982072d1e4b5c5b88cb920b244e4a078d09014a02bc0558ab53386488c8068bb125e62ce4906983732965bd4af7843b00ee618cbab8dc5192e3c743a988f310063794a048ed731c2510c9a899ab034e33e461d8b27170e24dc83f881530f64454bb082912c264dd4b808e8721ce5ad4b3393372cd25dacc7f950d2442) (q (ReplayFast.packedGroup 6 0x1b543f7873b351e514c9e291ff212223843ca95092ac61a34ae39025114646ecc86871735094606a729abf2e6254329acc7f30fde51e2c6ec9332e7e43a2836c395357d3ff60e69756b51f5a3cd4789b5126230e449a900d0d0a3ff455a906d02ba63749ac9a8f0d0a4ad449895610ad64b5c103975720da5054806815d351e63747fe88030cfa1a1449a81a3034a609c8f88937227e3b7c0179181223260ec25f957ca6b324e439d87ef26b2617c49b8c4f21265eecd409a7d33724ad4c1c8b870366678cc8099812ec66714cbd8fef097e60ecc7b8ee127123b5ac1cd68f25ae2dc455a99c324463d9cc1b920b3072484482c8cf919724b6cbe39601192e5db2836cffd351e1a1c33e86850cea24c4103900d136a24d496b889920da5584bab856b23563fa4787924b21766a3c33a8687126a2264ab2893120da618cc7f95610ad65a3c96b82072eae10ec5b88ffd156a670c9118f6718722c9c7aa983724164e8c4018685227226d465c9a111672649cbb09413340a657caba8d091e3a073464b907f338a60ec6279acb294263dcb0093b5257a39acd1c98d6a17752ac49990bb330213ec6fb85bf205d41b6d4786750d0e24d444c95652d1e3ff4401867d1262081c8068911121a26d496b8939227a1cec3f7906d26b257cc84890b728a640fc0ca9419303a15ac77691ab1fd24024787870323164c148d14ffdb51e1a1c33a8931040e4034b478911121a24d496b8ffd2c32450c0b6889923d6559449c913d0e7666b27feda8f0d0e19d44988207201a5a3c488890d126a4b5c7fe88992aca4984d4786750d0e24d444c956512661a14498820725ae1cec9c388fd1272206c1ca95612eae585c2b594cb33cd49869308ffd351e19d434389351132559449986851262081c80692d7087601dcab097570ad63fa478798c924963894776970733cd498649c913d335b1fbc83695f3212242dca2981950ad646ac7f485e30bbe45cc8048f0f335a462c38192609ffb5cfcd478933126219f43428ffd09fa560477f8938ab034b5c21d80772b0224dcd3e943ab51f6a3cb4792d71c6e24e421d893100ee37fc94c8933201a0574c6e9415126a200c73287510eaa4e1c47e839d1fea24dc07a8efca5334034b47815d31ba24d40d292989c6f5a3cc038934b51f24d4d47968f1cca4e8c80e8db511fe38dad47da8f2d1e4b5c5b88b271ec2488c7b38935113216544988c391972416488e968f126a24c4c0389392086607a88ecab5300e39949d1901d040e3d5449c8c870eae36d42af911d2eae6614cbc98370876661c47f845329562e1cb2e920b192e3424a698aa524ea504c83f927d2c2e69cc9488e3f1ed263fc6279729324568ee99b9a3b25fd43a687498f6b51f5a3c49a8e331c6a1d54d21581fb03e36848f554d380ee534c98e9a2f34526a3a914d6ab34175fccd055703ae0648a4d6791f6a71b5d3481a92e333b2554c86e578582ba559ad3ec29d2ecd5d7e49a8c3b2ebd654e148938f32a559be94190af2ece427ac98cbb125ae2dc459c8f1125515346b369034aea765349068f61156a6b745935373a5ae41645b897c725b665349068f61156a5864593531ba0fe3424b4792d719724c6cd0492ff2a1a3c14d5f922526e647dcd799741275e5d4a789cab5170a4b6c789568ba16e4f8cad0583998ca318c96b815d31ba60e4b458227085e10d4a685ad596e252fc9a6911735aa5f02cb9d973219a206cc9859b9ad464832949d56934af65c4d2b929323ed47168e29740b35f66bccdc5373a6e65d9c94b59b98e761654cdc572187165c82d43da87170d676e5b8989533b659bac0dce21239955e6430885f2af1580e6e18b712c056bce5c28b7135e6606ad5adab5190959e6721856534e5518e49c87ef2d361cec36a8899227a57cc86793272b421e54c0e85650d261a34ae3972d1f2d5de6cee9778a87750eca3156c1b21e5b02b78cb8512662ce4ce5938b2de23b12c5cc93311fa5cfc71b98b9309e59e2c5cc5950d4a6b24c5c581b956a58acc0d9a7ca8fb369c6d1821307e600ec94b947d2f0a17949c659bb926a0faccdd5ab7b4d655eab64d6c9269a580464b9ab724b64bfcb65950d1e193bfe49a87ef0daa226487490f931ed659647e97aaa2b703e48ad5923ae9a635acc2c43b33095cc68919730b41f6764b8559f7992e485aa07d89535553716b748aa521c94bcea1391c29b9b01dc12e96272c91540ea81990f219a4db2b22cf731faa5912be1c2932711592e6d98dab2c96470ac1cda2f345260e2c62d1232e1560a6b7f8fb2a17703f40869900ade73214b7952bb80ee0d9c0704f0db2e26942d70d2ff31bf33e4a869221357d447639d8db5223a24e2d5fcd0919f241fcd5f522da0fe635ad05cc9b2ded5f06c4a9336a42f485cbe09123341563566438c97206967ce4998b8733e56b2e4998b872272409c82c9728ac072c9cb019735359543be10394baafeb24dc17997f4a97301dc0e3941929724f8c87756d3af6263fcb6952fb927250547bb92fb1dad4d162be9344aa4f423c9af5a49ae5244e48134e27b5923a2ad47d0851c1e48e2d36cb271ec2653489c8b392e6a6814d365953a13a5d9cbd05739ae7224e297dd2fb014201bc21d8e0932a545c60e29170b57f4894d5f5ac1a44a6b02d5fdabf23ed6b06d6091f6b0f35d74c3c9a8e9ba7) (ReplayFast.packedGroup 6 0x24ccc6e8e971f363b74279865b238d3996a6388990b2a5a3c83c893908766a3c73285792282647c38684b1294266628a0d07912724b5ca4e857d1266325c82c8b71298e2c9c7b09223337e2e1c88c8579087638f42b99141351e24dc1488c4f1ece41fc6848c870b8216fcca6928d25b63b64be38ee124126564861968f20b232e4b949793341250a48168cf89ccb3994a6397bd20f224e4b47843b1c7a612c4988e3f2282419c47f8db511da614cb4d890d1f7666643d0900928653996b47906711fe36d4732584bb09624c4833820721065a3c96b88ff1b6a41e449c94c730a6226421d9a8f032a15ac7f4870d3331612e83c893925ae10eca638e3d30a61654c255083a0f224e496b843b1dda23f44999853351e513ca0c89312aee0d9c8068dbea0cf41e449c92d70876531c71e98530b2a419c36f984b298e41e449c968f087638f4833908312622434c29969b1c7e4504bde8fbb0f521e843c0900928666662841c6df298e165488c907912726a3c841935f2e2e3a5cc6e86df20f224e4b4792d7087624dcd4785e50b8e170c9af88030a363994498908f0eae0d9c8bc820731355c5eb479717328e1bf480e949d298e5a3c83c8939351e44642ca90832e2e651c38687050bbe178c44c969b1032157ca7c8fe910f21a4cae39173200e4ddc8d1584b9dba6074b3c984a9f775a3c96b8b71298e2c9c7b09223306e313c49b949d20fe342483c8c87351e32e440193a309e2325c7dd87570eaa5284c4890e9250e33e4aff98f6ae2f4464a348683250d420e44c968f0876647c386994712621474a348f0f21065c5a833d68f293a6a3c8338e972fe251ac386851b328d51ae83c89392d1e5274a6390671d2e5fc421d8e3d30a622642ca9a8f2d86399480e8757103251aca2b906124ee13c4b074e97a98e22642ca9079127210ec94684b10b8e647abf8d1192fe22434a4e90671146531c44c859522325a6cd478e3310324a1c2af94572c2e19bc43c8e97251e16dc7af871722e61e84bdc57f1afe23b62a63d4c7351e24dc1489332a98f6a3c83c893907e652746848c8710360e2c1ce839f19f2531c84e8f95329e00cc8869667310a465c49b92332db601dc49856dba5ae6a3c83f843b2db65dfcc1d860f1266071cc7f90852d1e4b5c64b8f95252e2dc465c8937189e569482f8b3934aa67ec788983731ef4aa4cf996f531ed465eb4794c7213a3b7c8cb901cb10b6a3c83c893906ce24c2a63d68f351e4b5c83c8939298e0e2c40d9197310a0fcc21d926d00de5b6c49b8291237e494c1af82b5328e1c2c383977f107641ac43f84532b7e0ff4c15917b02e605c4c4b51bfa0f224e496b926d087601bcb6d91bf2efe60ec3078933034a43d2c7bd793341250a28dfda8f20f224e496b806f062210ec8df82571dc26214c7b89312b0652c41099985260a663a8cbd079351e465c1cf9a8305520aac9355a83b51e6a0cc30907912724b5c936919710365274d479119126e569421d806f2db6599c94d8e2f2ed21a84a6c81af2f695da649981a521e96a0e49b907912725274b47969b121a6a3c96b94c7232e206c1ce994f221a599c94b982b080a6a0c2039a55213a3b7cbb48c9716e22ce478899bf357a0e2c67c8c871972527caff96f5241267cca9f974d29ca6afca8692ff189e6822a4fd0791272465c84e8edf351e6214a4f94a131ee5c74a2992bcae3b6a3c83c893925ae465c84e8edf073a4a5c102994f221a101cbb48933080a60aca63843b2db656fc1af97392e3a403482f529ba5ae5274d4791191dc241e449c926d11fe465c21d806f2db6206cb0b929b310a63dc83492d11dba509c77786a10afa06bcae84eefa0f224e496b926d087601bcb6d8933034a43d2d41d14135063bbaa4fc579250d5da6a4e9119232e206cd4790791272621421d86a10afa23f4a6c97b52ed24b5ca4f84f928a6191c0e696daaf6b5cfc94d97b4a32f6a3c83c89390876465c18783112f420a4449b549da0f224e421d9765062241e449c9a8f126e52742008291072a629271ece391c79647ec8f90ed27ed38f644c85951c7a52acc0e90ed8ad643b283cc80320f15da696b843b30a643a4b6d8edf035e47c283cd68f0fde1cecd4790790e165da448694d4aed35da4498968f0fde24dcc03873b351e41e421d807728666214a1c87e30cfe69f4b5297caa873601cb4792d700ee1cec3f790790dfa6a3c385843b0daa50e4c22856b30765684c7b876f2a1550ced47870d0e164b5cc8f85950ad650cc9fb57698bba6a3cb47873b0fde41e438286d52d365da47dd85e30bc2177cb678e6f1ce21dfc46e9076a0d71bec37e89332e7e15f48359302af975a3c39d87ef351e41e4382870b126e56941f982910d4a3e4425d96cf24ee15cc79785d9329e5f2c9778ee1218a156cbf05807b00e5a3cd47893705221fbc39d96a30b2a200c83c87050d4a643cc6d997335925b3ac03c59511326a3cb4787ef0e76601c4da88030fca1c34b6187051222243489e99af0bc617842ef8fc120ee5b3c73b9090b35f5a3c3f7873b300e26d440187e5335e1654a3190b7351e1c3444c93f70b6a15ac49895092d194606c629180b00f5a3cc0354d58d265352cd7c38b087224dcb519a8f0522473447f99aeb1b7636c49b96a3351e0a44cd75181ad1e32e467c9180aa1322642ca969b227a))))) (q (q (q (ReplayFast.packedGroup 6 0x574d4789350076516497383952dda5ab48b797ad06c649a2973caa525ce67541139a8f126a4204941803b248224dc14895dd325e42bc1ce97af24a6494493482dd1fa15ebed4789352d1e200c99f893705226184afe966702ba60ac59c8ab50e76081c89c92d728b22dc43f186872f5e3e5c848945335925be476e94172ec66814d654e7d926613ec49b8291274a6184afe88fd0afa5d8cb338e7d23854aee49c843b06ce618c95d8dd1211a24da912c937189e5d7ab85da8f2d1e32e449b8c4f2ebe5c2ca7292252e814b9ed2a92e72f7958e68068bb0ae835a3c65c91f72e8258e4a868c9725fd4cced47893505224b5c21d9874b3f72ad4057909d201a67ecd47893505224cccd47893505224b5c5b893f51ec94e7e9cf8dd91ef16a3e49b9a8f1c3224c41038f9d1f9641940fc90f703ea05ac0b6956112721b543f7873b224632145d88c3925ae2dc45938f6124463d9c7ae91d1329a60dcb7a94131672226483f99652cc22ad47b297612dc6683cb458e1918726a3c5d892d716e23e745938f61244624c47e591d1329a60dcb7a99652cc22ad47b296e3040e07e487b9065113207d40b5816d2ac224e43f786d51cb21cec7b38f5d282659e40e381a51f2e5ec47ef95f2ad175a2c038806b278a611c85b8fdf08aa313cc6b5965b51e3864498820703f243dc8e89065113207d40b5816d2ac224e43f786d51cb21cec49999650afa386444c89390fde1b5472c873b1262514c9e2909111c23e5ca5490cb114a67c2cb2d68b2cf23e5ccb256799c7e59e2ab0cf9d11326a3c498820725ae5584bab90791f463ddc2b59aad284e206c7934fcbb51e24c40578fcb351e2ec470c8c392d1e4b5c5b88f9d164e3d849118f671eba24c40528ab51eaa60dcb7a94131006147c05780ab213a4e1c89d91230fde1b54a5b8c4f20fe424cb03960116723d94bb092f122324e8c40188991c3242dc21d8439219e5824ad08ed90aca5c3c78a907aa5e3473464b93b531ae11541e2905332324bc449998a52fb656527e5c93920f23f2c49958d7a13a325c8e6934d2c021b54b4787ef22464e1c10392d719723424c6b9a8733b64bfca868f052e066afcb65925b190a01dcb2a9720b1af081cb4792d719725d5c6ff8c8500e2611cc6b4f9db51e24c4103968f25ae43f449b9add02ba4a0c7ce851f015e200c84e9387113244ecd3e8ed71dc65054b388121127206043f786d5296e617c88c972b2bea424cd4083d7080a642485b93c51d1206740d092b4b2134b5cb38857f024243dc1039909239a5fec83a964b2f11386649b8291351e3864b379387073a0e7c0ae96fd126159beb478803351e3864102815d246244ecb3789309c336a3c70c893102da36846cf95669c3324c470c89390daa5a3c3f7873b224644f46429a8f040e2c9c7b0889917624b5c5b88cb91c86514c03593c520e647fc848909d126e42dc470879b0f2a449c14891cd192e4d7c9aa96613422115455a994d3262649c88a974d26ea5d74b98950d1e0a574492086b10d3e3ac4a5b902511461c148dd53558f364d7cd47806b126e0a443f786d50e764f1485b9119113224cc9aa84b3257215f449b829125ae5164be6903d014a1664a048fbf2b5e17642da8dfb30364434bb68f16a5734ad435584bb2b1e4ae47368f90a6ab2e14499879b26be6a3c96b8937052201c45b88b271ec2488c7b38bb126aa3e5c9c58eeb2dea3dcc9048933351e1cec64b89372246081c355935b32b21b8cba68f2f189e5a3c4018b8512666a3c3f7873b192e01ac89191391762147c05294b7227643c455a8aa52c0e12fcd7d8b39202e4c6a797d1d120ca4dc47978f4aa0e741ccd264e439c3224e436a820711325a2c721851f014a02ac84e92f3164e6a3c0528ab52d1e24e43f7873b296e581c59c97611eaa64c464292d7324e2ec45b89115189e6824c62851f100644ec3868705126e0a4444c82070daa5a2c83f93272d1e44e496b8b71197207ac0d39a812a225c046848cf9275e5c9c76a5327a9221664b6193272d4a5b3c85b972329554c9e40189390daa1fbc39d913d1132433caf993270f2a607476e96c11d921ac434f972d1d614bce499857d11fa660435584fb2ec612ec9794e43b51e22641038e1912721b54b4587ef0e764b5c5b88b271ec2488c5d891d11f7e4194ca6993121ee60dcb7a8e4320b20724b3081a7034a071c78e8ab5170e67ccc8799dd2c5667347ef95f3264e59e47cb4e43926623f4d4792d71f7e43dc103906523a2386449c87ef0e7644f444c8e4312721b543f7873b113242dc21c9285219e56842b2990f1db9390e0ca856b2956509c7218e41219e5b3c99588e10e2e5762ae8dabf07d6616cc338e8aaedb3f54add4fdfad1e3f7c67c8cb9216e47341ca8c972ed95a2e96b819922565a2aa13c93311fa15f444c94ab34e6509cae84e19b51e081c96b98632eae41e449991f11c3238848f88395078a3e8c0b591049c433f2c7df9a5b1c420e2c84c923530693f2e47e95610ad64b5c10397570a3e02940559981213a200c27d84bb270e3f2cbc89a72a0f34b5c103975723e20694a4898e102d60e747d15a8fb51e41e449c843b30a624c4cab949d201a37fc9f991f1035a0694c1394092a8d5276a4e94c71cca1fd483c8939087622642ca9a8f0e3e647cb4d87ed201223b48a096c31c7a) (ReplayFast.packedGroup 6 0x488c7b38bb11eba504c6429a0f1e0a41b48e68fbf303651649a192b72d5e1154a718c4f24594d0eb4799570e766754401851b1262081c9188cb9351e30ecabd851f23be4b5c55a91d1324e24d4ae4986329ce54348918b713386488c7b38bb11eba504c6429a0f1e0a41b48e688ff2686166459c8aa512666bcc27d97ab327e6ac49af96cb25be45fcabc8d08b0c76a3c61d957b2d1e675428d851f1262477c96b8ab523a2649cb718b713386488c7b38bb11eba504c103923102da2ce455299572246325c65c986334b63e8c83c8f1d072a33e4d79907f1a12439cd625957b51e24d496b89390876655c28f851b209624c4103807706ce696c8f884191ba5655e49c9a8f126a24c4cab97cd126e6754498893910064b5cb9f84fb2362613c2be88fd29b26a2499c82071ff95cfeb9f9a8f126a449ccea893912620d9c61d93db190e325c55a957b2d1e4b5c65c893326662c9cb2e99d9271e5d5c498893900ee10ec71d967929e55d5ebab820712615d5ebab998534d663fc67c92ff29ca5434d5f57cd80ee10ec1038dff31c25f3487b99d5100613ecac7857d11fa069c8e1928932c649dcc9f86df1c8a4e1abe6c93320f236740579adaae7f24e4b9f956f12655cfecea8803309e15f447e956f3511678649999e123625cfacead9d52f9a24c2836c38b20d94e3ea0996e333ed539e49c8c8533b25cc29d2da8f126a4b5c9d29926ade75bcc49c503d992e68eacead9d5126165c6d478935224e448c916968f197255ec61d934d2da26764b93950d1e0a5b2ccb8522dad1e32e4abd9a8f1876342464b922cb3ab5a3c96b8b7116723c44abd9a8f187624d465c93db28b267545d89661040e02944999753207a3efc9209065306e087c11680f501f203dcb7a941329ce448c9c7839d052a24dcd2d9127190a6764c0f9763351e24d414a84012d5a09ccd515763aec6313c9a696d12e4e5434782985b1c4d4e3ecea903d014a3efcd47893501d6081ca04806b21fd539ed4789351272655ca7359d5ad1e4b5c5b88b391e2255ecd478c3b126a32e4cea893932ae01dc49b8c4f224e0a449a6998d271e2c9c7b0994d192e60dc8f09639014603bc05080ed28ee5bd4b7192172f82543478290a520a650740679110a0a7414c49c50a5b51e24d449c836725ae10ec49990a5356e6afa8f0d9d51272478449c9a8f126a655c03b92fb06ce10ec103986323e2666c1cf84191c124792ccdd1f111fe01dc21d8dff351e24d449b829128b24e1cccd999502d61b8caa3822d01f203dc7ea8fd8a3c347844994fa3840e0e2c7d15053b51e24d449b829125ae10eca2c9abf23e2414c1ca84012eca23fc22895850eae66546ee86e32eda41d297dda8f126e5dd449a538fb51e24d49c792fab23369acd5f59d5b3aa64641ca873b0d4a6a3c49a8595126e47bcc87924d302e3e5cd649039343267a4295885f1fd95cfe49992b52e7e23f4a6c927d0dc2515cc839276b3ab24dccea9a8f187624d49ed957b05225dd4c5c91e1228632140b5970d2e166764a099180b17324ccbb198b8b3ab0294d4789350076675407b80eb126e5774be1926f213965c6d478935249a33e4cb8907f34a16aaed5598d4b0b76a3c49a985b357d5b26b478cb9192e24e4891957b351e30ec64299d925fe54347828935224e4b5c9168d09317641fc67c96c8a5f74b5c49c995706ce4beaafeda8f126a0a449d288fd2bfa61849a2557baaf66a1cb669a8f18764fe4a0992831a1224dc2008935052257c49d2839523de414c96b83df2fb624e48099929220e4e1c4018b71126267ecd36924111fa568a883d57b350e5b34d478c3b27f2504c9418d09220e24d29fcda8f187624d49ed8930aaf755ec49b893127f267ec95d557b954a55ec3559139164e321c39d8c8510066a3c49a92d716e25ef4498807706ce081cc3194bf176258e42ca933f16725cd4d02993b23c22e14d249a3127e242a477696c0b2772c9c89c97bd297e2ec42ca9863351e24d41b392d700ee2ad4c9d89371e8e3c3c1489705260e5b0caeb96eea67f321cb518936a97f4b5c5b894bf2e6a2ce499f97cd1e2555ee64392d716e25ef4d3689372d462ec4cf95a8792624b5c8918939087632a46538f1b351e24d403b8367040e5f1401b993b840e24dccfd9188ad9b4b5cb66893320b22e1c4988b71267e2ce4788938b26e55b3649893f92d9a5c2c95d99fb126d5c2e96b8b71267e2ce47889139164e3d84ca698372e6a6c3ab66cb85126e24c489c93f925ae2dc4cfd92bb164e3d8491196cd2f9a2ce4ca698372e6a6c3ab66d2d716e22c9c7b09223040e1aacd478935156a563cc938f5523a25a8cc1b92db12725f1c03b83672d9a00dc8c459fb814a02accfd528392624a0c67c907f2e154a0e94180a5126e02accfd5283b51e24d4941993b126d4a0e9fc92bb164e3d84ca68b3925ae0e2c21c91cd11fe4e1c89c9a8f16e22a94d369735327e6814941893707164b5c21c91cd351e24d45b882912eea66ecbd29a49170a6a1cabd970ca50724d455a8f47126e5b9c14899ba9f474b5c03b96551f454fe696b8b710a3e146c5d8893127f24a0c880581f992e5d328f0d1e1303d4aee96b8207351e24d401d83f325766754b479a8f126a00ec401873b1cfa03ac9e0926f24a624dcca987e29cfb4a0c9209a8f126a39f4cea8227043a)) (q (ReplayFast.packedGroup 6 0x36b46d58da90a3660947eb9849126e6a6414884072d460bcc37197f5100624e47b38fa90f0e499c8b384fd21b2430470f81cb33aa118c8158f3f1bf60944a41919507ca385acead9d527754d266d68dab1b5260947eb9a990dc60f1c4018f671f524d228b8c931042206240849170a2cf24c41b383ef0892085c8b38f3522754b5e49892d712720d9ca8952d7ad4624dac79c931309237e43ee913b212663ca9d7d3af200954a6b4794871ece24c4b30968f2a5224e403b893725ae4d1c7b98291316a42dc8cd8207201a53cc85397391c0a0714add840507fa56fc8589550a68f24c4b3090d72d1e0724c129a15268e5a3ca43534792724d1c7d482071ccd4b5e49896612d1e3d9c96b9487316a24e485b965904ae4032a89d513126224dcb3099a50522101cbeb925f255a5a3c7b39421290e62d4c128939216e09447e29179126208c46d493232d2e0c6409b99c0a2f345e410b89312cc25a3c7b398b52cb242dca43893929023ea486b89370522012c6e1965b1cce55d4a0c908528b6200cc548ee7006e5f9493b947b2bae51928bcc9312cc23d9cc5a90b7290e24e4a408fa921ae24dc20382910096370c76d8f7328b6200c7739179006e5fd40c597e524ee51ec1b98379289a610aa89d513040e24c2a89c931126e544c7008e7b21ae5984b51893900ee662c0258dc32d1e3ea4c5a8e67216e4214a27919a9f8b24c411881c71f8a5114b9e500d9262081c80695752d7d669612e99a4a89f24dc1488db31b623814ae14e019262435cb3089372d4624e420382913316012c6e1968f1c02513c1098fa9316a520488c95cb216e51a4801948532da4174bfa95aa9c0324c4b30998b2d1e508403b925f0462370c7008ee3026e4284b3b945a9c03662c7be9481223251a4401913aa8b724dc203829100963dcca2d97e71c025212a89c9312cc2544ca96568f92626124b30557bb12a6aaacd0c93900ea66829a4d3490f0d540ecea9502a68f67549a34fa9b3aa3ea27e1d9d51f854016cea9004aa6f6754a9b893aa1f7675487d893aaa5b6754a964fb5b3aa3ed29b6d9d526d93f86cea8fe0a3af67548eb52c1b3aa4b02a7fd9d529fd4ff6cea93fca2a367548a85ad9b3aa6b62d2fd9d534bd6a56cea9a9512755acecea96b2a35b67548d65b05b3aa6c12ab5d9d52ad56bdecea9af6b2fb6754cbe5047b3aa411a77cd9d51df16b46cea9ad0b5a76754d6956e1b3aa5b82c49d9d531255096cea942512753b4ecea8ed2ab7b6754ade5aa1b3aa6a82d4ed9d535395456cea9514ace76754b39548db3aa5232894d9d522515086cea94209d9767547655a71b3aa69c2c39d9d530e54006cea90009bc367546f04ff3b3aa3fcacbbd9d532ed51b6cea946ca8cb6754a3258b5b3aa62d2c12d9d530495206cea9480ac5b6754b165925b3aa6492a89d9d52a25499ecea9266b0ff6754c3f5529b3aa54a2af6d9d52bd9482ecea8815127561c6cea9870aa5f6754a9758c7b3aa631a81bd9d5206d3f26cea8fc912756286cea98a0aa636754a985493b3aa524aaa2d9d52a895fe6cea97f8a90f6754a4356c5b3aa5b12b2cd9d52cb1596ecea965aab976754ae55495b3aa5252ac5d9d52b15573ecea95ceaa336754a8c5555b3aa5552901d9d5240568aecea9a2aaa936754aa45485b3aa5212a2ad9d528a950fecea943ea9176754a4554a3b3aa528aa22d9d52889662ecea998aa7c367549f0540db3aa50329b7d9d526dd61f6cea987ca1a367548685095b3aa425449d50b3b3aa42ca824d9d520913ffecea8ffe9fef67547fb5003b3aa400a7f3d9d51fcd3a56cea8e94aea36754ba84f67b3aa4d1a6dcd9d51b71394ecea8e52a61b67549864fd7b3aa3f5a7f8d9d51fe15416cea9504ab536754ad450d7b3aa435aa52d9d529494a9ecea92a6a0e367548385521b3aa54828acd9d522b13a36cea8e8caf036754bc053f5b3aa277c49d5849b3aa61228a9d9d522a53edecea8fb6a98b6754a625a15b3aa6852d6ad34d2c02325cd6a903cb51f1fbca5b595785de4b92ceacc4f126e24c4cea9957351e24d414896a327e9675696b8b7133aa2ad4ce192231ece6a3c61d920d306e482c59c99572246325cabd968f21ee1aac3528933170e2ec496d96f521fa504cb718b2733ba4ed4bb08931248224dc05790792d915a3e498968f1972325cd478c3b2af66c3cb71934d32e2321449a8937224e5f04a86995722464b5c5b899d5156a670c9118f67241a60dc9059413276a3c148e88dff330212fc8364dffb51e24d4d879971190a0d9cb4792d700ee655c8918c9716e2675455a99c324463d9c61d920d306e482ca09957b2dc64ed465c934d126e449cbe0950d1e0a10ec4998dff2ade6462836d06d351e24d4148843b229a526418783111f463ddca0498d9357d6c3e49b99d516724b5c5b88ab53386488c906983722726c3c498992723a25bd4cab8aa5282e63445d885950e76200c9d295fd33c22e1c9b95971a5ae2dc4cea8ab53386488c7b39a8f18764834c1b920b32ae448cabd9413341e65c449b51d1b2ae448c96b8b7133aa2ad4ce192231ece55ecd478c3b0a3e146c5d889311eba477c8e899272826572421d8c85341e313ccb88936ab935a3ccab99d50a3624c41038cb9351e30ecabd851f23be4b5c55a91d1324e24d4ae4986329ce54348918b713386) (q (ReplayFast.packedGroup 6 0x3c3e49890e1127201dc6fb8f8b040e02948c58f0f295e0dac1b098e5339260945d88c3916e26c1459c9abd1eba3c448499a5533965bd4a098c87192e56f4a64903519722e144998937189e4d34a9e903d043e08b4d159add2a1a3c142cc90c311324df4b6197a52f6263fcb1596ab2daa431c97a552faa5e52340fc90f70456651c14f8936b28f651c3f388010ffa51047fb8e6d1c96562c7c895a9294a4022adec9311ece43845b88b85126656f4c129b051762695496d90dd1da65e92aded0932b7a0a7c49b55bd9ece474a765cff72919457649b83fd22b937dec728df71d963d9c49991ad291a4c347f89069288256f2b81d75d189e5802d53cd0935a15cbe89b8ed7227e5cba765c931014a081cc1294c503ea05b47b789369bef37dc7658931014a081ca6281f502da3dbc49b4df7926236b4ce48c3925c6325cd178c87014a43845b8820719726094d829a2b176207e48fd9add16721664cb78f5d2ea6672cb0196f52a7e6764d0792ff2a1a3c146fb8cf934ae5374d538c9a9edf24c449c829f306137de49898e511323bb46d690e1127201dc1038933278644ac2b594ab1bee24cc8d68f6f34e55b5668496d52e05672649890e116e2672401d8b271ec2488cc728ebd304a2ec48009b05329a4aa4a4c8eed2de25bd44998b39189e0b0c15682bb006e32e449c836700ee321c64b92e32c065d34d0492ff2152112cc769a70a003639475e8f67126646b4a4690011fe241a4a209a42a93324c449c8077014a081c7c590fea15324dcc6f8f3108020f04add59c992623af449c836721c201dc10380a5339242a4070949901fa4b8cc128bb104563bb45b88b391e2237f4ce196f12dea4834ca582571972321cd6e8c971eca54fcba68937189e39cc1489a091bae6b82a4cc931040e0294c1281f89baf24c449c836700ee112c1f58dd705a13af6498893906ce01dc0528207304a3af4a4c803125c2697275ec931304a531414b8939014a3af4d3c54c59262368c6d397dcb1cb24c4c729825126a0a5c49c80a5298a05b40b58ebd34f15316aae89309f6b24c41039a2b1f6963964988cb9170a43845b898e525b65314a6b8939126a0d9c1038077014a42a49f88dad18764f6cc128bb11e225994b7a9413190e325c971938d244a39cc97f98deac0760945d89602a7e324c449c893506ce51e449b54d7926224d461d93db304a2ec45c290e116e2639496d94c51e225994b7a9413190e535c9f890dd33b2683c498893512720d9c65c89332a0a33e4225825d334269c2a82d4e529ae321c64b92ff2a1a695ca6e934f193556764988939040e5672a62c931304a4e0459c58e592626094c7293811671639649880a5126224e449a836700ee081c89c8ec523d23d84593815d007603846fe98e4a25b44b449a4df9ab36698c76e5825b04a24c46fc94c52a0a3f0cc24851b040e685483492d32746226474a97510d9650fccda8ef921a224e481b8e53109265fa81bd5ed206e15aca3295a9294a21dc7af50d19f866124868884928a96856d0a89392a4254b2d0ac931342a525403b8207283242dca965495926224dc49a829106ce5254c909a151b86165410386a50a363f5c4998fc31df2643cb118da91cf6423495695d729c256a4a52965b28ca49dc43b93772a52698aa70d8491f69588e498893506ce588c76d94e10ad63ba485b992523064f82a4ac931126a24dc14883671b863f5c6fc85950d4a146c7878037292a643c9328eed1ece5bbcaeb96c31dba200c7d484f12f2149964989a153092081c7eb893329c242dc7da4de19972637aa4ac9352a5224ca6fccdf9292a424c6f054959bf252544989265127268547eb8933126e61d485b952ca4cb6124a4357d592620284bea5435a86a24c27e1cfc324c94bd6807956924864bd492391c523ed499e88b9730aa5324c41b39528a4cb24c4c2482070a3643849328939089601dca4a8de1100624d4849926707d60974785962927da382cbe25265926224e41aa92651262081c49c8355089601dc12d987f34d149969f6926512620d241a5820721c20d54b58844b00ee0664b2a8f7d02da410449b840507fa69a48da8df5267569a68708dbf236a5064d34587f816624c26e1c9311b8661fca9d89329b87370ca4a8934a9b7536cb3694d1269a5394d1d9ac09b87370cc3f89329b87370cc128fd716e24b5c55a99c3244666fc82c8b8724024d24b2e920934d66afcc249486b57f321ccac9abf31a969aed359123126224dcc12893934d6146cd4c8077080e4b8c40181331b6569ae9a49a6b25ae2ad4c128fd71b86597464b92ff353a6124a435a9d990e6afad35da6b2a1a32e4a9d8930b4d73c14498953b34d54d264988dc330922c9c6fc934912723d9cd4e9495126e61d490590b729256afed5f953b12616afea4a9224b4d74d2449c9a6b357e3784a4a82231262609496b851b353201dc201813b100624dc6d99a9d1ece0d9c7eb96732c0a36c413898f33242570c78784bf0ce219e4340952727ed58167eb960530e613f475190031c9a19e42984db392623f5c6e18db3040e059c11186792c0a37a4bf58184b4d724c428d984910065254933893734d65a8c49c8077089653ca9a4d6a3126d6a66d4c822326916a666d68dab1b523b9c2bf813b35321b8c4018f671f524c5c86b9590a69324c49a49171006e) (ReplayFast.packedGroup 6 0x5bd4a09822b33b26354a728f6112620294d3b893322b242dc7b3937f2b153d867b096d12e4e5434d2b95691b3a58acba5516d926201dc49a82070fde0c7c498935322d94566d3b90b71ece24cc8d690d722b16ad66428c87356a0c749bd4f61970a43845b88b271ec2653496d90dd189e4d32bbac931126e449cbba8c4f34ee42dcc128bb1170a43845b899152aa648040528f67126646b47f08b391e224e2cb7a920932b25e9c49c8c87089633e4d1e90d72b1645649bf90fb1ede5d4c65c92db21ba5e4c8eb96d71b3a58aad1ec931304a029410381f9126e10041488f67126646b4d1e915aaf4f6454bd398251fc22e148708b711762554cd7e90c32c556bf64988937304a3f841489a77014a081c49991ad03f26bf410f822d281e110422383eb07466a2c9e4945f29f615f486b8fed06e63f6aa07c931322a24dc49980a5040e6bf4891982517624384aa98b8516e25dd4bd38fe1164e3d84ca692db21ba313c59c8f1127165bd4bc991172dae40f464b912724024824cac940f2b9e69dc85b8f6719f248842be8fb5294616640b596cb12620294d3b90b7304a24dcc8a8b8521c22dc4aa98fe117625dd4bd38b271ec2653496d90dd189e5b5c7da816b1266081cd7e857d2946435c0fc95cf224e403cb748c852dfe01dc1b394eb0fde226436a935324066b7ab65cc9b2f36695cb658cb91e7253acac398289fb712fc7ed5a77926269dc8918c97126e60945d88b8521c22dc4c8a9553240244e44998fe116723c449c596f5241265647c5807700d651b464294ff126a30ec912974d227e5dd4bd391272e623b5c5938f611d8a4b6c86e934f19365e6c78296d5126224dcbba89331bc61004a9598bb04e633e4add9005055e32e475491a8adab5b5465c8ea9311d3e2e498991521c2081ca0c4de38802378c1cb83deb047608c4985a779262081c870893900ee5064c8a4df7926a5e7ea9086d52f3d645649899151bee6094052820703f208b449b829107d669dc8708f8b06de59144988edf322a37dcc1280a521f65deab22d64522153e2e4989a77322a37dc49b80a5040e0a44cdd8f8b29bd37de4989a77322a37dc05290e116e2081c4998b85126e313c1489af72aae0ddcc478b391d52609478897dd17626bf483291db00d65d4c64292db33965bd4baf911f1ce65f5288fc931189e24dccc68c9722465d34c128bb1126633e47b391ad1a1242cc83f9ad91d1a5e043e5934f223e448486e5af79262313cd3b8937331a64548938cf9187632e4c1297a71fc26bdc4989a771876313cc128bb121c22dc46fb8edf322a24dcbd38b271ec2488c7f0994d33965bd4b008b8525b632e4cc6912719f2029410382f305de3dcc17690df21ba4d34a07989529ca580c49882b3056e5792b01c1f92c063cc4a95903d00fa5434d2b96f306ce3dc4498822d043e33e46278937331a449c61d90e116e22c9c7b09223329a672cb7a9601170a4b6c86e934d281e5394c4a80fb040e3cc4a95807d207a5434d2b96f3239e5544c015603b12a503cb9898deb5ef6bdc7b38933235a645449b8291080256ec3719994b5ef342483f9825176243845b88b271ec2488cca699cb2dea580459c9af72c064d327f0c931014a059c11581f2a40724c4116893705ea4384a3695210e221c5405282071266480c7f0883f1d1a5e042b593e31d723c040ca8e1d21520fbc1f282c121b542a66279825176243845b88b391e2244e45938f611d8a672cb7a8b8525b64374bc992a9126e449c1488cb933ee3674854962b24cd436e16190daaa8b1f5caa25a77926264540528933235a24dc1489a770afa43fc86b80fb01d2039cc2650ff9262081ca3690feb4ef24c4c1280a5040e07e2aabd8252aad5026a049a769c6b24c410390e107660ebc0ca5915926a645437e89330df63fdc6fb8f67235a4dbac8acdf7126624d43f791192a3264547fb57a7b04a0574bd35545aa423d9c49995451c6a454276fc9311bee05b449b977512663b7c7f993fd126224cc27c80a5040e63f47ff53fd926237dcbba89331dbe4ff47f9c935261a3fc47fb90690d923fca9fecf67126646b4a9093fd254e45626fbc931014a081c49c80771bee3e2cb238931304a029410390fb339205b40fa59c9926260945d899c9187243845b8938116726af47ae8f1129d232e464b8df71f1663946438939014a081c5c289332a7a6394a748ee5209154f676b95672a7a6b74770859929fa5d4c96d99cb2dea504cb818931304a2ec4ce48c3921c22dc49c08b39357a3d74a098207014a24e4c728df71f1653f477094e9197254bc64b8077190e3d9c49991ad170a38fc71c8ee9265a13ccc7f8f1d1db64374d778fc9341e4bfc834950d1e0a462c6e090c31b7664fc87389372da6695c44c96d519f2458c20097b7106620c4bf388031fc95c0eae788992d8641a4c7f95b526fa5d34b8197a5126e313c97f90dd269a5434b698f0526bd36768708b71170a430a87dc931040e05ac0fa54fda9fa24c2c9fd82517623d9c49991ad327e58aa9afd16326fa4d7c2da883319f2695a824d04921f553a6c1294c529d236847b78936a9d324e4c1294c52a5e24cca748d9d1fae4ad2a74c93106aa01dc0528ed71efa54f4a7480f306993f5e4988fd72fb964fec9f97a4aa5f24c4c729093014a3d9c1038933235a54bc787829f126d)))) (q (q (ReplayFast.packedGroup 6 0x488c9c596f52f2634241038077312a55ecc3c965333ba58acb5597f32e4e54347829aa7192e682ab9cc9312eea313cc128bb121c241645b89661156a670c911938b2dea42cc49b8407241a4b6c86e9793080234241fe996f24126564849912734f232e4b9c83eb07e65de4c3c5739aeea24c48498937189e43845b89661156a670c911996f20b24e2c5d896f524126564b9c80ab015e0ff4d3c8cb9224e101c90692db21ba5e4c2008d09221a663489b9879269a4b0461d598daeea24c449b912706ce43845b89661156a670c911996f20b24e2c5d896f524126564627807721266634bba89311762438482c8b712cc22ad4ce1922327165bd490692db21ba5e4c03b90ef30f24d34b6b8c3b2c561c1c38599dd318e51f42d395a0b31b427c128962725826632b9cc93107fa101410381f921625dd449883fd34f232e45d890e120b22dc4b308ab53386488c9c596f5080e483496d90dd2f261004684820703ea65441e899dd2c565b5cb9c50b192625dd410e820721c265e4858982325c961e667c9878ae735dd4498912706ce438403b820730f233e42258dcd290e5ce2d3cc9312eea081c870997901665574afb81f902da4b941b894c534f161e683f9879290e321aa1ac93100ee50d46d558238892608aa29c9312eea24e4a908935304a438410383eb28a65f3c2238441076a5fdcb4f910b32ae07e2a29c931126a0fac038945312724d647b9965f21156b46d2b9ad735a13b2e8d68ecaa16724c484990b3126a4c7490b9165a8da36a6498820721c264cc71a83dea42f24c4bba8c4f187260945d890e116e224d496091fb2cc22ad410393b9167247a4c1b96f52c024aa40fc86fb0dfa325c82c8cf928da485cbba8931126a6094a3696611006081c96089d70daa36a4784955d0fb2166444c97f926a641a48b296c309ee5c3c7ad93a12b363eb483d52179272538c90b92432c5662d4b2d907132ee2e1ccee81772311490e49892c1248642dcc5a5243aeea24c4643820703f224e4a7196ab24862ec48708b7123f6598455a93b9167247a4c1b96f52c025d74a799419034e67cc9a69ab1266e3d0c64d922134ae40cc6df92e2a527321cb688f432525538e4989775040e4384cbc8227043a534c22494e2a63b24c4bba8c4f216630e4c128bb121c22dc449a92c123f6598455a820727722ce48f492a90df61bf464b931d12625dd4859982521c224d4960820703f2089c10e89372126521c49c93c3343a0e9cd45531d99f2521cbba8931304a2ec48708b71258247ecb308ab5040e4ee459c91e9306e5bd4b0081f9044e087482c8939190e68741aa8ef3263a32e4d2192172eba539455292a7354265dc5c399f3269a4cdcb68950d1936695cb7b98b51df25aaca52962b2c225a226d4c6fb2ff2690a859c93121660d9ca438938a16724c48598077290e24e2859c931126e42ccc5d8da9040e43847d490d7290e62d449c90b72cb6399c2b593c6a1675dd44988da9216660948708b712cc22ad4ce192232126081c5d8998d0dfa1bec96093b903f22ce490692a9306e24c4bba9825044e08747d48c97189e438410390d7290e62d4cbb8939190e567485b965b170e65e473394bd2832626c84298d525c6095cb9c92ff233642c49728e0507be45741d383471bc1663649897751f52313c49b90e1040e30eccc68dab19f2435ca43907f316a628c49c8c872b3a42dc01d99791cce421412b973921464ab2c51c9312eea3ea4870820721ae521c49c98a31ccd4ab6956977512622c9c8708b712cc22ad4ce19223192e313c49b9059176202cc65c80c715922a949e98f57277e3d8cbe3979329b54ab697281f89b5724c4bba820721c266ecb244da9aeea24c4c1290e116e2598455a99c32446325c6278937040e2ec46d48dab1b5a00dc95695d72c8224dcc5d92ad10063b9c1798931212643841038fa921ae521cc5a97591272596ca3293ef1ccd59067d49641126201dca438938ac835904498820725824622b20d98d2c824234a3c8b2707ca0fbc7aa90d7290e60dca998939190e5bd4c7f8e672ebe5d34bf492ff2c86637abf4c9312eea081c07081f9044e5fa2aebc931006e36ac6d4870b2bae4232859d7751262200c49b909321c2081c68498bb1f5242cc86b98b5127242dcb2c965b1cce55d4a0c856b1ee64f1c7739759255a20ec9f7c70b2bae50c2956c93121264ab438393eeaeb33ea44279758a78f24c4bba8937304a081c87094192aea3dcc0e2893932f2567486b8fa91006424c84293c704ae5ce48cd8f1b34e2604cc5084f110c2213c70687070e1620ea706c9312eea13f470682711dda428c9728e172922657499e8599219150c6bba893106ce5bbca185775aeea24cc95a930d1ece54dabbad7751bee32e4c8a8eeb34ee24d449c87ef1ece425489488990daa550487c9544b4ef24c4c128df7197255740b694c52eea69dc8b68f6f126d45b649880a5304a53148b69093306224da6fbd775126a3d9c49991ad1bee1bf437d8ff72aa64dbc49c4df7aeea24d4aa989390fde64547758f67113237daaa9c931304a029410381f904562ec487099152aa62dc45c2915921ba695496d515992620294c8a9a772eea43841038935126645649868ff120d245b4643844b088660940fc821f045a1124a718cf918722e145b8955324022ec47ae91fb2716) (q (ReplayFast.packedGroup 6 0x573c3708ed8a26f24c4bba9825040e3d9c49b948d053a6384d1594e321c201dc87b829f197226441508bb116e24f7459c8f112d1e2ad48f498372dea313c61c9601126a4aa49fa9059227244dc22593c32976594c8958b8733e6510c2b5909f2ace2c9ccee8c9733ee06840d2934d1dc241941ea93a32ec258acd6a88032d565434d058f0535a60eac44c987d1a120f247d48def1f6e643c3718db92cf23f9289bd775126260941038937053a638415090e1034e06cc895806b227e44dca045a2baeea24c449a89390fde3214c1282071ece24dca46829d31c243dc14f8cb9212630e48708b7127ba2ce4788968f156a47a45d892a9189e60dcb7a93f52272200c89194b70fca68acca89adb0a2a16641ea8b271eca01aca1297612992683c895999f038e069c78e91a12e025aacab58d0923de643cb3c979ea91b24d4a468e692eea24c4c1290e11ece5a3c64b8935291a51b467c8bb116e2081c9ee8b391e222ad48f498372dea313c61c9601255224dcbc08e8d22724e7cbce8b271eca2264bb0934d272207e40598cb92f821a7c3558b872e02409cced9ad535564884a869a572c4a682cb55962d345a3d44ad49892af8324c47b39825272252442cc820703f224d4a468c3919f24e7cbce8899126e4fd4b1297c118ca56d4b6194cd0e2652dabe0d77512625234c1282071ece4384b47939110064f74b1281f9016632e4a4885991872313c55a8b71176233e49cf979d1eca4d3449a88992746325ca368b391e2247a4c1b96f52c024aa49fa99f72f825394c6f97f91f5258b4745972b31c539a649c9095284a39a4a8c5625aeea24c47b3820727225a3cb1293f534c613c473f9038a7235dd44988935291a30e467c939f2f3a22647b3968f1006081c87b9391197202cc79c87d70f86646c832912d2d864df473184bb1bf256e29c8c9312eea60945d890e116e2081c7b393dd16723c44b478ab523d260dcb7a8c4f1872580495494e333ee523467c8c97273e5e747b2934d2f82488487b893511324e8c401946d126e4fd4c6f84011f524464b1697f92e564e4476c87872f223b844308e351d160e5cc9457f992625dd461c8c4f304a43847b3968f156a081c9ee8b7117623d949a68b391e2247a4c1b96f52c0262545939761291a33e449a91392ff2573cb8a9292a73f5dd4498982521c23d9cb47880316e2081c9ee8b391e222ad48f48bb12552313c49b98372dea5e047468ee31b46369ca62816b31b269d4a4398e119725bec68494e3273e65f2d3ac9312eea60941038f671b4e6384870968f156a4f7459c91e916e22ec4cf99a751ec94b1655291ec9c6b24c4c12909f35b55e764988f67304a5e72a46d775126260948708f672d1e200c49a948d0fde38d449b820727ba4fd436a946d22ca64cc88692c530ce2264866950326da43dca558f151cbe58942af970f20d15236bba89311c6a24d449b8f6721c2081c9fa893900ee65e49e19653344644ac2b5948d038a3ea4c9988990772459486b986735161014b0b94ab2b7e4e74d3993ed09e2627a71ac935126251b471a548d926a24dc2009165a2ca24c2bced7672f09521e49898250a3e4e447729ada9ecf3d9ca4389389ecf24dcbba89311ece609410390e132f201dcbce948d126a4b04a4583552cc224c4bba948b06aa6094a4689352582438403b8207089652ec895981503f255740d1816d21a63df4b975661acc207e414f8f092aba531479c821d044e16640b688032a9266d43f4991b11325b0c7be87f52c8e38ac6e990b70892251477991532e1e152cacd8fe71d6d454ebba8931126a2264c12979d2cc24e8c7b399b52582081c0fc90f730fa454ccbf8fe7228a152cd31967d2595522e498948d126a4b047b380772f3a081c401948b23a65034cfc87f50fda24c47b3948d126a4b04bce939b0a3261f41038077319224c444c8f673542081c7d48ef9223237bcaf6900925ba157c0bb85b4a91b24c4bba8f67192e6094870905916e252345c3920100ee5e74103913917620d9c89393db258247eccdf96f5241254c465c93b916726954401948b2dc2474ccf9940d0a3236fc8408c870e3254fc5939993339a67dcbae89312eea081c870987d29724b8c97f950d1e0a6b449d994dcaa634f6c498828f304a4b041b38f6721c201dcbce82072aba531479c9a7902da200caa483fd07ca3df41ef8dd3103642dca9853db9262449c7b3982521c2081c148943527b669e417883e52862411c7d48e66a7b724c4bba8c3b27b660945d8948d21c22dc4b308ab53386488ccdf96f51ece5e744018ecd241a67cc9c796e3167233e464b8b87227232e4aaa94e50a3e4204593999321ce625481e950d34ae5bfcd05548d92625e74a46851f01665552a46cf6712625dd4c1290e1040e07e40d39661235a399ca4692a72ea24e447fb84bd33015e767b3979d290e24e2bced79d170e5dd4498982521c22dc4b308ab53386488ccb7820732f201dc859909320b22ec49c596f5241224dc6279959080e10041fe84052e7224d461c9a2f25b632e4059955d298a0d540b692171efa112cd118e2b24715e768598937235a443420384010afa5e747528ecab45f24c4bba820721c265e403b8c65345e68a4a6987010dfe592484290b7336e067296dd775126260945d890e120b22dc4b308ab5241a4b6c86e934d3386) (ReplayFast.packedGroup 6 0x5e4ca368c3b269a6254954957b164e5d84148913904a25fdcd3c8cb91fee5dd44988da719f2313cc128bb121c22dc41038f6727ba2ce4788968f156a47a4c1b96f521fa3d94bc989372c02449c954946d18764d34abd829104a25fdcd3c8cb929ca3b94c4a8b272ec24fd489c840104e6325c81e950d34ae48a4b808ed334be4b147a582ed2dcd3fde8eb98df190e5c9ca8c96e92dfe5c04d2f84bd1fed41fe49897751ece369c83f8397126e5804148840121fa5f646279825176243845b8820727ba2ce4788968f156a47a4c1b96f51eca5e4c89392a928da30ec9a6957b19f26254642934f2e4e488449c952121ae404cb3f976b192e448c9628c9b2dfe5e6c7d99a56a0ff24c4bba89372c02449c6279825176243845b882071ece4f7459c8f112d1e2ad48f498372dea43f47b2979328da30ec9a69895190a4d3c49c8cf9255255ec684907f35b1369e49897751b4e3684a3689371ece580414893f5040e43841f5977b286a66ec885945305e65922a36c93121fa24dc7b396010522438410393f528da4e8c44c8ee31272425440196c51dca3a248b283eb317664cc886904730ce599c9b69519209a52aa744cee312725b14772952111324e8c7449518ad8b5dd449890d71ece4fd477189390fde5b14a90982529fe2264870820727ba4e8ca3698e11c6a427c87b8ee120ca6a54c87912b2cf23b74d0b855f1e053b8e49897751dc658041b3982521c251b46278bb116e2081c7b393dd16723c44b478ab523d260dcb7a90fd1eca5e4c5939761126e449c14892a922724b740fc949131c202cc057825119724f0c67c94f312625dd488c8fa921c2081c9d1946d09f63fdca8a9339216e5c62a79cb8729e6071c0e48f73210a5c046d6826d222e5b5c9719aab29ca41641e983d11e9a325c81e8f3331be54340279a5721aa537479b8c9b032a6ad4b685059aeea24c4c1280b3197202ac49b9601224e3d9c1488c4f21c25a3c55a820727ba2ce482c8b7122722ec46f182d131be031cb938ac91b894216bba8931126e5804c128f67040e4b740fc98e1278653cc0e381c91ee60944a488fa921ae200c1b3829127ea421477380372c4e36f41e897e712625dd47b3982525ba52441e8960105720b0c1e9820721fa4384c7093c319f207e40598cb9015e5a3c88c8367156a4f7459c8b272ec22dc45d88f65126e0a4489c82733112405c7a59a5f2e0236f48428f332aee3e040288daf1e8a371aabbc9312eea313cc128bb121c22dc41038f6727ba2ce4788968f156a47a4c1b96f52f26445c49b9601192e0a44954957725c66ad49d757e7afce5af2a79c93121ae2264a3696011ece4fd410394f327c642dc93195a10e0e52da962c9312eea60948708f672d1e2ad410393dd167243f45938b7122722ec49624dbd926251b41038dbd23194f0ebba893121c251b449b96010522081c8b293c3344644ac1f5840507fa0eac0e28dcd04da45f296ed7751262446486b90e11ece200cb008367126e0a449fa820721ee087411392dd2c5a4594d1183eb04ba0ff4d3f936d1b9a4cec9f6562d9262446487b92dd113251b4103962d26a63694498889928da38cca43972b1c7e59e42b293e0ae575dd44988f672d1e081c9d18e332e562264a36962d1f52200c9fa97911db94d4ebba893122323b8cb00836721fa2264c128f67040e4f749d1946d2f023a349fa909f1c6a41949a98ee1321e5b0c76c8edd0abe13c42da92c32072177c80352dd92625dd47b398252d1e081c9ee84bb321e166496e9231242538ce498820721fa2264a36962d21ae3d9c40193a32c025e047468e330b26157cc388db91d0a6304c49997f24c61c6c388887710f216d48048f2931153b8ebba8931304a43847b3968f1006226410393a328da24dcb0082912f023a347718da31b4e43bca62816b31b2521cc708cb92df65accb16972b270a55644989775304a43847b3968f189e2ec45b8820727ba2ce47888ab523d260dcb7a90fd1eca5e4c5939761126e580489392a920b244e40d39679170e5c04bb591172dae2a94d5590e531be5ba4b935559aab253cc85b8eb4a1fb24c4bba89371ece58041489825040e057487e976707e600ecc159785044e53fc03b90b106ce61bc9199198ac035dd4498982521c22dc41038f6727ba2ce4788968f156a47a45d892a9189e24dcc1b96f527ea24d461c9601291a424c14e829f31c232e4d1594e3226e33e489f91df2f0a69d4b3d934d351e475a89fd775126244dc67c9825040e3d9c49b948d053a6384d1594e3053e32e48498bb121c22dc49ee8b391e225a3c55a91e9306e5bd46278c392c0224d495493f51eca4d34abd989529ca44fc87d95cf2eea24c489f8da31dc6521c7b3982502d6081c49b948d053a6384d1594e3176243845b893dd16723c44b478ab523d260dcb7a8c4f187258047b2934d312a4aa4abd8b272ec224d489b889900ee43dc14f8cb92272325c81e922931be2a94b8091ed2b32069cac798d10ad64f82ae7da572a1a5c9ca5b96d10fde321ad47da8f190d4f869f090b729e544fe4989775226e33e47b38937291a0a7c65c9825176243845b8820727ba2ce4788968f156a47a4c1b96f5189e30e4b00829d31c268aca7192a91eca4d34abd94e5312a2c9cbb0893527464fd489c913f1dc2325c81e950d34ae48a4b8091ad332a))) (q (ReplayFast.packedGroup 4 0x637c64397272a424e5caf396e92ed6502cb7f54e5aeea24c4c1289371ece5804148946d2f0250d467c8c4f176243845b8820727ba2ce4788968f156a47a4c1b96f521fa3d94bc99127255230ec9a6957b298a32e4a72836732f2200c83f98e1044e087487b9895164e5d849fa9139213e419464b903d2a1a637cd2b840124525c048d681a71da6665470786e327923d2c9b88fe2a98b5dd449896012f020d9cc128937052251b4a1a820721c265e403b907f31c2089c10e94c534f257dcbee99a3061a38a41f282f107fa5fdc9e596df2dde3cf46f48decaf0324c4bba982521c23d9cb478803040e41fcc7090f7126e58048938c4f17622dc49ee8b391e222ad48f498372dea43f47b2979328da30ec9a69895255255ec593976105225e0474693f5227224e464294ff2a42448c9a78e35213e5c9c03590652de632e479c87c3219e325c64d979b1e0a5464b528e8b2e765b0488689bf2b6236a43198cf92e0260a4d2b56f392625dd449b9601224e313cc128bb121c22dc41038f6727ba2ce4788968f156a47a4c1b96f521fa3d94bc9946d18764d34c4a8c85269e5c9c954957b2a1a3c14b799a5735ae6b4a83fd07f2eea24c46d38cf91dca24dcb009127189e60945d890e116e2081c7b393dd16723c44b478ab523d260dcb7a90fd1eca) (q (ReplayFast.packedGroup 1 0x81c9ee8b391e225a3c55a91e917624aa462798372dea44e487e8b271eca5e4ca368c3b269a55ecc4a9781286a33e4a628cb929ca05acb5998d923ae) (ReplayFast.packedGroup 0 0x1775126224dcb0091271ece0a44c1290e116e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a0088040000000a0009000000004000800004000000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a0088040000000a0009000000004000800004000000824000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a0088040000000a0009000000004000800004000000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 86, 107, 122, 156, 159, 173, 175, 206, 215, 219, 229, 231, 234] 0x4a0088040000000a0009000000004000800004000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
