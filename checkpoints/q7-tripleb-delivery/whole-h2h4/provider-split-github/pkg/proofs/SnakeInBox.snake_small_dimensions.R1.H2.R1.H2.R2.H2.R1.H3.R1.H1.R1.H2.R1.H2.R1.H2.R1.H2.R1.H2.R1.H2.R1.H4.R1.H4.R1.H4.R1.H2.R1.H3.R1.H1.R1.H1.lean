import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x12263d272)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021fc3b86f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x152e9e28e)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1d61b43582b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1b235464859)) (.fork (leaf 0x17a2744d88d) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x141852)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e635469893)) (.fork (leaf 0x1a228448889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1706d929e)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ce31c53867)) (.fork (leaf 0x16629451883) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x13e84c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc698b3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x15a2444688b) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1616bb296)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe1bc35867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17e27c4d897) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x144858)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc5d87b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x188f0a2ac)) (leaf 0x1b633c668cb)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d22a452889) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 32 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 54 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 43 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x129e4c276)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b21e42c855) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1a233c6388f)) (.fork (leaf 0x18628c41803) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x15a6ad292)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfa1b43582d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x141e7c284)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xe619c31843) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1aa25449815) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x153876)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21d42a835) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x15e2a4538a3) (leaf 0x10e615428)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1376674cc)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xba1542681d) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e2344668c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x14d86a)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021c43786d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d639c718c3)) (.fork (leaf 0x14227c4e899) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14c691520)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ce1dc33847) (leaf 0x7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d62bc558a3) (leaf 0x11a62d26e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 5 (by decide)),(inc h 34 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 48 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 38 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 44 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x125e44274)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2022043c841) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x156ea6290)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1ba2f45089d) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13ee764ea)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xd619431843) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x102139) (leaf 0x1e635c69893)) (.fork (leaf 0x16626c49883) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x176ee62a2)) (leaf 0x1181c5)) (.fork (leaf 0xfa1d439865) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x10c611266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x134e6227c)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d855) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e2344678cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1646c1298)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c2782f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14968b514)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xee1a433827) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1b22644a889) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2b7)) (leaf 0x1d63346588b)) (.fork (leaf 0x1021e43a869) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x116e2626c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 33 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 47 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 40 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 37 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 51 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(start h 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x12de54278)) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1b617c2d853) (leaf 0x1f63d479873))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x19e32c6384f)) (.fork (leaf 0x13623445883) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x15e6b5294)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba3546689d)) (.fork (leaf 0x14227c4b81f) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x144e82286)) (leaf 0x1722d452895)) (.fork (leaf 0xea1b434865) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea35462895)) (.fork (leaf 0x1ae2644b893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x15587a)) (leaf 0x1a232462889)) (.fork (leaf 0xf21dc39867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11161b268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x13a66d280)) (leaf 0x1101b1)) (.fork (leaf 0x1be17c2d81f) (leaf 0x3e83f07c0f51e43905a074))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ae354698c3)) (.fork (leaf 0x12223c46889) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14e8ec)) (leaf 0x1a631461883)) (.fork (leaf 0x1e61d439853) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844f891) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x14f69728c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe21a432829) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1b627c4d893) (leaf 0xed5d33a4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1f61ec3585b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2c4568a5) (leaf 0x11e635270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 35 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 42 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 39 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13a8c4)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da3746684d)) (.fork (leaf 0x1021fc3783f) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x148860)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13de744e6)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1b635c69893)) (.fork (leaf 0x16625449883) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1736df2a0)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x133e6027c)) (leaf 0x1822c4578ad)) (.fork (leaf 0xc21742d855) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19a2b44688b) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1626bd296)) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1be27c4d81f) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x148689510)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee1bc34867) (leaf 0x110a1f))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1722644b889) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x18c7112ae)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021e43b875) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1d638c6586b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 33 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 55 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 37 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12be50278)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x10c159) (leaf 0x1ee3d4798b3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3446788f)) (.fork (leaf 0x15226444809) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x15ceb2294)) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1b43284d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x142e7e284)) (leaf 0x1ea2d459835)) (.fork (leaf 0xda1a432863) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b235462895)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x154878)) (leaf 0x19231c62889)) (.fork (leaf 0xea1942a835) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x110619268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1386694d0)) (leaf 0x1e22c456891)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e234466891)) (.fork (leaf 0x13e23c4580f) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x168eca592)) (leaf 0x202304588a1)) (.fork (leaf 0x1021c436851) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e639c718a3)) (.fork (leaf 0x14227c4e821) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14d693524)) (leaf 0x1722dc54839)) (.fork (leaf 0xd219c32849) (leaf 0x6704e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1762744d88b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba334658c5)) (.fork (leaf 0xf61cc3583b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d62bc5582b) (leaf 0x11c63126e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 35 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(inc h 49 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 41 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 38 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 52 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 44 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x13b8c6)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c855) (leaf 0x2023c4778d1))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x14622c41803) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1498e2)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1b435865) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1428d4)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe619431823) (leaf 0x112a23))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e634c49853)) (.fork (leaf 0x1aa2644a893) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x152874)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1cc32835) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x10d613424)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x13666527e)) (leaf 0x1822c457831)) (.fork (leaf 0x1ba1742d84d) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e2344678c9)) (.fork (leaf 0x13e2444788b) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1656c3298)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10116f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14b68f28a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023c470881))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2bf)) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762b45588b) (leaf 0x11862926c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 38 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 44 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(start h 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12fe5827a)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc59873))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x19e31c4784f)) (.fork (leaf 0x19623c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14b866)) (leaf 0x1822f45689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1be2fc5089f) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x145e84286)) (leaf 0x1722d44a835)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16e27c4b893) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x185703604)) (leaf 0x1d234464889)) (.fork (leaf 0xfe1dc39837) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1722a453889) (leaf 0x1358ba)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13b66f280)) (leaf 0x16e2d459893)) (.fork (leaf 0x10915f) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1b6354698c3)) (.fork (leaf 0x14224446889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14f86e)) (leaf 0x1c631c61883)) (.fork (leaf 0x1e61cc31853) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1822844e891) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x150e9a28c)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1d21a432829) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1b235c4c859)) (.fork (leaf 0x17627c4d81b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba3446684d)) (.fork (leaf 0x104a07) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e23bc758af)) (.fork (leaf 0x1622b44682d) (leaf 0x139842)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 36 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 60 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 45 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x12363f272)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa15422815) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x760d419813) (leaf 0x19a3144684d)) (.fork (leaf 0x1021fc3b83f) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x153ea028e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1b23544c859)) (.fork (leaf 0x1ba2f44e89b) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13d673282)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b635c698c3)) (.fork (leaf 0x340580a012223846010) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1508f0)) (leaf 0x1aa324628c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15629c51883) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13365f27c)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63cc59873))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x15a2744688b) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x161ebc296)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3382f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x147e88288)) (leaf 0x1722dc4b837)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13225c4a889) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1578fe)) (leaf 0x19e3346588b)) (.fork (leaf 0x106a0b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1d22c454889) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 32 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 40 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 37 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 43 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13c848)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f63dc7a8f3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be3446788f)) (.fork (leaf 0x15224444809) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x15b6af292)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe21b43284d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x14267d284)) (leaf 0x16a2cc52835)) (.fork (leaf 0xe61ac31843) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1aa2744c895) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x17def42a6)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1d432835) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1111e9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1348b8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x137e684ce)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742681d) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c234466891)) (.fork (leaf 0x15e27c4788b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1686c9590)) (leaf 0x118a2f)) (.fork (leaf 0x1021c437851) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d639c71863)) (.fork (leaf 0x1822844f89d) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14ce92522)) (leaf 0x1822e45b839)) (.fork (leaf 0xe21a433865) (leaf 0x5602c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1762744d893) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d62ec578ab) (leaf 0x11b62f26e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 48 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 58 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 52 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 44 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x126e46274)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xc21642a849) (leaf 0x1fe3bc678af))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x20220430841) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x157ea8290)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe21b43584d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1b634c6585b)) (.fork (leaf 0x13a2544681d) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13f6774ec)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1c61ac32863) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1776e72a2)) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1d439835) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a473869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x10ce12422)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x13f84e)) (leaf 0x1622bc54831)) (.fork (leaf 0xfa1742d84d) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2744680d) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x164ec2298)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x149e8c516)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1a433847) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1b22844c889) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2bb)) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021e42c839) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1762b4558a3) (leaf 0x11762744c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 33 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 40 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 56 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(start h 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x13d8ca)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc698b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de33c6588f)) (.fork (leaf 0x13623c45883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x15eeb6294)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x10a16d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1be2844f88f) (leaf 0xfc5f125c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x145683286)) (leaf 0x1722d452835)) (.fork (leaf 0xda1a432825) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x184f022aa)) (leaf 0x1d232462889)) (.fork (leaf 0xf21dc33837) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x15229c52889) (leaf 0x111e1c268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13ae6e280)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ae35469893)) (.fork (leaf 0x16224447889) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x16c6d129c)) (leaf 0x19631c61883)) (.fork (leaf 0x1e61dc39853) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c22844e899) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14fe9828c)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1d21e434865) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23646b899)) (.fork (leaf 0x1b627c4d88b) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1a23346288d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x11f637270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 49 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(inc h 42 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 60 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 53 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x125643274)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x155ea4290)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6589b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e6754e8)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xce19431823) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e635c698c3)) (.fork (leaf 0x13625c49883) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x151872)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21d439855) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133836)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13466127c)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21742d81d) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1a233c668c9)) (.fork (leaf 0x19a2744888d) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14c868)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1005f93f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x148e8a512)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ce1bc34867) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1422644a889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2b3)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021e43b859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1762bc568ab) (leaf 0x13683c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 33 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 47 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 40 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 37 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 43 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(start h 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12ce52278)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xf617c2d853) (leaf 0x1f63d4798d3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1922a444809) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x15d6b3564)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda1942682d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1c23746689d)) (.fork (leaf 0x14227c4b88f) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x143856)) (leaf 0x17a2e45a895)) (.fork (leaf 0xd219431825) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3646a895)) (.fork (leaf 0x13e2644b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1816fb2a8)) (leaf 0x1b232463889)) (.fork (leaf 0x1ea1d432835) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x110e1a268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1408d0)) (leaf 0x1e22c456831)) (.fork (leaf 0xbe16c2781f) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1a233448851)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1696cb594)) (leaf 0x18e31461883)) (.fork (leaf 0xee1d439863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1c22844f899) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1468dc)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d21a433865) (leaf 0x72064))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x19a32c6284d)) (.fork (leaf 0x1f61ec3985b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1388c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 35 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(prev h 49 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x128e4a276)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b21642a849) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be344678c7)) (.fork (leaf 0x14624c41803) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x159eac292)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14167b284)) (leaf 0x1e62cc49833)) (.fork (leaf 0xd619c31843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea35469895)) (.fork (leaf 0x1aa2744a893) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a6ed2a4)) (leaf 0x1ae32463847)) (.fork (leaf 0xea1cc2a835) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c64869)) (.fork (leaf 0x1131a5) (leaf 0x10de14426)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x136e664ca)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1a233c48851)) (.fork (leaf 0x19e2444788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x165ec4298)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x108a0f) (leaf 0xba15426845))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14be9051e)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xce18c23827) (leaf 0x5))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13e2744d88b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d62b45588b) (leaf 0x13783e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 34 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 48 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 41 4 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(prev h 38 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 44 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x130e5a27a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc718b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4784f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x160eba296)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x146685286)) (leaf 0x17a2d452895)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1568fc)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1622a452889) (leaf 0x113e2026a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13be70280)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842f851) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b635469893)) (.fork (leaf 0x1a224446889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x16f6d729e)) (leaf 0x1c632c61883)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c63867)) (.fork (leaf 0x14227448821) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1478de)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1d61b435863) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1c23646a899)) (.fork (leaf 0x17a2744d895) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3446684d)) (.fork (leaf 0x1021fc3d86f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2b45282d) (leaf 0x12163b272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 39 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 54 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x122e3e272)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1aa1742a815) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3346288d)) (.fork (leaf 0x1021fc3b85f) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x15369f28e)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1d61bc35863) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ba2744d88d) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1418d2)) (leaf 0x1762d459833)) (.fork (leaf 0x1021842c821) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e635469853)) (.fork (leaf 0x1a22c448889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x150870)) (leaf 0x19a324628c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c629451883) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x132e5e27c)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc69873))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x19a2444688b) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1616bb574)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1ac3384f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1be27c4d88f) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1448d8)) (leaf 0x1722dc598a7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x15787e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x104177) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1722c454889) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 32 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 37 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 50 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x12a64d276)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b21642a819) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1a233c6384f)) (.fork (leaf 0x13224444809) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x15aeae292)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x141e7c4f6)) (leaf 0x17a2d459835)) (.fork (leaf 0xe619c31823) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x16a2744c895) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1538f6)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1d432855) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1101e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134838)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x137e6827e)) (leaf 0x1622b454831)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1fa3d479875))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1a233464851)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1686c929a)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021c437869) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d639c718a3)) (.fork (leaf 0x14227c4e891) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x14ce9228a)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ce1dc33827) (leaf 0x87))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2744d81b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762bc5588b) (leaf 0x11ae2e26e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 34 7 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 41 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x126645274)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c5786f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x20220438861) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1576a7290)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe21b435865) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17a2844e81d) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13f677282)) (leaf 0x16e2cc51833)) (.fork (leaf 0xd619431823) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x10b139) (leaf 0x1e635c69853)) (.fork (leaf 0x1a62cc49883) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x176ee65ca)) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a29451825) (leaf 0x10ce12266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x134e624c2)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2744680d) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1646c1580)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x149e8c288)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ce1dc34867) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1722844c889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2b9)) (leaf 0x1d63346584b)) (.fork (leaf 0x1021e434839) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1d632c5586b)) (.fork (leaf 0x15e2b45582b) (leaf 0x11762726c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 33 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 40 7 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 56 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 37 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 51 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(start h 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x13d84a)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xb614c2581b) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be33c6588f)) (.fork (leaf 0x19623445883) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x15e6b5568)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10716d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ba3546685d)) (.fork (leaf 0x17e2844f88f) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x144e82502)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xda1a432845) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea35462855)) (.fork (leaf 0x16e27c4c897) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1558fa)) (leaf 0x1b232462889)) (.fork (leaf 0xf21dc39837) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ce2bc53827) (leaf 0x11161b434)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x13a66d4d8)) (leaf 0x1121b1)) (.fork (leaf 0xfe17c2781f) (leaf 0x1141f5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x14224447889) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x16bed029c)) (leaf 0x1c631461883)) (.fork (leaf 0x1e61dc39863) (leaf 0x20238440861))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1822844e899) (leaf 0x106e0640a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14f69752c)) (leaf 0x1722d454839)) (.fork (leaf 0x1d21c434865) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1b235c64859)) (.fork (leaf 0x17627c4d88b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da344668c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1da3345686d)) (.fork (leaf 0x1622b45288d) (leaf 0x11ee36270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 49 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(prev h 42 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 39 4 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 53 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x124e42274)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3344684d)) (.fork (leaf 0x1021fc2f83f) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1488e0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63746d85b)) (.fork (leaf 0x17a2844e895) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13e675282)) (leaf 0x1762dc59893)) (.fork (leaf 0xce19431843) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b635c69853)) (.fork (leaf 0x1a625449883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x173ee02a0)) (leaf 0x1aa33462845)) (.fork (leaf 0xf21d439865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x10ae0e41a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x133e604be)) (leaf 0x1622bc56891)) (.fork (leaf 0xc21742d84d) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x15a2744888d) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1626bd578)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1ac2782f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x10c147) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13e25c4781f) (leaf 0xffdf83ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1a433827) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be35c698c7)) (.fork (leaf 0x1b22644b889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x18ff1862e)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021e43b869) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d638c5586b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x115623444)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 33 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 40 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 55 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 37 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12c651278)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xbe1742d81b) (leaf 0x1f63d4798e3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1a233c4784f)) (.fork (leaf 0x19226444809) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x15d6b3294)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1b43282d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1c23746a89d)) (.fork (leaf 0x14227c4d897) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x142e7e4fa)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xd219431845) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b235462855)) (.fork (leaf 0x1aa2744a815) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1548f8)) (leaf 0x1a232463889)) (.fork (leaf 0x1ea1d432855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16e2bc538a3) (leaf 0x110619430)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x140850)) (leaf 0x1622b448831)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e234466851)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1696cb29a)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1822844f899) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14685c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xd219c32829) (leaf 0x6a054))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x19a32c6288d)) (.fork (leaf 0xf61cc2d83b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d62ec558a3) (leaf 0x138840)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 35 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(inc h 49 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 41 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 52 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x128649276)) (leaf 0x1de2fc588af)) (.fork (leaf 0xf21642a849) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c6588f)) (.fork (leaf 0x18622c41803) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1596ab292)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1ac3284d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x140e7a284)) (leaf 0x1e62ec59893)) (.fork (leaf 0xe61ac33863) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba35469895)) (.fork (leaf 0x16a2744a893) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1528f4)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23a473869)) (.fork (leaf 0x10f1a5) (leaf 0x10de14266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x136e6627e)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1a233c64851)) (.fork (leaf 0x15e2444788b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1656c3584)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x10716f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023846c8d1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x102dfe3fa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14be9028a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xee19c31847) (leaf 0x20238460881))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13e2744d893) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x63e)) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1ec3983b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d62ec568ab) (leaf 0x118e2a26c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 34 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 48 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 41 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 38 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 44 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(finish h)⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x13065927a)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63dc79873))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de37c6784f)) (.fork (leaf 0x15626c45883) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1606b9296)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21bc3582f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x17e2844f81f) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x145e84506)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x15687c)) (leaf 0x1d236464889)) (.fork (leaf 0xee1cc33837) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1d22a453889) (leaf 0x11361f26a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13b66f4dc)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x10aa13) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x16224446889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x14f8ee)) (leaf 0x1a632c61883)) (.fork (leaf 0x1e61cc29833) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c638a7)) (.fork (leaf 0x1c22844e891) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14785e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1d61bc3686b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1422744d895) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3446688d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1e23bc738af)) (.fork (leaf 0x1da2c45682d) (leaf 0x1398c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 36 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 50 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 42 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 39 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13a844)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3746688d)) (.fork (leaf 0x1021fc3785f) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1546a128e)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1be3746d85b)) (.fork (leaf 0x17a2744d81d) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x13de74282)) (leaf 0x1e62d459893)) (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12e25449883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x172ede2a0)) (leaf 0x1aa334628c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16629c51883) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13365f4bc)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19a2744688b) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x161ebc576)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x104147) (leaf 0x1be36c6789f)) (.fork (leaf 0x17e27c4d81f) (leaf 0xff5f73ec))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x148689288)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1422644b889) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x18bf102ae)) (leaf 0x19e3346584b)) (.fork (leaf 0x108177) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1d22e454889) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 33 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 55 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 37 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 50 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 43 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13c8c8)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x102159) (leaf 0x1ee3d4798e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be3446784f)) (.fork (leaf 0x19224444809) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14a8e4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe21b43282d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x14267d4f8)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xe61ac31823) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e6f52a6)) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1d42a835) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x10fe18268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13866927e)) (leaf 0x1822c456831)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c234466851)) (.fork (leaf 0x19e27c4788b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x168eca29a)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021c437831) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1c22844f89d) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14d69328a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf21a433865) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b62744d893) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1a23346584d)) (.fork (leaf 0xf61cc3585b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d62bc5588b) (leaf 0x11be3026e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(prev h 41 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 58 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 52 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13b846)) (leaf 0x1622bc5382f)) (.fork (leaf 0xc21642a819) (leaf 0x114a27))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x12622c41803) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x149862)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21b43582d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f636c6985b)) (.fork (leaf 0x17a2744a81d) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x142854)) (leaf 0x1e62dc59833)) (.fork (leaf 0xe619431843) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1e636c69893)) (.fork (leaf 0x13a2644a893) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1776e75cc)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1cc32855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a452825) (leaf 0x10d613266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x13f8ce)) (leaf 0x1822c457891)) (.fork (leaf 0xba16c2681d) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c2344678c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x164ec2582)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1025fd3f8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1458da)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1a433827) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b22e44c889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2bd)) (leaf 0x1d636c678cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d62b4558a3) (leaf 0x117e2826c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 56 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 51 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(start h 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x12f65727a)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be33c6384f)) (.fork (leaf 0x15623c45883) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x15eeb656a)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe21bc35867) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3746689d)) (.fork (leaf 0x14227c4781f) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x145683504)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xea1a432825) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1857032aa)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc39867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1622a453889) (leaf 0x111e1c436)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13ae6e4da)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x10115f) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ae35469853)) (.fork (leaf 0x1a224447889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x16ced229c)) (leaf 0x1a631c61883)) (.fork (leaf 0x1e61ec39853) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1422744c821) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x15069928c)) (leaf 0x1722d44c839)) (.fork (leaf 0x1d21a432849) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23646b859)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1da374688cd)) (.fork (leaf 0x102a03) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622b45282d) (leaf 0x11fe38270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(prev h 42 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 60 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 39 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 53 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x125643484)) (leaf 0x1622bc5588f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2022043e841) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1566a5290)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422744681d) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x13ee76282)) (leaf 0x1762dc59833)) (.fork (leaf 0xe61ac32863) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ae34c61853)) (.fork (leaf 0x16625c49883) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1518f2)) (leaf 0x10f1c5)) (.fork (leaf 0xf21d439835) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1338b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1346614c0)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2a84d) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1c2344678cd)) (.fork (leaf 0x19a2b44888d) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x14c8e8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1be27c4781f) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x14968b288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1a433847) (leaf 0x2023fc7d8bf))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be35c63897)) (.fork (leaf 0x1722644a889) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2b5)) (leaf 0x1b63346588b)) (.fork (leaf 0x1021e43b839) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1368bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 33 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 47 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 40 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(start h 2 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x12d653278)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe16c2981b) (leaf 0x1f63d4798b3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x19e32c6388f)) (.fork (leaf 0x11e23445883) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x15deb4294)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17e2844f897) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x144681286)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xca18c22825) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3646a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x181efc2a8)) (leaf 0x1d232463889)) (.fork (leaf 0x1ea1d42a835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x110e1a432)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x139e6c280)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4780f) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14e86c)) (leaf 0x19631461883)) (.fork (leaf 0xee1d439853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1d239c718c7)) (.fork (leaf 0x1822844f891) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14ee9628c)) (leaf 0x1822e45a899)) (.fork (leaf 0xe21a432849) (leaf 0x79072))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646b859)) (.fork (leaf 0x17627c4d893) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3346584d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2b45582d) (leaf 0x11de34270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 35 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(inc h 49 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 42 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 39 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 45 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x12964b276)) (leaf 0x1622bc4782f)) (.fork (leaf 0xf21642a819) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de344678c7)) (.fork (leaf 0x18624c41803) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x159eac556)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfa1b43584d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x14167b4f4)) (leaf 0x1722d459835)) (.fork (leaf 0xd619c31823) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x17aeee2a4)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21d432835) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1d239c54869)) (.fork (leaf 0x1171a5) (leaf 0x10e615266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x13766727e)) (leaf 0x1e22c457831)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c2344668c9)) (.fork (leaf 0x15e27c4888f) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x165ec4586)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x10a16f) (leaf 0xda19426845))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1035ff3fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14c69128a)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce19c31847) (leaf 0x85))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x17627c4e89b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1762bc558a3) (leaf 0x1378be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 34 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 48 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 41 4 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 38 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x13165b27a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc71873))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x13a2444688b) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x160eba572)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21bc2782f) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x146685508)) (leaf 0x1ea2d452835)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1887092ac)) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1722a452889) (leaf 0x113e2043e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x13be704de)) (leaf 0x1762d459893)) (.fork (leaf 0x1021842e859) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e6354698c3)) (.fork (leaf 0x16228448889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x16fed829e)) (leaf 0x1c634c61883)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de39c53867)) (.fork (leaf 0x14e29451883) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x15269d28e)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1d61b43584b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ba2744d895) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da374668c5)) (.fork (leaf 0x1021fc3d85f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x121e3c272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 36 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 50 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(prev h 42 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 39 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 54 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 46 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15740b242d5a29a13b48a742d3944228bc5084173a35205cc8d542d18f622322157c7531b3a1d52155c21305650a8659282a0854f081c15a42a5949e294467d42a38e3e367438e429b99de07fc14d42a196622ce467583dd08790a7e0978156853b33a45208dc3147d09b61368cea853716642c24117822e054a14ccce90532358c1d94299876e33a214bc46d19d1051e0a38cec852b16046774293930e283a148c36706c20542147c2c9040e0ae2146c7ad10710a2615e8d53056d0a1656d8dc115b10a0e5728c7b15a90a065298a4d02ad09fe2dd857c84fb16f464b8ce684d72b8c135427b88ae10f4137c3e907d60542136c257157e09ae573815684d3210c6d1883c84cf31bc2c2426594e229d40a9426188e22b8c56e425d948a33a212bcceb1576049c55f425387be0f6c0a8424f87ca0f8c0a84249877a0f0c0aa4247a396476a0e1c1c32009090e0e19002845f070c800422d83863ffa0cbc1971e2d08ae0cb8f148453065c7894227832e3c42112c1971e1d06660cc8f0884470664783422183323c1210fc1991e0508560cc8f0083430684773420183423b920fbc1a11dc507d60d08ee083e7068476f41ed80163b5a0f3c1b31d0907960d98e8283c706cc74041e1836639fa0eec1a31cbd06a60d48e4e83b306a472641ab835639020dfc1ab1c7d067e71881bf033e388a0eac1bf1c3d074666f898c839b337c3cc40a199ba02820e5c9a517050726227843c838b405c4d3901883873fe40008ffa835b235c46c88db11ba055c5328a6919f5069e049808a834b395c72c809f8d56027c67541a19db605a476e41999dfa1ecc77f418b9e323c6c0c58ce4832f3c2c0b68f0c82ef3b247638d2d1d3d04360868eb28017002c7618eb30302002c0d881b31d8605dc73a8e851d2e002c0d981a31d8605dc7628eab1d5a3a7c7498e83038639c20c0ce891a523a2a0bbceb31cce3474734400b838a065c0d98e87036239e40d68e65035239540d38181033206840d28177001647648eb8de48017002c6f9417782ee38020d2c1a51c1506860d08e18833306647144181830238e20d3c1a71c8d065e0d981b1034606a40d58e9b1d3a3a2c7428e751cee39a47308e4f1c8207240cf81971c42388c70e8e11010e383a0e4ce310e7e38b20e2c1b30362068c7578eb11d3e070474b8e851cee070e72f8e571a2e39620e0ce9f1d12348c74541bf837e38340b18e0e837f065c70841b39cf605ac73e41b1834606b473141a3836206cc0d1819f032e38cc71a8e2d1c42388c70e8e11010a383a0d9c1ab1c8506c60d48e50835b06b40d581a71c8906b60d48e52835738ec0018e3c835339240b38e4a834f06040d18e36830306640c08e26833306840cc8e16834306940d08e08834b06940d391d723aa378a0d3c00b1be106960bb8dfe834706040cf8e24830306640c08e14833306840cc8e06834306840d191d523a637820d1c00b1bdd06860bb8dfc833f06040cb8e12830306640c08e04833306640cf91d323a2377a0cfc00b1bd906660bb8dfa832f060470181970332473c8e68dda8333002c6f4419782ee37da0c0c181032e47448e78ddc832f002c6f541819bf205de6708df4801733746f340098012360c0054175801236040054173801235fc0054171801235f4005416f801235cc00540078012356c0054005800a342c003416d800a3424003416b800a341c0034003800a341400340018002340c0014169800234040014167800233fc0014163800233f4001415799c6337c67b415599c2337467a415399be338c679415199ba3384678414f999e002a0a5cccb00150526650800a82833274005413f983e002a09acc1d001504c660d800a825f26ec003412d9372001a095c9b7000d04a64da8006824f26cc00341259362001a090c9af000d047e4d58006823b26a4003411992fa000a08bc97b000504564ba8002822725bc001411192d2002a081c967001504063e3800681fb1f1400340e98f86001a072c7c1000d035e3dd800681ab1ee400340d38f6e001a068c7870005033e36a8006819b1b4c00340cb8da2001a064c6cf000d031e3668006818b1b2c00340c38d92001a060c6c7000d02fe3498002817b1a3c00140bb8d16000a05cc683000d02de3408006816b19fc00340b38cfa001a058c67b000d02ae33c8006815319dc00340a78cea001a051c673000d02763388006811f18e4001408d8c6e000a044c6330005021e3188002810b18bc0014083800e18b40024081800e18ac002407f800e18a4002407d800e189c002407b800e18940024079800e188c00240778006188400040758006187400040738006186c00040678006186400040658006185c000405f80121854005405d80121844005405b8012183c00540598c0a002202bc601001101562e9800880a7173c004404f8ac20022026c3570009012e1858008808b05d4002404182e6001201fc169000900ee06b8004806f034c002403581a20012019c0cf000900c60668004805f0324002402d818e0012015c087000100a603d8004804f01d4002402580e60012011c03500010086002802d000d007e0028029000d00760028027000d006e0028025000d00660028023000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3bcc11041d583163c820dfc1bf044e087c0fa8eee837f062c78f41a583c20f640d281d9037e07541fb435595ca2b841aa826a852f27344e989c3052e10ea0c8c167015e0e12099c1690322056409944e7858e051411d43c393320f0a272c1670d321a5226fc1670d421a52045c1670122022a245c169091a04ec09940db82ce036c057808a863333bc2cb8318863f0004193848b063d13760b78afd16b9056e0b4818f02b604ca1a8c6e506a10a7614e8ce885d3059c17444db9d921da476344d98e42364c39341b9856a350415c417588aa05d428f85dd0bf506de67281b71a6206e226bc6a702d623d458186d889ab33bc2c28d710b01134667785871aa6160206cc16b01b113362c28cee899715f467744c98b0e33ba263c8d119cd13164668ce68987233c67344c19196339a25fc00712d510262048cea897b00044c044bb800a26f225cca3f19d112ce0ba85fa895705ac36c44a9958233aa253cabd19d505863d98ce102c11296000831e893f2afc675449d82de2d7224dca4919d112565208ce8890b290c6744483897a33b2240c1690265102e2058cea88231044675447f82de121223ec167011511ee0b1803888f313146764477897633b223ac4c119d911ce25f8cec88e3130c67641bd837a3392237c1b719c910ae0dc8ce4837706ec67243b982d21e2a1d8c3b119d10ebe0ba8ccc83ef0ee467441e3875e33a2004c00919a106ae2bf8cee8303059c34a405180a23392071c1f701c63b4476387691d91038e21581e31d6606040f18eb30856038c0d58ea51d1a07841ec81a503b206fc1fb81d51c36343470e41819d3e3a8c0c081aa81c73a240718e8a88d307e4232c2ed057d11868608349218506d60da8ce488bb03d4078815088b324b435487228143027c05044358012178c3064433980210be5ee8dc517a90fde1fb8e2e83c7078c75d439b8736467a216c39b233910ae0f18ebc834b069472d43d987b239aa214d179180645ea022c143008a08ea1e2d06b078a41b2213cfa311be3e92212d0c115d2430a210c85d03de055c0028154883f3f7c1788fdc883b3ec47d98fa31f4a3e5c6aa8f8e883741ac52a906c88332324673441788763484222441584de16221e4c2810792055a209c0f70bd60afa207c4411aca10ea206cced065e16a425e440795ca2b8467d440594ee09fe13f8cee880333b4197859709790ffe0c482c705750ff62a5817f0a210bc6178895f19cd0fee16682b487f3087410d815087ab11b423786bf0ea50ed63d8883883db062415a41e598020a320eec14706a5070605580b7141906ce20e8ae919d506c6336866f03470ed467441a18fd61fb40a9419982c618f20cbc7e70fc2054a086d06b07aa41b2005c3f907f6065c0cc81a91df606840f281dd0016068c0d881b31dae3b1c76c8e89038204347458ec90df63962086ce5f1cee04347458ec90e5639a2086ce851ce23a0c74c8eab021a3afa0eec1dd1d2607b40bb8ea683cb07b40bb81e51d563b040058ed887f7062c79243f99e723ca2100c18b1e4506a610083f903c63b040d481e51d590fe676a81e31d763acc7698ec91a5e3b1a0f1c1a91d523a9c0e081ab833e3a3a0d4c19f03ba3a520cfc1e307f20fec0d481ab07ee067a1fdc1a51cb90fe61ec8e6c87ef38b43378e2a87eb3fac0038fec87e74094002902687e340cc1f8903306ee40d21f8cce9138e40d21f7d0fb16aa43f21f3d16f17da45c21cdccef23360e6c8cc43e3a37605d48de41e7a38600248e241e583ba3a640f383d9036239d20eec1e507c606940ee43e387b239c2131c26319cd0f6e67387b1129623421ecce670d8239a21ebcec71d921df43bb815687a3419483c907b20d641b482f8d6b20a90f360b581548793262450b43c7965e2ca467d436980020da4193831e87872e745c6434388b2113c1a18722877b4534279914e87771b6c36e8152876f33a4604828d076e26841d943b786fe28fa1d9c28d02a50e9641e80d30172055a1cfc39f11de0a921d1cab919d50e860f88cf881a720e4069883c873f23c447a82808737166c67643998b0633ba1cbc9510ea50e4e3ab835f071f1d8c0ab438b81ee11b421f438583fa022a1bfc9d513b6054a1bcc4e909d605521b8c4a7094a05421b3ca6314da055a1afc75701821d4a1aecabb19d50a7e56e829f15a50d6e13a815486b333ac0ab869906af09ac560435590ae33ea1a9c2371a2a08ea1a8c69d0e3d0d3e5cc8b9319f50d363d68152807b00f4672434b9082362c41f434995f22bcc0ab434797222e5c67d434596c62d840a943438d4a33aa1a0c3b319d10ce67aa8f6a866f3e8c13c8fa4866b36343ae433393460cc656e8d9915ad0cb65618cea8657123c14d429d934a303c14e430189120c02194c4f519f10c963d68b8286471cb439f8720862b297c18a4321a30605c48c2431d9a9e0ad214fc0c5053d0aae17582aa8637268c5c14319891e161a18bd14d229e2e745cf8156862b1d9c5ae431382ae26245614311968a0a12187c43f1ada10ea186d09321510c2e884816f22150c168d283048613234c6734307891e15fa0b9c173235d0c160b991ac8607122416e43018b2e161a17ec2fd0eb10bfe15b8d4b05650bf66c5875a85f30cc467642e98db61a52173c59d03fe160a172c59d0b050b7667785bb05350b4664882d082cb)) (q (ReplayFast.packedGroup 6 0x2e0a2c4c58b0b1119063b6876b19f5010602081548c7b1afc46a43cb879605522f2c5bb0b11031656985e515ba03140ab463ba28e14dc2e98639a2b2456c16a9139228118de4c284bc837f3e8c4748fa4833f1ae420c4177833e05dc0df42a58ed60a9231acf4f03be3d420ebcce502aa075c024846e8bab1754674463399d2294c2e1463186aa127467d462d84d60cc4142899b0c5918be13583308c5b1ad40ab462b8f4e2e2c07e88408c5323b40ab462799da2fb430a8ce48c4b08041154601876a1ec430046239e9e21747a846219ef23e0230fcce70f4a210407483088c3b339c3d284c701d2210230dc0c302ad18660a2823489bb033447182a509ba33ea30bcfa311da3e9230ac14508e1035626180d50831184e4c384bc84230dd41b78150841f083c1088150840b080c1028150890b33a42428dbd04b9184633084848c1f4264850460d9e9e21547a8460ba00e0be48044609a00e262c80446079f4623cc7d246058d6e055a301c7b118020ed4300c0a7108117ee46b85fa8aef339c46c85768bff0ee40a945fd82ae09ac4cb8ade8bf7237467d45f9a172433a2fbc07d00f202a41d245f397662e9c41e45f180de158a19fc33f09491796674899715ba04ac24d45e384d62b622f0cce90502055c4cb849a8b87170c67445df98020ed22eed1310baf45148ac45d5934a2ffc24d41b3836605522e9c3f507de05cc1fb8201060a08aa2e8cc070011173e46d81568b9b0dd41b783f88b9711046b3843c8b87170c6de85c999d2198c604825c8b8b28446dd8a128b8733a43318c09090916fe34f8180853b19b414e45bd91b61adc26145b78d3606022dac2b31a7e0ae22d8c643033116be67387a511b2131a2d6c10101ae131a2d5c75d1b321d5a2d3ca0f0166285a189cceb04da09ac35383128b4719343b187248b4309ac0ab89890951166e3b086b50eb1163e67782070b1b16740d543fd8a3a0ff22c3c6bb030114e629c85108b0b1fa41fd8ce48b07197c41e80b50ead0b1616282e30571160667387b10d7e324420c457f8b5a33b22bec7610d461c8a2b3c56719cd0d0e22b8761068515ee07380eb02a115e60a98573033115de3d484c68abb084c2ae446f99ca11bc69981bc8aeb191c0cc45738fc61f7c0a94185830a05422b8c2eb057d15be25c8485023e0e922b5c7e518122f522b4c6a50ec21c8a2b3c6b311b615961848da509851576076855c8ac7010c075817d08f50c061808cee8ac333bc2ce82e70732223c67342e785ce33ba2afc219042e0542251ccef0b32082c0d5415982b21202250c4a3094205420ebc1d703b605522aec2eb059a05ec15f44638dde06021bec463166633aa1bdc37b06fa054208cc09b19d5045608a81191705156e83890868ab3411482d421fa08a41820ecc1d9043d15567d48fbc8aa73ea47e1454f862a3e4a2a6cf7d1f2515267be8f98844b08947b5418b83163d1a2a0cf2d1e8d0fce0c58f4087e33cb47a043e787c60fcc7df43e387b20fc47d543d9862a0f9c7ca4315862a0f8c7bf4315844a0f647b64225842a08947ab4215831608547a141a782ce004c12781a6831707cc0c58f2e8073003c006816300da0a4401c416f965a05bc18a442190aa07a4210453f92ca1e7a29ecc170f3914ee64c8ba489d333245d1439b999221c21c2c55d0ab50c862fc85c2833f067c27441bf833e3adc0df83851d9d07ce0cf81f306423ae2121c2430735107e121841e87eb0fd420f4537a296457a29ad14922bd14ce8a5915c8a6345248ae4529a24a44da292d1252269148e873822c8a4342fc86a451fa17a435228cd0bf21a5145e85e90d28a2b424c855450fa12a42a2286d06720f9142e834907c8a1341a483f4507838a41420e1cfc9038514167e581c28a033e847da44ff9f3e3ed227ecfa11f6d13d67ba8f8889df3ddc7c5400b80163d8a275c00b1ec113a675b81f2833f13a40cf8e9089d33a3475241e7a366079a115d1b103cd088e8d991b6840346c48db40e381c63d2a0eac0e31e91002e071800b1e9906a60ea8f3081c713a4100822b0446038c0d48ef889d3075479b442d83aa3cca0f3d1b503cd05ce8d381728737465c1cd441fa32a0e6a1fbd1910859090e8b6824287eb45ac121422fa2d208ba1f7d167045d08b687c822c845343dc114430ba1ea0c2c1f7910286170c2c88841c5a02a0712113d013044d08868088220843f403410f41c39fb6070a0facfd903e907867eb81e083b33f4c0ec43f39f4e0fc67c883e79ef60f8e7b483d99ea6089679f821583163caa0f9cecd037d062e1c2818b044a08547768ecb03e5062e0c58f1c870b3ad4190ce8d1d41069670e81a4848f386c0d241e7848e079c1f191c083cf079c8e44247848e0c841f191be8643079c8e34243848646041f3917684870c848c5422f845e45fc1f39174845f0c848c4422d845a0fbc883422d86164452114c22907de4412114c30b22250716114822d038a408a116c3f3206108a61f8903e844f089c11481c5204108a61f9902e844f0fc481e42218442089c0e2901e844f0fcc816422187e240ea10fc21f0442071480e422187e640aa10fc3f12071070e0e1821f083e3fa210fc3f51fed07d612181f5083e3f9a0fac3f51fe9078611781e1083e3f920f0c3f51fe5076611681d9083e3f8a0ecc3f51fe107560ea822901c6) (q (ReplayFast.packedGroup 6 0x42948ac90b9228a433c3cc87108faf3ca42a08ce51eb23d6c31a8f3d07e10c7607682cd056f0c7415b47d588da0844187444586c611123e9cc8d00111f460cb88388f9f19b43df47cd83f215c23e5c94d0dbe1d623e4c7b118022e0a3e3c09b04691f16135815713362b723e1c45519f11f0616480ed0569111622784448f7f255c1da4649969e1922334c0f70cd1140615a8d25057513f628084fd1f463e947cd8f8f1aaa3e32063c721018e1c7a3c5c2c90eff081c15f4705827a056a294ceb30d9205da26ec8eb09b914963bf8cee845b08b42944221845a14920f0c1e1044118260718f5e8a531c1429442278e0a44ca0e2c2270c1207148294749844e413a3a3c227209908a687282288db303e43c542db85b6339225ac07300ca27843a444b1896212d43a340dd80f61b62036c0dd00d9184e4df86128b0b1f942c2455d8bd615723dec87f0d3e118a0d3c00d034d1eee2bf8c708dfb274437e4539951214e2378c4f90de11b4e3698cea833f067c67341d185f207422a0c2470a810a26178894d05111ee617882ed0d5f1abc67347b793c2277c0a947b58efa33ba3d0c4a502a10dc6677837103551e7e07d843c8f3b08cc0a28ce48f33438c11447978cda20e23cacb6503551e4e60080d28f2329d435d82848f1b064c165c06f08f50b0616582c119f11e2e07d81508f1333bc2f585cb035603ec3be46fd8cca1bf23c3c64502ad15be674856f0ca51e1667785eb07310ba634e82e88adf267c2b743af98da0eba3c1c99b0c06055a3c0c2f10b691dfe0d5847d0ef9179610985e48efb125c24c81508eef18fc0cc444788da111a1f1c0f908f90f4e1f18524879f0f3c1e98cf88847085411283390c6a3cf2017c423084a33aa016c02d005e08e2383d0cb06171c1c86f830a806f00d401d8238806300c401b82388ee3222c44481528847430421190c287a741ac1e9906c879f41b483583cf0edf106c674476da0d635ac83643d394aa0f4c674476b93ca41b23aac9f120811d463f58b6317a91c565918b1e8b6f21e435e85b683972ffc0e546e78dce1a6c43c87148e9b060c0c381508e9330040cb8bd486ef0ddc4e38ce88e8f0de43a2c235006608ea3a0cce71f1a109c39dcf971f591cce1f785dd8e0a1772395d15907dd0f461e886c686b709cc1ad471b99de16ec0ff84d485a30b446734719950a2a240a9471595121af40c0441d9f6610747c68f96865345348a783bd06511b5e7d186d71f491bc627b8155173a1bc2388c70522610426084810704691c3e35281568e1b253420c470b971a368c5c34709925a1aa438f46f18006055a25ec9a309790df616b823485bf0b7c11a412b99d2106c83a4119942e169c095815682170df4164810b1662046229cc6f10b0d144e289853883d33d3c7a881e903de05521c7c761071d1aae3368756860f33bc2cb83068c7733940a280470ba7061c0da45238b321792253c59d08110cb6675832d094d10a667684290c7510b621485d287c71aac291430b8d560c2a123c2470859076630481d88443182411041a5848e06941f18fc2844f182411345078c12141a0d4c2470351062e0d282470315038e12380e28a9f091c0d2854e87b3091c0d283d887e7069412383f287cf091c0d283e68c17069412383e31f79089612381a50449085612381a5042907ce12381a503e505de12381a502ed0c5612381a5062a3e6227ac00b09e913be00584ee87eb10a41fa42438852090a20fc429083d08be214822e87df10a41f745298c1614a2292c60b0a4908a63558228845b1aac874822c8e0f182c89047058c16448a381c6e50dd2054a17cc98b05f233aa380c15d090100a60da802903751bfe0c7819302a10af615d8d2b05791bf636e87e70ae91bee0cd819d02a11bd619b8fb08db301f432f83928daf23dc4798156822b2224445894b0f6204540a98573011e0ed223fc3bf08fe33e236ac9510fca2492309c9a10c251b4e2538dbb093d1b46674866d181e12e2367cfa305163e92366c18307f51b2e76487691d8d1b2674486e31d150f0617582ba877f0efc1e08cf886772d0458f41f784920cec0fb423d812e09d411e46c7a0ae33a483c907b0d8b0f1482f86c3a0824122359d07520ee0f1482085588d4305cc1fb83050d411abe2608db10831067e4a6888b033d1ab634c81a117a91a664df89c502a504c6098813f171513ae22285cb06de15ea0eac9c317b5002e12384eb03aa3cf43568699001507560ea800a8d5b18d4793460ba22e2d9488c42479dd2051c77541a5834a195412346098c12182c67546aba1da2ce487546a1a372079a34cc1a901c516862d08cea8d2f037c0c3806c8d2b06242a1c5430a211a4e3d2885510811a465d58ba717191a3e0a981970d1b1bd433281988c8b19145c5468b88a6111a344c6f10dea054a343c12b023e2b522e8ccb30ba116f62de8ce680db01b4342c04308f51a0e05380b50ea9021e04380850ea51a063b1864d0b4619fe6c887208cfb1d943b38cfa8cf729845f18a168cf333ac4c586a906b90cb66c9832c8cef055c33083928adf33a4604866d032e15ba33ac7610d661d62031c03d00c611ea339c6b905d119c64d28b8e8cd3065417982fe8caf2fb4508465399d2302433684b8824b28440928a0e8ca3195423d864f830e3392325c6610c931afc15746458242) (ReplayFast.packedGroup 6 0x33a230dc69d0d76118a1edc61d07b6191430d8418928b3ca421146b3a0ae33a4825905f0d6522de5a980088cef29bc45b46758cea19da42ec65f12760792090c1211211215642a885d02ad22ce4a888b2928719940a949419f460a1c7d2493f871e037432f893b9b321d7249cc7b7168a2c7a32ec65d0eef06843bb81528f9b33a447b89a519ce1f34329456f86fe15ba499c38f0e4524c664881ca925f24ac392809d016220f2495c0a3016a20f22c6ccef07ba16321e4c5c50c9a0f22493c26b158915be674866d169e0d7c2b749218e4a19540da490782d21eb448386d88b1316cc2c44061807a018248cc2c305c60aea48bc0a30e39243e5ca8b9b19f5237e46f81528dd71bac323871e921333a412e8d8d0935241e5c189a7094923f633385748ce721e433948f7934a23da47cc8db11b217ec52c815691ef2d3c2e4c6bf192200c205bc0b70b91226e1fb83048b1733bc2c585b30999224e2bf848290db268c3e446c98142170419080a487c3224c43643d187c2226c1e842279136089a211c8930d92108a0e1c3e11136070a216c89b0859156e1f0855a834b1b2444981a48a2b0f8428a430d87c20c320c5c6c90315153e36488930a9d0f66364889307b10fce36483f287cf1b2444983e68c171b24449860a844b1b24449822482ef1b240bb433991260ce218ac8930d920c5227ac89309e9002e449800b1eea3e2a0b9c89b02e50c1644d830491eb0f8484548f391263dc2478c8931edd239e1f0908e91cb2cc432a871e916f275c45b48e199d22d3c33085e091bf0d143d78b8291a70a0424248d199d22d3c33384b88a0719343238157068a191227dccef0a0613ec45c406180c211ea264ccef099235440d548cf992600c2466c6df071e1ca2465c951119319943e848c788da03dc21d48c38f4e040434145cf91b2173a01cc0470071230609d8480917f32443e448bd808e01aa45cc1450b32120a329cb4f0ca522de5918cc30dda0cea45accc30dda2492459c6df169e166c33b46a19136107c35048ab866e3e32452cfaf1ef21532451c66d181220f244fc6590b61154e2a981e0913b41543b690569137468464991a287c342041f0908114ee420a1f0cceb07c2420a277c8931ee213ba20ecf9d08390a2e3918d870e4d07060e080b71b8a2852143c28b050e055244cc13b02b1225e6758a6f1646127a44acceb1312212a449cf6504123d9a37acce71f1e3e6c37a489199de165c1ee81aa911f03b422b843c860f33bc2f383dd060d22368358a6320d9210e67788430995221e23c8d3708e920c65988830910b126424b86d891071c448a24881998606363f28432830b06340c2487b933602f2438c55503b1047e08f812d0e1521b63648ce50d96108a39dcf79066e3e0439d486b85da03dc2da48698b3208ea11ec145047902fe2478599017d08f616b823c90cf266c385812f0661219623680e1087d218e5a485d0888711b4070844290c30fb421d4133827a04ca10ac6c91d661b2c10a41f38d9207ca42fcf831f2e203a42cc11d02521c2a42bc66d169e292a427c09f0e4521363a39062909733ac59886a9074518562cb848f060e354426440bf99da147430a40bd817e02f456b484992363ee2423c9cb13a2054a013c145004d210e6bc8398906b21f443f815283e71b2c0f948318c8e2852416cbdd1b922f6a414c5eb0f81056e250815a904f27a44f5871e87731fac1dc4683971237045c541e58cbe079413481530d761a0a412c467089a10fa2c0cce712ae16020f6c2c7040e07b23e1c44b0f85174e67280430ba51f660f08fad1f81140610385eb0a010de66768207091216643a283790c4d18263d88b8e891707e415e41f58276120a01ac409006a10420aec15d0915078630481e08387182427e8f9d03863ec42838fc50a1a07d418687470a2e418c1e990790a62423c3ec842c83b318240ec48238c1207d2282c6090a09208630481c2903f33b42cb848908f110a63f289511079089e1138429224e44ba159c2eb056501ae07a806b08f5207613e81ca8f9b33bc4ed8c09169e09fc265827d134a00c435d837f068a1eb45c145938b2612ca2eec06f0ca1143e16387cc87a3412483283d10a12423c28790a50a2e42e41e990cf0a621e642ee842c87a341941e84205828a0b1c10280950469206e36f892d1249188603b80750cda1f4208ccfb1083a109c31040cb81962aa4552811890332fb45b28482902f19943f748158f4e2144420461f99ce187c6cd861c902719b44a880d2902341ac52e906c901f0cdc7d645958b2a12ca406c9d90cd612e2405c9570f6223521e5d14d229e2e7c3f8410da0d641b408683ca901301f404085a08e1f1c3c6754807800a055a402c26b0f8a1adc142480384e608ea400c6bb0ea51c3e387826c8fff19943df47fd84ee09c467c46b18fd214041638ce489cb1ac42724367a0d60d9c83647fb85e2252c14747f98bee170a3fbc7af07711fd63b98779062d18267e782db1f99038e30480e30fe63d12071c0e31eb91fce7a78f511a8e3cf23f8d14d0de2453a3f7c6e90ae908ce16380f7031211a2013c09b05ae08d46a48232804b009c01281bc8fcf33bc127858c86570cac67747dd8dde1bcc0a940d999d201c423681e2806f1a740c0403195a6372c56a402d806200dc01680d88fb70fe43be84808fb3)))) (q (q (ReplayFast.packedGroup 6 0xbc43d6828d127a1a0a4f9c15704d6262456248938b6a0bc43d3868301fa210416387e9056920b6423897b02a51ed621983af0b6e14dc645874392c222da2dbc7e1108e25ec0cb45378d761e4417e8ae3069d0ebe5988be7075d10b689c8b4f16a62cfc82b90630a121b1c18688e70a2e42941e990b9219e1e6438891450a6e10b48ac914d229e0c5c5cd857d126e27ca265c7b10f9216da21cc6fd19ce32443d887c912ae1afc43384c1058e230c21c86db0e860eca21cc38f19ce255c3d88c910d7e13042c0820914261d7432f815711da21a4676413599de17ac50f8213147233bc50f8a1d0dc22d144c68ca91966273432987570dfa084c4bd85eb16621aa43408ced026a1b845a28cef0bd603e407d843708721ed4265827d10ce241c1a78a1b02a504d62da82f108f620b43708b450fc2065c09a86bb010628a2416c82d17da2f8c449849904de210c13e862b0c59224e6778891112616843698815080d28e61638ced0b3221a451b8cef0bd603e407d8437146128de2da82b5048a060c0c38a3584de27c2518c77d099111ee37e818706ea0adc16d88e5051611ec1a7866f15c628be3c883b2943f17ac6738c91040e287c07b85010b6a1fa44024a1f99221ec43228b450dc2255c35f898d10c60bf4654834e900b0bc4217862b0c062c4c402497795ce12a2259cb610f62255c33984b292870ce42a4438b86c60e2a49ec84101fa1d0a3abc07f12ed18de5c182f10f72180c31586b7159e1f122f9c2ed042616d22a7c54f066e15521d7c93d075d04d65a286e112ee28b406e86bb0c5a055c49c87b7191631ec31b8ca9032e054c41686650be61d5c09a867c8fa30f7484b45b792ae16dc0cb87d1143e250a516cb4506220bf4571838e888b0f742224a2b8cca20e2514c34f05f9289e673858119221ec435f82090b0a289c6764a25944a33b250ec5eb1439289e67385811426255c10484c10c061e1c512c8ed10d10d3e3b2838f0ece1e9c1a78682944733a41bf865292732c8c370893893af33a44eb8652944302443be4a1f99221afc4ab8877101618ac46d8782943b084c43547c99922268c5b087c894371aec17e465399d226943294a198f5a0eea509cce719221afc4ab89b38f621aba464d07711e910ae09d842a88cb1d34232459193663eb2295cced08f234cc239403981e600e2259c8c906890b86295859108b60b842594a0f89321df4108856294030c5c89385d693ff0d1421743db99ce1f944a587b107b527f6309866d0765159e2b3857702ad27e60b6810c93db19f414549b3884e3e3a4ccc9ed03b10f368a6914f062e13e427b83cc824326640908b8c93431d3415a43b7936626841db49f3a29a453c5ce8b95173e0e3c67d893d0e45226674f8f2919ca3acc365842282f305e444c49f199de084c2f58842901f203c67342c385860afa4f7c77d112127b64db855488eb11d46bc847687c33a7c79483e086d31df41b449a199d2065c4d086d093d32e4c33e495392a61c7a3b6cb9f0de104ae47a876d0255279e82f89de8b4b33b40a2852b0b4a120a01ec741066e3eb2012c03d004a11ea090c12d02411a5e1ba86968ceb3f1441143358cea0e3c19a42d98bb2115416c4869828a21a22b8c2c70bd603ec2b849e39eb223c209cc1390e0127862108f5093bf41d447a49dd91da13024ddc7e51376063226ec99307910b4e5b187031386339c59883450342191c3f78bd90cae0b4c5128cab196a29444c983c90d4a031c26e872511f6030426143c996620f224ecc20d042125be326896e93a72f6c6d78bde9393265c8a749c787a627063cc85d6847308dc6988238937f0ce47c149bd885e26ee40c8bd8937326b41e849b7867215324dac20d0ef90ece0cb83b2936727541bf87ad0fa126c635988f4935f18043c348a59e9e3d440f4816b10a918ee31d877c8e833e0c3a0463b99ca0b1c31d459f8e22463c2cf47419f1a1d047cb88a4935b3f040f046a19d3e3acc365854e8b3f45148ac83ef0d4116560fc859f04ee139a16cc2d90b2926ae6768599028a14b43be848287cf0f9c0ec47878c561e1a4d4cb65133b33b4296897e8baf14c438885d70859104e16382070825265e27b84f902a90f2614083c88a030b1c28046678fba054c33381988c272d843094971934a207413e8970932b1e3c3d183b89133085c44c49938f522e7c5c2446981be0b2423448938afe224c0d5813b04dd263659089cd163d262e6368c6b19f525a6070846d00da09bc21d44bf897e33ea3a7c3ab09491d2e32f874b0e9e25a24c0c1530f7b1aec3de47438cbe1cfc3a1896890030f14820456f99d215bc3368b4f100125fe45c8cec92fb16846ca831290db339c64887b10b02067c332888910d925ee4c384bc8ba3322c2e8411d825204745c4478399221e0c3e447c1840e1f024bcc87710f2054a4bbc07904d61ad4188497586fe234230accef07ba18524b5c99b12d525ce5a786bf0eb125c606b8b8c890304f4240496f8ec6136231bc9950c6d25b633e84d8910f221c67644fb89f633924b5cb9d170921b60a9834510d925a6135828492cf266c19849658786055a01bc88b006d258e56b895f98f633ea4aec7a7173e1a0a4adcb9d0975254e0558722887b2ce4591843c928f269445f40378d7a00da209c2f3082513ee27d8cec8c3b19ac0cc456f8ade) (ReplayFast.packedGroup 6 0xee21a7c9d11396054c65a8cab166224b4354870908b22654413864d13ca09ac3dd8c6b0cfa0e3c4cd8b9109750c1667781ff0d92132a09fc599035504564e889cb1986435c8c78cef0bea32d46d78cab20ae3ca40d480e309de23cc74f81f30fae23c47c384fd227210946729161022a04fc10488350ee22124480890d1ef23e3c37a88211f8a0cdc7c0873b10463f040e281e10e92418c28486c711ce14541828cef1662109434e8351051624bc3b587552092417c83a88f5214e146411390a1212e0f742b0827d0c5609ac43d834e860b054c1d987ad0d06210405380fd19da449c0a28599215a0c14352831702ae1e1c4468b9d192611dc421852d07ba41043f84305860a0a2a09fc11513a2272c6778cb5195633941fb81ff0c36054c3d686830772051c0728ced039a16643cd853d073631cc42f8cef0b32054c3d6868303fe32d46d78cab19ca0b6c49488fb10d208d43a283b3108209e404f80a7027e0d5443786250841217e0a087bb013e0b1c11a47f1a12e070a3ddcb310e3e209c3268926828305043dd4625860a04d21fbc9d113962cc422c87bd02a61eb434183058ece1d941a3834e80f3037c89c8c0119de339445e90571e5206a407184ef11e63a7c0f987d711e23e1c27e8b31084a33944e689d121ae217c7bc8f81083a14140c68b65068a26a46769127006e41040a2859919ce3e3c28384730e7607fc7e384d5104609f43a390ad20c6142430d8305229e02f45cf80790c9a1fc44498350860b463c8b0890306a21dac83c88e70a2a145c1e9853107ea05cc312830507ee0fbc8ac91450e221e6486790b9214a425c2f5858c917b33b40a285991375224e16d874490bf274442f87bd0689217e4e5842f0f7a068205ed14f062e2dbc57380bc8eef1c0c051877683230db442f4095812a064243bc7af1261201640291588b7f1af42df47c199221f02113d18f044d143e0bd850e8c17182c0ec485f82fa22f2402c9c922991f3620382848f8300dc46f46258c4a46e42fa81e68f6b339c648894b13651b261f586c88f07252c43a89248ef3011c3be46c984de1df40bc465384d6101c49487790e41170e7d685528b23164442f430b892e1172113d0bb219e1e6411682270616432c05bd0ad216902ce05b85c301661c9a31bc9510add188603e893e87b70f740e441d38f5a18820d2c1a503c104563f28ce71296180c2ef87c90f6232441ed8787111204543b886b70d4a1c0c5ea808509822404066872681bf339406f817b03a60bac220424f8b2e093c26441d383a6037a30cca151b8a28320e9cce502f60b1c0e982bd041216022dbcce719221ea434181010989155e2bf852a8a6f339c3d788770989132e2cc84b38efa06aa245d0cf13811106163848a887333a44d28974885b0b1c10382ba872733a44e18652870b2d144c643118c561e0a09ac6b50955041e1c7893b0725037e6728cef01be33b408385eb01da081c3e085990d9a04d2174ca530cc6292a0a5c5c10b8e0e142ab410781be33b46778ce5020e17ac10385010b32060c09ac18704de1e52083ce9f03e61f5c47880df19da2d948c78cef1f723ca46728c0111321bf42f5834502ce1aec17482091122425c08381350dfa0d1435d8b6316c20eec59889cd168a0c445168b1f05fa2b943d38bc5196632a433e8853069504d686b81a901c613bc4798f8709fa20847c1841d1f8a208c0e28b3116c62d841dd86fd068a1a742d1912716ca42b489c842522c2284c2598f8f10be3f040f08749085a1e44573831707a226748204107943e0b1c2cc814510d2339c29584d5046a1d1402a8c9100ae1b2206fccef19ca300409a82cd020e037c2f58a1d19ce1ec44988ce90d2e11b421c84410d9a052c1378417042233b4048847b8b321862220c5eb043617341378416887328746738c910bd6037c103828f0b0a20121f1c6b713b9052e3d88c9101be16d42c28636820f33bc6728c01087233bc6728c011426084c2f5893d19ca33bc50985eb01da084c366831d030e16d46778a13042617ac076858505e209bc0a58ced108609f412d862b145203b45aa8b4f082e11046748211020e0f8a21cc439143e33b221cc5eb01da0b34513414b885e33bc4e68b45163a25ec676884304fa18ac316889f03c904d66778ce5180217ac09a8a1d01ee339c64887b1146e0b1c10385010b6a1fa4178862b0f061adc51284c0826b339467785eb1f723ca40d480e309de23cc74f81f30fae23c47c384fd104222647c1841d1f8a208c0e28439042624f451c86a919de10e4109813521ae17ac59890ad1f7245843408ced224e132c7c7885f1f8207843a4814b16621a048938ced0d521bf467785eb231e42b4212916101f203ec3be8891212e10b423d8cef01f603e43be85eb02d209bc3e68843042209f4483447b905a1e44135895d0b3214aa0a5c5b505e2052c3548cef0426435c2f5918f084a2d545a7842d19d2425c1ee8891061e210c220849904b6100c1f1821082971ed42cd847b0296224c4f9447b88f6322c449862c88f733bc21c82130bd616d4178859b0dfa14dc2db882d13fa01dc0b487ad19d21e1c23d8c93146928e650f8cec946f28745094a2981ba18b250fc2c719de084c2f5859910d228dc67782130bd603e407d877d099a09140d582bb030609ba49ec6fd0dc61b6c2da85b7105a)) (q (ReplayFast.packedGroup 6 0x274c67682d304e90b7e423881710590786598880903c22332169c09f0d5207fc16b847a84eb2cc440488cd0c9a27ac1ab417d86ee0a5c4b4826f02fa1d2c1d94237980210bc30d8078845b3394673803719de08b410488751112211c41682d713a6058c6768bed028a16644bf8a21046908b66738c9119ca08b43d78304845b339c01b8079085e33bc2fa8cc31662211c41689d302c6191c6768bed024a03b40a0822d013e1aa40a2859912fe0b5c4da8234845b339c11686bf0b6d08b640488cc83c31934501835682830f7422985ca824b33b449681450b3225fc3be820d01220b7a03cc7eb0fda20b2035c0df180201ac37286e9068a20b43f58923085d01ae6778f290352038c27788f31d3e07cc3eb88f11f0e13f406f806b0c2604940a08f791f0210742828c0119ca01e46768145041219dc86b9127138644e421291610b3208b40f08b65135213548c7904104fa141c85682370bea212444882e71f8a425c326864710461dc41a287471f1e02f41dc423799ca051448a89bc83c3037c0358613024a0504676859919ca051460089c313a62fb423b822d1e5206a407184ef11e63a7c0f987d711e23e1c27e8f791f021074282820900f22cc41fb8daf196a17d44248fc5104607141a8864d0c8e282c3b890411f1e1d1c39d8fc103c20b4c04f86a50d3a08dc0a9827501a20e6a169c9c313a62f8c5f3867721ae2694598842505160b4c573832285a733b4856918f0b32449c89c916105a60c5c4b883d10fa20e621a8c59904120d4438f80c7013e08dc13a876d0d06034433343f781be01ac67281251802270c67681450b3224544de43c3980219bc68983b287731cec4dc439b8eda1a0a116c90111fe26f2092c22d19de04946008ce501be01ac03c8ced028a16640ff82e70c8e186c1a242e796620ee2116cc0100d6037c0928ce519de270c4e98be317ce2fb403c8ced134a2cc40a2859903fe11dc1738cb5045a03941cd864d140627ec135895b02ae1a94191828a87370514384871f013e0b1c11a422d85ce32d46d789c313a62f8c5f3861304590c8e3b9832285cf270c30987510c361ab2092cc0119ca037c0358ced138605140928cef0b322064485890517b10496600806b1386037c4e98be317da33b4672892d028a24a449a82db00f2184c5988cef0b3207fc11a809f024a191c32a8a03036a1fa42178cb50bea101c30d84a902a60f7417387ad1039049606f892d00d633b4677859905b633940a28c0100f207fc11a809f0e8a270c4e98bed08ee2f8c4948935134a2cc439281250ea2039465a85f50ca60c8c37882d30d221dec4af412581be01ac0928daf0c26270c30d866686471dd4060896285a733b46778599134a270c16985a119260f741734125938615aa03ccced0c2626944e18b3119ce324401b87c10342019c323865d028a01e46778599137a240406382d316ca26a440c84dd0a5501e66768b31028a06846738c91134a270c03c8ced028a2d946778599135222e440c812480f3274c5c68b8307362cc46738c9119da26944e1842f13a62e3447d8bed0b5a33bc191807887372fb406b80c700f233ba169c9d3171a2e0c5f680d712ca11da092c2d30a5501e60ab8599078611da035c0df1e5206a407184ef11e63a7c0f987d711e23e1c27e8b3122721094672916100f2330c2fa8cef231e435c0358b6516c62d846769127073608244248901028222444108125212e339c7c786f5028a16644d4829b0e763f14820827d215a3f044118507077207843a3864d0c8e0f4405e815287370e6c0928ce700d633b45b08b6301be33bc5988ce5028a16640ff83b90c8e186c0a943b98e121c7c04f83b8824b01ac676807917562f0c5b08b6316ca037c6778ce9166233946008c91006e0d140b186470e12136438f80c70eee027c0a28599135211cc09281571326269c1dc820d041609bc10887a087730b1c11a439b80f2242c06f434f921e453a191cce70d4a1adc39280cd098501ae06f8079123601aa0a0cb310e12191c41a406b9802037c03589d317c62fb4676807919de32d46558ce502820d3c07281450b320c8c23b434f8282300406f806b13a62f8c4bd8079196a36bc655822c864725bc598856904d6055c4cd8989173a0cc425d8c7b13f625b2182cce70d7e1c32116cb310c36054c32387ef09b20c8c3b287350f99050606f890b00f104563d686830c4a1bc2035c0df00f2330c86b918f0bea415c79481a901c613bc4798e9f03e61f5c4788f8709fa1094600916106ee272c4e881150282082441a8771109224047bc8ce71f1e1bd44108fc5066e1cec4118fc1038a07843a490630a121b1c473851519da42b428b822d066e0ddc5988ce502ce1a741a8830511ca1dac3aa817d209201ac82f889920ea153447a8555214e07641cd8226845b054c0b4822d19d24294853909711ea1acc0ec85550a9a2264236830a845b42e48678799045a2cc42b4896f0771050660080df00f204544e889cb1b5e32ac672861b02a60d3c072814101be242c03c414199da0504598856912de17d467781ff04d6055c4cd83311926210c364817d0ae1050667289d11396054c676814501ca339c64887f70f5e191434181cd0a7a31cc0a087bb0d4a055c281876309b10ee689c8a00873715642ad90a2861733bc2c6830b061d03963d1868301ca) (q (ReplayFast.packedGroup 6 0x3b1c1eb8123000a25021d3c17707e10e7e83c81d887370fa41f586d9134109fe137827e872702bc23e42e587ba0b921abc17b07810af617882bc86a3277c46488110ab21b5c438433f8cda255c324433b82f6104a188d041062100f67bc8f810a9200f2191d0bb219d07ae7a781eb1ea10c4610f89df1192106c82b855885cf12242cc871a85c33de41ec88711156182a16ccd9509510b4e5738ada806f1b9401b42a59e523394438860b0c2e09de4f08f4e8273060c09c42759e9e21547a8427184de103a00bc01700261f6a0adc21b0026056a127c07300ca232a102c015001a0812126cb6310fa265211ec9c50dba23f211bc2071051080e24682030e09071628281c4846720840e2422d8a0a141a111c8210a0d05ce0b98222840305cc100420b91ce14520f0c8e7214d076647390a481c7038c47941cf9f8e208a0e6cf5b11e1071e4f78cee8243048467441c38f6e1a3a022c7ed008904e60fd81388383020c404419f8b7620720ccc7e3102d05f64068ce882f317bc119414b893205e2092c5d905c1041629782d881ff1a6c33940e792c2218a055c0ab038102fe05f8cec81bf051c0e640cb8b221d0205ec07500ce0d12035c0fd053d00e60c38038804f339460080df19de009c03587ed13a233b40a28599124626f203cc54f03b101ae06f80271246300406f80270dde0d1403c842e80a30d144164027804e0e4a022c66b1296177a013c04501be009c6768c0119de1664672814500d6270c1d483ad017a330c6d785f5082e0fac028806502c61df42418bed13a6032c0be81e105a5032e47b8ce680a3330c1d483ad0bea105c1f58cb51b5e32ac30989a513863004028890d0ee2339c0be8b4f10ae204c4fe88a314a20d543c8405199860ea41d685f5082e0fac2cc814505ae184c60080cb03fe05f411a809f00a1032e47b8ce6817b33bc01389c301be33b46728145180216644dd4057969e19b442b881306be0a02028c66d12a2161c1d9404f8efa093a022cc01004e037c0228051195632d4027405588ea33b2027c613134a270c5a7890911a21ef402784b914a620d41a2899511c209ac35a86a7073e2b7c2558c7b0549014602280df004e30044e1875113862694309804f91a22602022c0df19de009c676806b19ca30041d483ad008a013c6618daf0bea105c1ee83eb02fa184c4e1866d0f7a254402883b30b620b4c4e9404f808a009c1d683a901be33bc67689c300d63394600804f00aa17ac6774055882e0f741f5817d0fca2f64028c613138619b43de8951024a0eca027cb210675011601388f719cd009e06f806b19ca33a40738b6519da33bc0138045198617d42cc804f02f205f4264800d04dd013e03580df008a039c6778b6519ca26746738c9119ca0b5c5e18bab1b5e1afc0278c01045a339c4a686bf05a221b40e781c70f9222243b888470332014411b404f99ce2534445819f08c603545bb80cb066101160228ce519de009c2ae806a808b33a40138d1301ce33bc6768b6116c62d9406f806b19ca30046738c9100aa33a407380df00d63004022804e80ab0b5c4bf899d028a16645f6852b00aa059c44586bd0302137c11a820b0422158c0a8805704de129419f83ab15ae264c20b89cd0195015e2f58cee80ab06844238bd8809f339c43a8c9119de2d845b183850f7a1afc4a681a1068a211c26180ed124a22dc5ec889f11ae23742e788ad115e05045f183c704ad01162f58cee804f039c6778ced16ca415c67480df00d644e46728c010fca09d47bc82d70b4a25fc4ce81450b322fb402790410a56052c2fa8bc300aa0cdc0ff8027053621a411e8235008a425c02b827d049a091408687fd089a119c4a880bd0cbe17dc21480b10b8902f6661918f224e30048b082d3215a027c86b8f290352038c4798f85084a13bc2c38849017a070c7c088f10fae14a407f810510ca0e9c08d414b84ea33940738b6519de33b42cc897f009e05142d2806b05ae2d8c67480df180226ec1bb89cd108e0b7c0ff886909aa09dc138805719f217ac076882480ab1f946008ce71922252c3d8860112d6015410482d10c3e181202accef19da16645b28c0110d2135402a805702950b7e673888b0d7a252c168427581be1f940738c0104ea2f0c16f87bd01bd0b7e1a281e105a70d145b088cb16ea2ddc3d3862e84eb037c3f280e719de2d8c5b28ce5180209d44238bd917da25fa092c7e512a2049213ac7bd01bd039e0738cee847f1ebc182423788de33b2116cce710da1efa092c89f024a232c3328d950f4e06641358a07140612a20f0c65b0b6105f66898a0f02f208442b186c902a21d3c20b41258cca227c0cc80d3140e0c4a08ac09101b50426126823e81d7324418840e781be039c48d80e71802037c48a842e81cf300406f806b19d208b46728237198636bc2fa861b05be03940f0816900ee019c06f85f5196a36bc6558cc3180201ac1168ce5125a23ec1e181ff021205a469080eb01ce15ec137821109d60eac252849719d9042608a846d02fa274c6768bed028a1664092810906ea10fa08ac92d03fe1c5c389892905b605a403b806704ea2fb45f18ced080e05142cc823d10d211dc13c811484eb2cc40a089d306ee33b40a285990212172c21f826f16aa158c2cd885d0b41078607681411802039413a8ced05a6078213acc0101ca) (ReplayFast.packedGroup 6 0x1fb411e424f8a36152c288424b8d3614e20aec51b09f6144209ac76115ce04d2083c10701f6339467782b1055a0aa412582b119ca041c1548cef09b203ec156815d04de04fa125c4e7053604fc12588c104dd05760f4816902ba052c46087b31802093c13183450635136608382b119260a6a182c57f0745041e0838cef19ca0ac415485990da2339c43a80fb05620ab415483050f66230413781aa820f0aa4677859919ca139c07b80fb056203b415686f90da2041c67386c70d9d041e08387b3118209bc0d5410799ce1afc4a683050982240c47688e902ae041c1c7809d09b11b4664984cc8d9f020403e808319221312363ca77027d06d647281b480831d1402046b3849a1312356cb550d7e1f2a353c13d0e010f0640983c08d33054c34c84748d2b22744ef4219a14208644ef41ed8bd207b22a3cc93108510d6177854708690f0e5cf83c289571a9c255436196c20d82348ccef19263244266821319cd1a3e64889a5170919de2968ce48613339c3d5894b0b9e0c2218ec1870639086e10d88c08ce732440f3414d86d60532333ccef07f20a92308cce914a6184214accef0b2e122414a465d87ba33aa0fbc1f702a90fee3a683fa87332ffc5ea40878d7e021a152ccef054a0e6232dc7f50671194e163877e8c93324c648832b19cd18be17c897e8c4b19b4607828c8847108c672413f827e33ba30bc3370c2e339a273c599040e139a310c6e1168a0bf22bcc1530cca15e22f8c2db125a0ad22e0c0e303523ca22dfcce7192a1702196cceb16620cb216cc2d919d5148e5378938844b07fc291403d844a00f21a7c07b069d0876590821c8997132c677439b9ae20e6a1c2ca6f070910e60328438888701942214137801e04da23ac7e308e9141e53a85be85cb0b9467743a9875233ba1ebc3d719d5124e43a850686c329c44bd4017801e005a049c3e501250c7e1b0831e8613339c18484c68267124c099428786ea17c20fec8ed050d04560fe811485cf0b9c677403794ea00da0f4ca750f79056e007815a836706cc86040218426246200ec01d003207a200fc021003e07a220bc765082d06ee39182db1241010623880410375187e4f88cec881b33b40a2852d0819186e0b684608c172514672416f95d62cfc0b74605855e1ad41d245ff891e0ff2063c9fb050227dc06341b3a18600bc0d945fb871e055c35a875a872f19943798396808300a402045e3890e17bc1b985e28bef33a460488d2888727440d087ee887333a45ff8438867b33ac2ce83dd0811085e5378216847707fc3fe823a85970b2c5ec41d596ca123c5ff81d481b7114c22140938126036a18fc33d063d17d667385fb10ea159205bc0b721a105660fc818f027a05622dbc2c90b3a081c3e3432596c63004192455381da0502205cb250d010f666078856807b00f44d64315813e10220fac1f519d90a5614a8cee859737545eb41ad8b6e297c0d6429182a20a4437f82ca82333e0437a8f9d023100ee3548b230e4500ce01d80330815032e1bb89cd061d00f60f982471e8a278c7c18315019600f21beccef0b3212240d5434f80fa19344664339869e4532159c09106f907a60f48ce4813324b42d4809905b61e72107c6d9041e0aca0d2c9a5119d00f60f982471e8a278c1f88339007a3de41ec81a51156154a2f1c51d0d2917665aa846d0b35035606a85e28b6f17ec53081ac852b16ec14a437d828a0df2235c99f0ee101461328050886b11ac2dc84348b630c3428b44c584d6259c0ab435b99ce1dc4182402d86b600b40aa413383f604ca0a6c1950bde1442034c069068104de09b814d002d0b66189826b05b1098e1328980841b13042628db519cd022e106808a812f1afc135899b19222b7a016c0970059057e67385bb02be098a139c27302860d4a2d7c0bd033d16b62f68cee839f3eb40e7428791d2201c14345a5834227fa2c8c52d19d9161e5b28bd48ae72e346d28b88847f339c648823e8ae3247c4918bd48ad719343b1872087571ba41d545658aca339a2b1c64d0e4115866e5884a884f41e410542e19d3e3acc35086cb10e2109c170441989f6009a10ec2db059a1aa437541e799ce1ec430080c38832030c26340ef843a03bc2da40c38186079a2adc6170ab31b3c13b455594ae23e22a7c46d01ee103a0b5c10d02d60d9a29ec48919d914ae2cc820703550cb6196870e8a5333a482b83c513cd1456135885b080d141e4a587e509d500265a18c8f12b20022282c4ed103d0cb64c4832c83cf2e2c32285ad02ad05ce0b981e68a0727346618bd889df2b646de8ad689d724b445a421799861bdc1c2415d842e057226ec57f09910ee6673894b10ea0ee2252cce519da123c28e897e853b33a45a7829c88ef33a44d28b4f0da111d633587ee888f01ec3104229a19608a2214c6d9055510861758440882f24a4391441392a228aa1fbc74920c508664fc836681b7086406d43b999ce1e9446c83b8876b252c3f1866507690f862b985fe8613366c184427d84fa0b921ebc6a512ed0f463d8860110820eb40ab41239f1a339c7bc8f3d1d3e0f842a6812283db06240f68d25085908ae3d886448403080411543c38f4e2e121e0c92b02ad0ee61848d9b0b5d0eb6428885319f50eae59886470e110ea62c68d7b05c90a966bd81aa837f0d8c223412390e206fc36782a51d92))))) (q (q (q (ReplayFast.packedGroup 6 0x142a066c9bf0199028e05181d8855307a40284253849a055a10cccab075d02a63538746813b028c04e80a883eb028c2b141dd893207d20ecc09d0e4d0746675832f0b2e10420dfcceb065e165c20441998c7a3ee20c5ce9f09b5060674f86cb031505261ee844f037d04be6738f8f066e2662070c5e70c2902de86780b7005e086206fc7f5062e1dec19c40db873e1b140ec40cd9f2e032619b87d881730cbc1ce401380260c4204dc09b094d02a649686a2813333bc21d84a313b204fa001c94b198633bc3f287c918021ec4648876d03321d6400180990eda066400185ad0eb20d1416f86bd19da2d8c5b28c910f621f2467787dd015233bc4cd82a9025e0cc405c832504a502e61f6803319d502a613c85cf03fe16342cc8ceb0d8e137c11c8ce481332e0c06186451186231413c85cf02ae032406681ff19da02642cc81dd06a61fdc392813d0fba059c0c084d904220fb406d853881331b7c14582db10d2339203ec2db10d100ce2cb84c8800716b465a8cc30eda1d6464887b11802252c6778cab0fca01ec054800300660504675865f108a040c05880b510b60d5403e8b8b029233ec1e3849c80fb2f0c5d585c48067252c37c80e10d7e197c3ae80b51089000e6618cef0b5a18f4001860b16621972001c63d0cbe1ec43f2894b18023244054864d0c622e2c67687b100fa30044a58ce50fca211442d80b50b5a32d4661876d03321d64081864d0152186417c876f000601ec3e48cef1956052405c8ceb03a20f742cb830f0196263c4c88a110cae13a429f8bab06662e840b3899707c200cc06f809911621c72318cbc31756284205cc85b19f602d43f2894b18021ec4054807b167e18c2054c0a901711dbe4a5846d09ca3674223419993a206623b6c7c9111622243b8884703311c960a981a10fed1aae28e897e86bf19b41af86aa89b73acc26d8724821b04343b7420b884e0ec41054749839a3ca227acf3d09e91d1e1cf81d90763227482f41a38346359c1d8402999ca0b1c01447259e52091a288c5e9091e144216bc4c3105608320f9c2db05ae1c7a0e6c1f313c607343f983f08d730d8c1bb84768b07324c2dd8b8c877f16cc2dc83be8a2b250c3ec8583066e1ae21f9ceb30d960fca210c17b08410b4e35a82d2875b2b941d685148e37152437a45558aaa173a35ccf8d136d11ce2388d5f08e5073e6738f8f066e3e5c0e7407780ee278c0e687f3074d13d63af8f45039a3ca41d344bf89ea1c6a119c5410a9213f437a823282031e9c5c58b9901fa040433e84be83171d7c0c541d9a0f607620f0d07b03c1082e83d820a8d5b41e40f045098e921422353c74920c917063a385088b073ebc4d645798b823e1a005c5c10015038e0718f848a93038c7c3454181c6002a211c4230a91091e2118f8283e707cc2a0417783e6091a03bc1770a8101d6033807700ea30041d9430990fa0c22297c7dd0af1142e5b085828a0f142c67741fb83f61a9a272c46d0d59086e24c821a844b122411244d994ea139204ac0f10129118e008872488bf117c29744438d72222c2314439996a13621b0c9cb06c1063e033843880e701cc2214137831e04da23ac9c508e90f0643c850685430a840e0435f86be0f0238ccb450e322c7a38dc4fd0e351c861668720846719d4119471b8e3608ca3b5cce71f1e0cdc27f475f82ee091a3adcc9304cd1d6635f8c911015189646d813487bf1f7c4a88624854f0b1c153409587be02523a7cae7018213ba2c1c9d509790a3604e8916814f0a343d68841014e1e1a0c2c51d030a1442139c1ff04e514a61fe8ce4818b04ac062449b849a054a199cced06ea08443be81f484a7099419841c994e20cca08bccef040e135205dc0bb022d04ae24d84b881571934055871c802714a409589de801b004c006825303910546315858302ad011e0a8804705211c966768015064e26aa127c365032a093a33fc67f0e491d2e1bb837308ed1d0604f80910e451cee474827919cd1ca61f681aa8bb714742ed44a5a0ae33a4284850d10021d1a24ecb3f09390d761ae84a481b7036c67547058cda1c121aec2f906b919a62f786688e43062415b471b823219d238bc0fd01ae20fa30dc2c71341182e59c85ca8bb7123c317454d8c1615322c9c929126a33ea0d9c61b036505f667489a5181e05f2297c2cf0bb614bc2c9439999de06ac5b2848f0731142e2cc848909991426284850b113a418a38ac03700a10f664d283d88e27303c3e743f183e60fc2386c6bf0e0b2d3c3af4271832209c21e4c3c919d50c061ee83008e03077c42246f7901e26b2379ca6f0e291bc67a289e28d2b33bc1ee878486a30b8c1778cf883e307c467242a9970e37545c2421f86ca0aa20e1c21f06a1021e039895703862d1404343518d2a0d42377cc090f2d02e605c88448d471aa439442ad871e0ab2304cc010c111a364e7868c8c7b041c67642ad925a0ab220cc2f90831126e054849a8c77055c2e786b711a9104e3d3841284ff253431e41f784fe33ba034cce90492154403481f68a9700dc46f41358d4a04d2217c905121610ba2a1c767167e1d6229ccacd15961d6226ccc8b12aa2ff445b4107820e33bc24b84990db100a60a280288287050c40142b199ca14b46bc82050c750a4e5988292855b1a8c14542a98a36150a083c10719d60ac41548890847b) (ReplayFast.packedGroup 6 0xf6a245c5eb0631121e7c68f9719ce1f642ad851488fb33bc10385a9054e08140c381830efa1f9a239c5790de90c566748b4f062911763448384812f2d145378096884745841f7436f8b2e12ca117c22f06de108a20fd127083d090e893824319d90fd66728cef0aba284a121c3f50c720fbc1aa824302e50b568938ced216a0ec43cc82d5110644bc29a87070732430c1008af9088b0d541e5872a88470d54100441fa25e0b520fac5170bf20f4c0fa440984ca17f2191d0a10a620c8c1cc8799081208021fbc3f70b3d1026399835485ab449c67683f50c720fbc1aa82010487090c29a83f705aa44e21fbc7110a650fd63889146876342ec86843ada172147a1cec54109f90e668c783f486df463c20f4355a31e226a1a4c3450e490c0657083ac83870c046774127824e33aa04dc94f0385021e3558cec80cf026c675406580ca019c043421f890e087a070c0e119dd091e2398cec8437060421141fb891a07ea06dc1830435035e06d80d683030734123414d890e15140a64109931619040c04091969e0692045c08b01220422095c8ef13150486095812102ad0c6e6048856855b253436f82ac8633081c1be425584be095426a40b98a5a02e218ac6110bc107760ee8cec855b19843b1870c806b00d467740df8cb61dd406f403399de0f740194249813e09220a6c51b0299002e005876a84bb1f7444f424b9926210a040c6df00fe020210ccc010455078635683b103c1035e82a8ce907ee0862063cce904ba2e345c180d7018d011e2f5804684930a2c3b4811a8037006400d810c8433106c1cf41f58f32463c2eb41c3996a1f4a0c0c8ef0955049e34f8a750da502de6618522814709bc112409d90e2070a023c489093900ae36f802a806b1b24421402b805617ac677402b8146339c01580b700562cc404e88330146339c43a8035192216f40ab898919de00dc10c843906c233b411f82170d7e011c42382a90aca06b441840b791ee33a2051ccef0bd633bc672855d125a00ac6778213166202741d58459055215a439a872d049a33b40ab826b13362b6c0188a770a8d024e592860a8007000c0c6402b99de17ac677809319ce3244419802b10fe00d405185bd050226945ff89c3121200ac0498ce70dce21fc09380a2812733b4051802b0dca33ac4968093016e33ac07040b788fa3392051cce9005633ac67682df012721fc67783dd125a18f434d81670496154c30583c7011b0a8c1ba85dc806b339c648857680571b7c0fa8cef19da33ac1ee887d108e165c893808d19ca0e6431a820919d633bc1ee85471122126424b830722c2463c43a8ce721ae42b484c8833125a33a482b84091d3e00d40bb8eb30a8206044f185490e3613f4049892d19d6082443a8ce719de224424b849919d200d42048e9f0d962d9418390d7215a44e403d807f02da181c18b802b1e52410443a8f8f0352150427f81cd0e3608b48b0918f21323acc03b8247094a3e5c18680b70fb221240c6409381264104116808106ce1434794830d00ee21341cf90b90a420f4c1b788a7014506fe505831481030204156409399d60f74222844f03a206fc5aa85d9013e028c145834902ae1cb41aa403588ba024c3ea402b99d60f74197852d089e0d8c01a81bf07b609240158779073902de82b8ce921324124199905f217202dc29089c681270f7422e860b012507d6677883319d633b40fa831b19d2270c5ff83dd0b2e123c2648319192616f42bb88e0863733bc26c8ce483eb023441981f517fe270c677848b19da0c6c0fa89c317fe33ac672892d08fa1ba41a285708917339c64885bd0aee2384093cceb19da165c1ee89c31066049c24585cd0f29122e67389a5117d11f6676859707ba270c5ff89a5042615742a387950296274c063890883eb33bc6768ce9063608fc6758ced0b2e33a418d8833011a211c09386df19d60f746738c910aee16f449685530c7a1734305879503ea055c4cd88be86df44e423083170915049e1ee8ce7192224b436f850b0aa618f4305830f03ea2d5427284390ace1afc4cd856515aa1a1c46e8127142e19ec5f3867c863733bc675808d106624b41ee831b049a126c1b783750abe1b7c2a385530c7a182c2be81f508f9126e1ee86df0426154c31e8547061e182c2ec81f508f90c6e675859707ba084c2a38795063511f60ab899b06490c6e41786fd106e0c6c0a9408d99d60234677887519ce082467680e111222d944404093815e024c39b884f08f9023659286ed1066330c26d89cd09d6023438c4343842613a2066cf8f019a339a023c6df192221d4419863d06860fac1f483ed0d9e011c1f581630cb209bc3be81590acd011e0a98ce5008e08fa0a5c9a517fe2e3406b81ca80ef3acc03b86cb042a126a023c14b008d126e3af871b09be18d47938247039d0d0e1b186a9125a223c31e80a30b96103c21e834316aa1c8c384872d010a00c44cd89a30936055a1ccc209122a246c1cc450b86c617ac31e83da89d30bac31e82be89bf26fc0e744db90fa1fac27544d986e6179c2ff431599d62824227832f062a1c7a253cceb16620be42b086788947282c384449d87ba165c2f2441186e614a2204c57b02810f864e68718878f33bc2cb8a3086ab266c56a4035865e165c01a40db87ee036a199d04901510cc60ff879484f71ae413d41d994e2)) (q (ReplayFast.packedGroup 6 0x5143a284e7001205ec2f6808d0142242c48d84e9047e0a8c67386470e2902860bd82c719de081c2cc842d054e0d5c17a80f901f602843be80a5022e0c8402985be81d333946748ceb011b33b46778599040a0b1c103847b013e00242f680e3020e242c1ee81c701260232071ccef040e11f2064c9cb0525025682f8094817f339c01b8c910c8e193438a83450f5e030a04ad13920ae33a48938ced03ea086c8a6914f13be13e404a40a98bd2123c12740998bd633ba004c0090bd633ba00dd12719da035c82485f920be1e641218883225e14d43838399216a05cc850835513be0fbc00d8804812f0d142194095973e05aa043c6b505f900be89c912703c20eb40fa83d3005d01f63b28346801300246778040809f119c21f404199da123c6728087017e013428e81450b32081c0c482c7008100ce37e805080130024676803319de081c1be850719ca0b1c1cd84e301b500ce0048ced00663394677820708f900ce0198c910f6200246768ceb00fa255c35f80970dc21884223804f012a339204bd0d7212e3a7c0bb8f7901c61d240048fb9097e046433a803300fa0cfc252830d20ae33ac35f89570d963cf41f98eb3084a32443d8913919de081c676859922c2449c7c08ce5028a0b1c27380c9143e1d1406b8f8d0982146417088ed07a6048c1e589b10645025667784e7143e1cec260407d801200cc6768ce501ee33bc10386b119221ec46008599143e0b1c27385010b6a060c178839b0f2a0f8c075404f812e0e3a017d139218200bc212860f05a900260198ced19de166414e800907ba013c6778ced012a081c1d480a90b19013e04c8319009e000c19882de801300cc4a58ced19d600dc004804f0dbe0b9c223807c81532d940014009806633ac598894b0fca33b4677859918021ec464880090fca00cc4a5860319da0b9c03e4009840e02a44e68cc30dda140c5378ce50b0e1bcc00482c717da2f9c3138b3b08f618bc4b5809f07ae0f4457284a8815302a401987e5129633ac301807c815333bc0198ceb006e081c1b08b3119da166414e80a919de081c14e836319ca118c20688c68153000c5b28b63068a0a6c381864704a2339411c8869013e07ca04cccef0561025667783dd029203d4078820706dd01f635f894b0fca30043d88c91076a2104260835b01d209ac0e4404f9802252c3f287b1108232443e486bf0ffe1b7c21c85430ee20d143ac89af0262238c475859319f632ac36a403399ce00cc676809919de07fc23e8ce4806733b4677859919ce07fc04c90ad009e1bf47bc8e9f0e923e040bb80e30232073c1ce81c5066e3e3c7cb82e10b8614241818c0122724584893829d0fca254436f82e5006609f41ee84470b7216cc5b2862b1102118486b807d21320c340548871033202542e5904108a2112419981f5229a0ef425680ee8153412c28b91390152089c0fa90a1062e126c4d840ef858208ea03ec6df12a207fc59880df026a15a4672827900f9037e31580a704ca131204ccce719da037c675804f042e435c36f8951088e33b46738cef03fe42b47bc8e9f0e923e040bb80e30232073c1ce81c5066e3e3c7cb82e10b86142484b830d084a1b2c7598303227216648b091271e7a33947948145058e139c3a28279026a0c5c13b81f507ce026206fca1f19c9026682580a8812b33bc1b1848707b5013e6768ce7053a026404a8ce505da33bc2f9842d01de03cc027409599de07fc019846d012a2d9424c821111020c2a04ccced19ce339450f8ce519da339c67781ff0b320264440879507d20fac21b8464813333b46738cef03fe42b414e846d0fca33940a28ceb1662109484b8303180244e474f81771ef2038c3a48119073a3e040e781c50b32458489390d7025e066417682c70ca608d43a281430306061c04f810d04de02643ca840f052e132c2c3842f0ae241043a08cab196a1c7c2e080df0c8e0c340fa8359073e269482b884c825f33b467390ad1e7a3a7c79483f119ca33ac21290970606300489c81771ef2038c3a48119073a3e040e781c51f1e3e5c19b9161224e1f64284830d0a2e11d40fa8227229a453c8508b9d09ee229409789b1138626943f289510cda126c1d2831a88eb3de474f87491f023e3c7cb8ce7066e1f6479e8f2907e233ac1b09097180205dc0718119039e035c0549057209611d409786230c1a09ac4a8866d169e28ba181c30319dd111607b8148883f065c3ff42e19d3e0b82206c3eb0939089616381f90912089409c839a87e73a7c1f942b199ca33b4158840c876319bc1d9421ba24e33b4675909701ae42841d690b507a60ec43cc841f11061c1c29a90c1218600bc1cc8b05088a0802091cf2919ca3e3467381230435082e213820b078a1b0a232c1f908c9127631e8465858e1192170ceb30d96153216ecc09166211d467785e719da123c0ff832b05ba03843638c930c26269419281530d3a07046728ced017e176c17043c3873e07d21acccef0ca6061c0c1826f0a8e132c192816700a101164a3804506890b861e18358855f055c2fd86b50dc61e04157421b84360b820fdc5ef033a03ec17f419b833607ea196c26b06590b8679e82e089371b7c4a886b50ec21c12170c2e10ab221c210dc61710e1013e0c1804e81930324794821a88fb33bc2f5847d090f03e407d81c681930324243448d86d6) (q (ReplayFast.packedGroup 6 0x3ee400c85ed20823a7c0bb8ceb212e109479481cd030215241ce841d044619d42e0884d061a108479e8095007a0074311860d079a007a04ad09720ae41048248333012904365098008803f007400f8623036605ac1e1410199da0b9c08640f59e9e07c47a840e999221ec44a5863a819b0b7467440ab860e33ac59880090d52123c67485bb080a099c0e0870f14a6198c6048484803733ac135801b04ca1ca418480978afe225203ccce900560c1c6758b310d52123c4968bff090a0a0432486c707ae1d3c4fa871c803733ac3548b310382339c1dc8309006e0b644c3869880330a746728ced0032006c004810d00f217ac04b83dd0a8e0d841d5892d16621aa41a780810d66098a04bcb310d520704048c361075624b459886a9069e0204129826280f317ac1f68079091e0dcc18384dd094e048a03cc3ab04ca09341b08a75034220d41d785a517ea2ff44968b310d521b7c1a78081103611644f681570e5e1ce44cd82828033339400d80e902923e3c8208e9f02ee006c004810d143a3ca40e68549073a3acc3658181083a08b47dc86750b8208542f5842516621aa486b8ced215a0ebc893801901c2123c26c85e306e6425c79e913902460c3460082f9094e145c2bf83d30e521a440e084a907ae1d0c5708275019a01e48248333062217e48508799216a220c3838535225e18e48a0822f22aa0c5c19c893701550066086801b143a002467685eb075e2cc435481550032121c2cb83dd0b6a172c3c287950a8e0bc417182ef04b6114422485b301ea33e437e8c01012e1d0c0c3814302e229d435d85f10a8604044338932803345840aa91391d3e4104086801b084a287436580091e5205247c790d719da17ac85691271d6606047cb8177039a15241ce841d045a3ee433a85c116621aa484b830d0a2e0f4c04883ed0382050c34086d70fb20ccc00c81f520ae0c5c4d281588123449c21290ad20823a7c0bb8f29039a15241ce86cb030210741168fb90cea1704186851707a63e5c421817322c242b42128fb9166241041228fa30dfa025c3ec86db0d761a040489057003105ce2da80f901f6132a0accb4f05a5050e36d814282ab04341738cec829304342f58ced02920fac1f4874d0b321104163825509320e6a0a4c84304be16d407c80fb0995050e36e8096825f17ac243859707ba16d412f87848247062428e84fb0a21025e1b08197012d048667385e318020d1433941198a0203c4163818307350436509800881eb165c201852481df3e5c37b40e586a20b0c67c401b99d603941838cec8033449c6768333003617e400c8799079a0fda072c5eb19d633b44488b65086633ac07285eb19da121c67287e9054d02be05782490725039667583dd0b3a06342f5879480273a7c00986cb00f10356163817b0685034639d8628818b2d142cd40a5865a33aa050cb5508da0312012c38f1732009204cc32709220572037c14b10ee0dfc090406385d607ea012c9e9071d0026012800919da018c03780a119da08f41738cef0912081c04c40a199da018c6778ceb07ba03c204ccce70d7e0ab45a7894d19de16642f58ce70d8e1b44569846b01a901be67784890406081c04c813f07d21b6403781b8811b17ac052406399de17ac0048063004a33b4050823d011a029467240a199de17ac103806f037203e407d84cb0efa09bc47b815919cd01be1638ce480c733bc2f5800919da034467280ef01a233bc67583dd0142018c012806f129a1b7c35f89730eca03945b2858e81df029467340e58a8632444d289c317fe274c0a5857317ce0d1c19a40d199de33ac676820708fa3392050c025001233b40508cef0bce123c07988f7169e26943248ce701de00c409983eb0d6a1aec5ff89c3047a0dec0288345170614a406880e5024103ce677848f0bce065410388f7027e339c1f48133085102866768ceb19de0f74050406380c633ba077cced0b32339c2f584c88193179c24784c88143179c247858e80df2ffc5ab809a80c7002419d8ce4809b33b4293848308e201342788154804b002401280a100c633b467784890b3233a42a8820305ce0d8c08b80f10192339c64983eb07d209bc14886bf00de03bc5aa8031134e0e440d140ef83c60d042678383071a11e2064c0fb0db209bc18f408d99ce0d84077871480c70094674800919da080c0468cef01e20fac1378211032603ec031408d99de009467684890b32002410180a1166233a4173811701e217ac6738c9307d609bc1088163032603ec2ee8ce5028a0b1c15383790dbe032435f808d0ee20b5a046c20709ce02340fe40f1891633ba071c2c702f606f2050cced004a33ac6778489040e0264448408d8ad6168c16d808c804b33bc2f58025041207e42c0408d813e11ea012c08d19d200246768cef0142339426c802506c22cc467681450dbe002408380a509ce0b1c0bd8ce708f60a2435f8037013e06842d180e317da0b2c4e880ef108d038e673802901c606d2077c771047d00966748ce5014233ac6768cef112212641ee81450dbe16640048107014a139c163817b040a024c673847b0512132c10886bf013e01bc01286510b460a8c071c1fd12061592050cced001233bc2cc8ce5028a038c27382c708f61d1405040e98dc20e12052c1070a1d02366748ce501d22cc41638cef19da081c23d809f0b32) (ReplayFast.packedGroup 6 0xe601c826f118d00f60018b31094500be7a78f5103d60e8200fc3630896013a006c0f90019007617c85568037324c01e4003800607e410485808007000c677401988ce0d42009cf8f1d3e3acc0c080ee8007004c00480190bda33b400d889119d6000c04180908037000c6768013003200245b2848918021e9c34180fd1b5e006c600802b12a2211200dc9131081001e43a88d90f5209fa001c0090032004c0018ced091e24b42f6830719d61aa4598801f19d201cc00f8ced0032001c001830719d62cc400486a9002624b4488891d003a004c00c8009000633b4017801a803b0074066407392a60a2c04b813f07da0c4c3ad874e805f007c0038019000633b42f68bcf0155007e0038013001233b4001830719d62cc43548019091e24b42f6837305ce007c36f8012803f254c672813f07da0fac1f482d90832061200ec64d051a1c7405a8268803717b42478411179e01e2003c0090032004c0018ced060e33ac1d58b310d52123c49685ed000e33a400d892312a5001e67380131296002400c800319da33ac01b88750756123c2f687e50822048467240038012004c04a801d003e33b4017801300320f7414a85ed108616cc2dc8c9311222d946618cb5195636bc8b08009125a020400180130c7a002400f8013003200741ee8ced052a00ac040802f0bda210c649889109322d9465a8cab198624b4049856b02ae266c0b7807312a21c2c03e85aa8007000c893863d20823cf40058e9f0e9211cc11689511802029c37e8367227242b486b80930b9615ac228844908c2055c18b80df133605bc433811f21321c2c1a38007082e3ca467c80bb07e20f6482b850d061a07d41cf884d01ea137a04acce913862ffc040831480e711b417d8071015e1f52017c0131246006200fc0130032002400f80131246006200fccab196a33ac3548b31125a254c1358459071e05bc20b8895133626241a3898b14c212ea00ec0130012339c43a8019125a17b4489892319da00745b2889119d61aa45988953012e16f42cc86d0803b004c67681070032248c489800919ce21d46d7892d0bda007c448859707ba122424c8695192600f40158095012636bc6738875122600f401580731246330c49683d501960c3c1088167003a244c65a8cab19ce21d411f86bf02de054c2fa89830cf5007e00c80131226248c67680090bda33ac5988459125a1aa44a9801f0afe31ac017409799d609ac59886a90b42055c04b8728812b122467489c303aa2ffc4d280c6807b30040f3402f99d62cc40048013125a1aa44a984590e12339c43a8019196a32ac2f68081071e27b44c4867b1772168453b82a5017d007e6758b310d52339c43a801f0b9e055c06780c1093e130c1f6824a803f33ac59886a904ae372c44a401d8ad6159a009cce5002607b4009801900122f445e78bbd003a33b41838ceb003e004c676830719d603cc00e401f8cda2d3c1ec874b024629345278a510c0a129c0a789491315007600c8013177a2f1c5e78bd1176a17b40048ce906e633b4183848f07fa178c6758b3102461bf417c85a7094e15fc394869105b20f5c06f87a71b161c5c5c5401399ca33b400e8013138600642f6800910d603dc67385b505e20bcc604801f003a0464676401f928e32443d88b6517562f1434787b91122210407e86b70791007600980190bda00245a7801d0dc2102c676801f17fe26940178ce7007a165c1ee88430a8e1e542c1814b162e0a7a01ec02f1f1e339c00f913900120074370840b164a1b2c759801322c23ee400c85ed20823a7c0bb8ceb212e1aa42128a6f224e07043ab8f290dae42b418b8157039a060438d82331f2e19d43ec85c120920ccc18685190bf20884298839904020d541f79159110608a485a90a1013a108479e860d0d4100be19f8012803f33b400c85ed0606339c19f8012803b004c5a789c3083645847dc80190bda00248208e9f02ee435c67687490316302419f866d0a9210746738f8f046619d47cb85c1215a0c0c89c89a507b20ba452682af0dae01fc3d387d9062e41243538427003a165c1ee86950f2a067a00ed04119d6425c2128333224e07d2009cce5003217b4004810119da007458b8b13163a32a4659801307ba2244243884316ca16d464982f1003e2874175840b018a3004433815102ae1e9c5c18b8b1346009450d8196803f284c0044013803200746598ca9163a2c5c5929127020244e482b91611f7217b400490411d3e05dc67590970d523ca40e68549073a088c00f8a1d1d6642b43ab86cb081610941b081c1062e060420e86750b820c3428b84211e7a1bf413a803d20920ccc82f85f9044214c41cc820106aa0fbc8ac8883045242d485089df002641b47c781ad0d7e32444bc880a803f002467586a9003200746598ca9163a2c5c592810119ce1b9c1b081c11922007c60089570f62065c35788410c021adc2e785a101d6131c428834506021bac4508896803f339c6488ceb0d522c940e086e702f6102c35f85cf026a14dc2d080510f52087415e86ae803b33b4080905719d245847dc80190bda410474f817721ae043450e90ad003a0f74243812f1086172c2da8f8f0b7216cc228844905c609141e783290e92062c7d1847304663e5c33a850d0fb22134824820b20be277c017401d943a1b2c67690ad1d66449c89c905719d2)))) (q (q (ReplayFast.packedGroup 6 0xa441a280ad04d605a40b687a706fe01a442280fd0d0500d60018ce9031e288c1a287ad19ca067c6768191006900c60f489510dbe0ddc35487e50bd618f4496803119d211b4012886108b2254c39e87310e6e0a143c9826a80230ddc00085eb0c7a00441f6804799d61aa4150809080630f7c1bf401180060004673821300220f1474f81770e9215241ce871b0dbe25442238ceb03d2109484b90ad0fca30042f5863d21ae24b430587090afa1d540448317045a0d1467689f10a8e16ec89c80df224e00c482b850d0b620f4c29880af04020d5405a88830f3217e41cf884d00ee3ca2018c9a5064a0dfa008cceb03d21b7c60085eb19d2063c51189a5169e19b41a2824d0f5a12544598ce5025a03043414001802233bc02386e700620004001806f068a0204032406f99ca00c40018001008e33bc676832f0a5a01bc0408ce880df33b43d88c011922251c282867080cb33a45a0817c80630004023801119de33946768003065e14b41ee80310b2e122440f84d309a100c635f8b450dce32443708c0100ca255c04180dd0f920d144bc822b017d004667780010006113c1ee85eb00fe33b40088363001a1df42c740118002000c67683dd089e17ac03f804719d226945a78031002201540b38207038d015667489a517fe063c648834500de33a2018c6bf192200c400140118b2e17ac1ee80030386199c2708010808f339c023842119c900c60188ad515f20742023cce719de339450e80870dc22d1404189d7000600046728cef08be339c1098c01089e0f742f5836301562c5c676832f0a5a011c2cb89f100fa151c3ca80c50b6a219c22382e302a2055c1df87e912ba02e415b81af00a902ae0438cef0bd600041ee86e119ce084c6008ced0b2e1e5425a89cd17aa2c943f083e0810f021c2f58cee810f339c676829d19de0004001844f06c6003410983dd0b2e1e22041c761010d01fe1b6879e80f733b43e48489134632440018677097a182417c84ed110d00960018b23166617ac1c54001800233ba009c7011071000650985eb19d6032c1098c0119ca000436d86dd0dc60d1406285b505d6004c3d3868301fa21043f080328027032c6758ce5143a000410986e3018a000c36d86dd018e16d41758ced06c61b8400f83451b3a30040098a7714e2099402788430a8e172c0cb83b30f5a2d542d98b8b08aa029c42081e50e7e19141a8813509ae040c09881f109e621bc439853b1741004e67280010dc2084c37186db0dba031c2da80cb018a0bac009860b07d60fa430d40138db61b741a28c0119d61aa4009802504d601ec254811d130a286203dcceb02ae22ec09a401399d63004009826c804b33ac60080138cbe0d841d940018026032c672800119da2d94013400199d629bc1098b23168a33b460086a9000201ec041895d0f4e1a0c0718c6d00fe10dc07780c50ba2009203fcc6d18021a0c5378757168a2874109854709ba039c5c18497093200944d186d91436065c06285b505d61e1a000cceb164629bc67686a9038233ac5378757168a2c8c50e821318021aa41c78157007619fc0778a1b0cbe0b6c05880010192221426e401399d62cc4009402784260b1c09f80f30535004e6758213002629dc01387950b3233b2013cceb002629c453a819714ee032c6728a1d042630040018ced0a8e009c26e849709321b6406285b5081e111c1758b550b361bf406f4027842633ac0098a77019633946e58ced0a8e000c2968c010d520e8c17c802712ba051402a402790b2000c1c78a050cfd004e6758ce5042633b40098b65004e137413382c701e5009e67280030cf226a2009cce50006084c0658ceb143a435c8568ced0a5a109460086a9212e3ee4067807b00fe020c4ae87a7062e1a0c07e80e318da009c1f583e90e9a0364893808300fe01ec7948e9f02ee07342a486cb1d6602ac1ce8675038a44e464589610296415c25285b107a614c4057820106aa02d444187990bf2035c00988a90d7e02fa06cc02501d1009e6758ce50196084c60080031086151c26e819f1706125c24c8ce9134e1b641b180c50b6a172c17582e308aa20ec1df81b1072a009a067cce50006084c0658ceb19da14b435480cf04d609b4254857f05f2077406c88670a8e0b1c1cd40f387d20fac3a6821307360aec12c80da81df0fa41f5874d000614b4074c72303760b6c09d839a81c7000c2968679028a015206cc6a9071e055c39188af0269033e67586a90b4500066758c010d520e3c13687230cfe197c22382db0c7e02c417880c506ae0aec07c87e90e9a20fc000834c81930ad43f480c50b6a0bac41e40c799d22d3c06440c199d633a447b866d169e031c3a980c1019b300467481d30add032e672822519d90326674866d180203142da82eb076d028e0cd80a3033a087a060c6c10181031e67380c501f203ec250813903ed031617889510b690306673821305d6057a05fc5cf02ae1e9446a40bb873e14c42fc80af0f32080444180b506a90046008801506d102d68ac8422815f45841cc40ab8302107204ec1bf0005026e43a80e8811b023421040978ee20d22003cc91000d02560648cee8127038c67240818bd6111203ecd2b090d01e65fe809a80e733b424480f719d20d8c236855100e2036414c838907020e1c3c68291110e0fe40ad84cf096e1332027ca6f10c1) (q (ReplayFast.packedGroup 6 0x45479e800b03521bc4239822d1802274c5f19127031a32ac89c8037084a1f9475983a709be17042d883d3003e31ac21c86b50076190459f812b095500e614e80ed006233bc67689f1004200e421d8499042215b467689f119de084c67282cd01da0514045403b887230043f286b5072e0bf415486410f5a04c4420401f82ae007c4cd884d00ae415a01cc01107ea33bc6768021091e0a74076803116ca06344918c01003233ac4f8856d002a00dc2dd82130a8e009c6e5860b0fca2d542368039053a00542ec403982ae037c4c48163072e0e8c360809f0a4900860108cec804f0a7407680310c160064675801507ea00443f2802719da0064675829d01da00c41b0801107ea300430580150fca33bc1098037007209342098262807310e42a38ceb062609ac31684c50afe31b46358b551b322cfc04a879508760ddc4e98be3021100de1b087e503d2197c13480750162211c2974031803233ac10b8010804f339c1dc87b50c061adc4be401980320044076829d19de05042498ce6803333bc109801101da0a740a08ce5059a33b409285970f2a22041b98189091e144c34582bf0b12006200ac9510023284c6728cef19da04940088425215a3ee414e82cd01da0fd410985f3063a1c842c286cd05720e6c16288431d660bc4177825f0b76096c2d9875f09ea11cc1199139079e19d400a81a7078d005684b9127002a0d846008c9314de2d140738757004e2d140f286430d19009e3e287a70f2618ac40a834b0cca2d941a280bd10a61374093845d1952101a00ad0d70b9609ec2269041065217042d883d30a6202bc1008355016a220c3cc85f9073e213482b89a50dde2d3c4e181a506361e9c35a8280802333946778a1319d60f740768213063a33b41e380150021009667489c31812034c2fb40218a5633ba00ec4a9003a1b4a00fd12706ce0c5c05d401199de16d41fd81a707ca096c421400d803e003467780010022124c675802103da3392010c0211425007e00f8a12801b00940068a12804b284c6758031004300446778207000217bc6008003067e255c3128ce919da123c05186c70f9203fc0cb8007068a03aa008c01119ce007e00080e119d900460088cef13ae0094676401199ce00346738cef0002004421a85ef00060dac67685990656123c04a85b307d20fac37d851319ca33bc0fc8105004e008467c863d003d0036677800300020dac2f7800d03f2167424683dd01f60dc2018c00102f23392008cce919de00042f781f908ee275400883bb0f5a16bc1958cec802300046778ceb006200442f780cd05e20ffc6724031942611dc4eb8031143a3392012ca130426000424785e919d6162c21a86e114de2c8c00183650d5233940c481230a26009417c80210afe137425487c3086210dc57485f100761da423f82cf02e900d60008133032a17bc031820f00020264001402180b6017c02e80210c7a0392012cceb14de0d72009c7e50e25001e600841e8003002400087e5000e33bc0008cc30dda33b4012887d10fe1edc16580350b2e0f740094035804a0004003887d10fe02dc6754025800e000466186ed125a1b52003c00719dd004e496803d0139004636f8ce907be18da003c00707ba17ac000863d0006113c2e583db06ee11da003c0010022001c36f80030c7a17ac6758a77081e2d5403c8c910f6221d44a586a90fca24b43c18cab00261f94496878319d629c46e58a77006e3244354800306ee2f0c21e870912a602241328097049a051c676809b13360864304848909da04a418282468027004c2a7803519d201942ea8555098d004e648844701061afc2e4899b017d001e00086df000233ac00880370f62252c3f28c010bd618f400180070072011c1b18025118e116438483eb07d233b432a804f0dfe0a440b48069010a33942c880130855013e00080070fca252c39b85de808f00046758011000e00e43f287b1129630040018ce9008e013c335861d108a339432a81df0b2205ec0db4069868a01ec0a9404f934a000401b8c910bd618f4001834513a6072c3388bed19da1224276888705f2076404b81530f1e33940b480a104e1011e4a587e50cda177a01ac953004a00d201ccceb000e1f94496878319221ec443a894b180217ac00183771786011c01c804f006e32442f5863d000626941bf8169049a339404d826104e1013e674838b118e01a41f583e900e6030a01cc92d18021f9467586a912961e0c65a8007008e2f0c1bb8cab006e32443d885df1082023c01c89a50ce228cc035403999d2009401c845902a6044408983010951011e300833b19c9001e64887b110ea252c22380070d9e18ea008c00119d61aa460085eb0c7a24b40018ce7002201c40378363008e29dc02788c70c162d5422c8953010610e43b38765075629d453b8c0104ca0d14126875102ae32ac676899b068e160c4f84047800601bc1b180010bd618f4023800080e31ba437283450ae1019667489a5180217ac31e800314ee103c5aa84b90cd60192037c01108ed00d667489a501650046673800119d600d40084069806a33aa01cc5eb000605a401c8ce480cb29dc1328b630f5a067c30f403585da0ddc10986a90fca30042f5863d125a000c36f895103d200c401a846d004a231c038886108b21c244a983eb07d21da439e87310e6e1954044811b050a) (ReplayFast.packedGroup 5 0xa3a00cc27901a2339a007c00119da003c0058040801f00640058599001e081c2f5801d001e03dc00d833b19c9007611b8ce50566061c265401b8b3217ac103879519ce161421987fb01e2210c48d801a8033003c10385eb08d20454265864e801f0fa41f5800f0e9a3392007c207003200742f583eb001e1284676850709c6120200ec019001e17ac00580f70f160bcc23482f707d6081c676877d0b3204f4240811706a6014c2df803f0b8e05940b040198bd603dc3c582f308d2339c11b826f0042007413785eb01ee1e2c179846919ce0bc41f583ed07ba081c16480190422008c6748c090b0a18cc00f869308de33b200fcce919d609ac00f831480330064672402185be0084674869719c900860228236803f1adc2778c930a0e33b200cc5eb01ee1e2c17982070b0a09bc030801d05e20f7467583ed00da1a140218ce90cde043c60480d30ff209ac675800b040e0b2408580250a7a1a9400c401d84de058c2f580f70f1611a467382f1046e272c3b882d108d21afc6734019895218bc67684b100390036025805300b233e2004c04903b6024a001cceb08a6019a000c0090002000c00686690dbe0082001c00319d60084371801919d2000436f86dd169e17bc006819519de0bfc15582f119ce192c64886bf0c4a1abc3d787a90811000e67780210dc6007c00080030bce1232010c00100060084006814d19d9008601380010042000c1b5801919d233b4006803519ce0f043128b4f00a9009e6768cef19d6000c19780010a36113c247833d04621002010ccef001a000c0008021029a33b2010cce5003233a4000800306d6179c6768bff091e00ac0108ceb134a05fc0ae82f903b2009c00085e701a9009e6738c910782152c0d089db0ae900860008003003e179c31e848c803f00644e68476803333bc0008003001a02a4676401599ca01240f7846e80232d940c6400b801617ac677400b94263394677800b07d20fac3a683dd19d600541fa80110fca0a7416680ed04260afc0f48c0106c233b400c826f003e084c1ee8ceb07d609bc3be80db04b2099a00fc169003e104c028401f87ea004400a8cef00160f74675803707da029200cc3751802058c1d886848017284c00c8ceb004e29d4676801107ea300400a87e519de084c4f885470b7600dc0058c010fca21d43ac87ff11b60d1406f400b80160934209826480173394677801919d6004467689f10b660a7407680310b96116c22685b9005e16ec1fa801508ae42b41098547004e29d46e5904121ae425c0108b650932123c0c68923007231ac005818d195630043f28b5508da00ec0538032801710ec1bb82111e52))) (q (ReplayFast.packedGroup 3 0x42003c003003e0004005820719da339467382c90bd611ec04f86c7088616041b080070ee1005648d8580802717ac000800b040e166467282b30e9a061c1f484ca801f000400582070b32339415985eb001e1d340c383e90995003e00e800101da002c10385eb00421614007801b114630245a7859913860b246728869003e1e2c00a80230026007a011cce704e600b4122800506be15c45b2829a80433394001808d11ee339a00fcce50002002c676859901da081c2f5823705921b340c382b307361df40d54003803e00040058ceb07ba000c2db84af19d9007e67582070bd6163200ec0010016010200dc2f112a2) (q (ReplayFast.packedGroup 2 0x1afc36386d1009a110c0068169026e005c42381d70f6600141b08051041a00640d0825c801b084420a88250019001e676800f19d2000400582c9040e166467281450e8a000c00f821710d2049415980ed0bd6004c3c5800705de165412080db0422209407285270052174c3be804c800f007c00e8007002a) (ReplayFast.packedGroup 1 0xcef0002002c6768599003e000c10382c901da17ac67282b3028a11ec0928869042e1d1404f800f19d2001c046817b00120a1c673878b0efa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408900080200000009000a000000000000000084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408900080200000009000a000000000000000084000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408900080200000009000a000000000000000084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 157, 159, 172, 175, 205, 215, 228, 231, 235, 242] 0x408900080200000009000a000000000000000084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
