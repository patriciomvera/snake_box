import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e86c)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe61ac31823) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023846f8d9)) (.fork (leaf 0x13225c4a889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc39867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0x15626c45883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21a433865) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1422744d88d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1a22c448889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1518f2)) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d639c71863)) (.fork (leaf 0x1762744d893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762bc5588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b5)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61bc35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x14622c41803) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2b452825) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbe15c0f817)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16fed829e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xda1a432845) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234466851)) (.fork (leaf 0xee1cc33837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744888d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622bc56831) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xf21a432829) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e895) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d452895) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17aeee2a4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b45288d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1021c437831) (leaf 0x11b806))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4e821) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224447889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c63857)) (.fork (leaf 0x15226444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1de2bc5388f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439855) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16ced229c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca1b432863) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x202384688a1)) (.fork (leaf 0x1422644a889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc2b837) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43284d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10e1e9)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1857032aa)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ba2744d895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3d86f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d234464889)) (.fork (leaf 0xf61dc39863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15629451883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a625c49883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12222408809)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1776e75cc)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x10c16f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4e899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x10d18f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x5602c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61ec35863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4b857)) (.fork (leaf 0x18628c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2bc5582f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a23344684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x172ede2a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45582b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e470881)) (.fork (leaf 0x1822c457891) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744681d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be3646b8c7)) (.fork (leaf 0x2022043f841) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x112a23)) (.fork (leaf 0x17e2c4578a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2d452895) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19231c62889)) (.fork (leaf 0xee1d439833) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2cc51833) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b435865) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2844f88f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ea1d439865) (leaf 0x120890))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722a453889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15a29416825)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16bed029c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd219431825) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846c8d1)) (.fork (leaf 0x1722644b889) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0x121812))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22c454889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43282d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1558fa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c32849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744d81d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea35469855)) (.fork (leaf 0x104a07) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc29833) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e821) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16625449883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x176ee65ca)) (leaf 0x1722d44c839)) (.fork (leaf 0x390360680ca18822024) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x123896))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x87)) (.fork (leaf 0x10e1b1) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b9)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c63857)) (.fork (leaf 0x14624c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e2ac5382f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2644b893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee15c1b817)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x150870)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219422825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x122894))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc70881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a432849) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422744a81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f879) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b63346588b)) (.fork (leaf 0xf61cc31833) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xda1341680d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x124898))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1131c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844f899) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21b435865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2844f897) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1922a444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1de2fc5788f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439855) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023c4748b1)) (.fork (leaf 0x15229c52889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14f8ee)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca19431825) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b22644a889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234466851)) (.fork (leaf 0xfe1dc39837) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0xda1942682d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e25c4781f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15687c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21c434865) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c71867)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1cc31833) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c629451883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a62cc49883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x15222414809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1528f4)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62744d81b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021c437869) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1822844f89d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c6585b)) (.fork (leaf 0x11318f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x5d03a)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15224444809) (leaf 0x12789e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1de2bc5582f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3346288d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x173ee02a0)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1d432825) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x106a0b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x13e2444788b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18ff1862e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3646b897)) (.fork (leaf 0x2022043c841) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61cc31833) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1548f8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239452865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ba35469895)) (.fork (leaf 0x1f61ec3983b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15a2944682d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b232463889)) (.fork (leaf 0xf61d439863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844e891) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16228448889) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x202304588a1)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623c45883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1d432855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63d479873)) (.fork (leaf 0x1622a452889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1141df)) (.fork (leaf 0x114197) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14e8ec)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xda1a432863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1422644b889) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21dc39857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x19631461883)) (.fork (leaf 0xe21b43284d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1be27c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15587a)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21a433865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea39462865)) (.fork (leaf 0x17a2844e89b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12589a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b232462889)) (.fork (leaf 0xea1cc31833) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e821) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x340580a012223846010) (leaf 0x12c828))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434859) (leaf 0x123816))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62ec578ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa33462845)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11a804))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b7)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c63897)) (.fork (leaf 0x18622c41803) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da344668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1706d929e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1a432825) (leaf 0xda19426845))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc2b837) (leaf 0x122814))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21e434865) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ba2844e895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043f87d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc5588f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61cc31853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x153876)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce1a433827) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0x124818))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10d1c7)) (.fork (leaf 0x1021c434831) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1822844f899) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x118a2f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19226444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63cc758db)) (.fork (leaf 0x15e29c4782f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1422741081d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f86e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xca18c22825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39857) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x185703604)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a432829) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2744d88d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d236464889)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16629451883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16626c49883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 54 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x152874)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d81b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021c43786d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227c4e891) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b634c6589b)) (.fork (leaf 0x11218f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x5a034)) (.fork (leaf 0x16e2d459893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63857)) (.fork (leaf 0x13224444809) (leaf 0x12781e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1da374668c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc658523e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1736df2a0)) (leaf 0x1722dc5a839)) (.fork (leaf 0xea19422825) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62b45588b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19a2b44680d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457831) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18c7112ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0x10c169) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e81d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2022043c861) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622bc5388f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xe618c29833) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xba1540e815)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x154878)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce1bc33847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239462865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a232463889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744c821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a224446889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045c8b1)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15623445883) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21d432855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x111197) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16c6d129c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xda19431845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22644b889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc33857) (leaf 0x121892))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1d22e454889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1c631461883)) (.fork (leaf 0xe21b42682d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e26c4781f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x1822f45a89d)) (.fork (leaf 0xd219c32829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2744d895) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439833) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x18620c21803)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1776e72a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10e1c5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x4f01e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bb)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3646b857)) (.fork (leaf 0x18624c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2bc5588f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11f80e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e2644b893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1508f0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xea1b432845) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0xee19c2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646a859)) (.fork (leaf 0x15a2744680d) (leaf 0x129822))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023e478881)) (.fork (leaf 0x1622bc54831) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a432829) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2844e88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043f861) (leaf 0x12681c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5582f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61ec39863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ce19c31827) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x17627c4d81b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3986b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622b44682d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1181c7)) (.fork (leaf 0xf61dc3a873) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e899) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21b43582d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14227c4b81f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x11e23445883) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f63cc7587b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x120810))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622a453889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16e27c4b817) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xda19416825)) (.fork (leaf 0x17e2dc59837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16f6d729e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea1b434865) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1722844c889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2b45588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744888d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1568fc)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a432849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744d81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc558a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1662ac51883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17a6ed2a4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc34867) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4d893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3983b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021c437851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f636c6989b)) (.fork (leaf 0x12223c46889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6704e)) (.fork (leaf 0x16e2d459833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63897)) (.fork (leaf 0x19224444809) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc5382f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3346284d)) (.fork (leaf 0xf21d439865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x151872)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d62bc558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b3)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b857)) (.fork (leaf 0x12622c41803) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2c45788f) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61cc29833) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea354698c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1da2b45282d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xf61d439853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a228448889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f81f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15623c45883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d432855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a452889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1181df)) (.fork (leaf 0x117197) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2c6ca419f8126377204ecdf11bde067c6ef809d1bc1067e04f8daf01de03dc073c0931bb5027e073819f01b235ec04f80db1ac9067e6c880d91aea35b206cc09f1ac2357c05b80a98006351a04fc00301aa3532001c0d9033e06840548003033a027a0d0c0a71a31067e0c88d28833b2e9c673806119d1001e75080071d45066e76d80051db9066677488dd1dd505667d081591f45065e8008acf2005006600c8bb2832b4134044904e81bb4154004905681b703546a880dd0322028c69640d581b6065405380d4832b064469540939ba2024c5d6872f1ba505065d98141032704cc58b41919a46026c692418f9b02360c36086bb00e106365d98b2b0f5a2c7a0c5c29d059e09f20c3cab318d62aea0bfcbaf020a01bc02b813082fb2ecc5a48a1b162d05e63a28ba882e7016c17b4171888a111c037416f9212244c038416d929a2ec20b5c153027105862238153084901860308bae828f1b0c3628bbe826724dc099401f926a233c4de401b8c4624dc4de4019a05640b40a38b2f1761005e00f80170032006c0b0811682d3287c50e806c82cf0bec5d741659c16388208bc117174d05865d383d3175d021680a8085202d055e7b883811ee504ee08c8ba6804721ac064401b8032006c0ab801f0046005c03980c902c221ac5d7812d02620bec573809b01822ecc3788b4b028604ec52e409b81362e9a0b1cf431eb105865ef8ba681073eb40418fae82bf40dc0af4087810e41020afc087207d05661ea8bae82af2f845d3414d8f161e3c5df41499fca11247f34147a05613fc8164087a076021c81e414582162c5a0a1cb4b0de220120a0c7c50f8601b209fc711157904f64078c75100d04ee3e2810a8273109460a8426826f08b45d6413584522eb2099c93500d904c65d7812d18320bea096c2ff175d04ae1198bac824b1084214802d088a01ba091cb2d1631048603b86d70e2a1b4a08fc37f06f601ba08dcb6b164e2b545c5411397662c9459e810d97662c7c6458b1a8217288c512806c82131bb451286d2820f047408f806e820b0c0c184806e8207417483640bd817a3aea080c0bd1d7103fe05e8eb681fb02f475a40f9817a3aca048c0911b9d03de0488dcc81eb02446e540f381223722078c0911b8d02860508dc081df02846df40ed814236f2075c0a11b7503a60508db8814b02946d140e7814a3682072c0a51b3d038e0528d9c81c302946cd40df8016364a06ec0af1a79036e0578d3a81b302bc69c40d7815e34da06ac0471a3502a60548d0a81a702a46844003800633f205ac00319f5027e67680b5013e337a068c0b519b5033e5d38099019b0f4c08740c982262e9a062cecd1d9e03061538bae817b3abc0008eb0817736943708da6803b2e9c087801d022902ae5138a2900d9029e6898d150bc62eaa052cd9700ee3662050cdb50de636da04ecda517f2369a049cdd11ba6061c3898ba88123370c03e8dc4811718ac0668bac8093360c6c08bf31aad002e0058d7d1ad9002e05d8049015e34fc0518d31015634840548d110126024404e80a1014a022c005906b20d23282005c00b195d022e0458cbc814b029466340a18142335204ec09d19c902460488cf48127029c6814049815e028c02380a90006354c6aa8d411a8634f46968d2f1a4634746858cfd017a027c0498cdd19be33646668049199502f66768ce702022e9a05dc0af0146011c6b38d691aae02dc6a78d3d1a5e346c6898bdd1a2902de6ab8d4117d6350a05ac0b5199201cc66540b581263332057cd3300f634d2051c0470156347a023c0af016a028c04f809319de33c46748cdd19be33646668047199502d60018cfe815f02a468640ab8156000c0538d00815702a4687400399ee000c67c40a99a0a01d468340a78122028c6794091813a0244671409d8142027466940a1814a028466240a5814a029c8349067193d029e0058cac814b022c65d40a38122027c6704091813a0244668409d8142027466140a18142028c83390651939028e0058caa8143022c65c409f8122024c6674091813a0244660409d813a027c83290631935027e0058ca8813b022c65b4093812232fc049809d20c2417c64b409d80163292049c08b19650246048809320c6418464c40938016329a048ccb501172e8c658400b973e328a004c0091876002a044c0091872002a043c009186e002a042c009186a002a041c0091852002a003c009181e002a002c005179e001a03ec005179a001a03dc0051796001a001c0051792001a000c001178e000a03bc001178a000a03ac0011786000a039c0011782000a038cba517422eea037cba3173e2ee2036cba1174a2eda035cb9f17462ed2034c8c1000d019e45f800680cb222400140638e0e001a02ec6fb000d0156302800680a7180c003404f8b7e001a026c5bb000d012e2d98006809315e400140478aee000a021c0070aea0012020c0070ae6001201ec0070ae2001201dc0030ad2000201cc0030aca000201bc0030ac60002019c0030ac20002018c0030abe0002017c173000900b60b8800480570524000402982860002013c141000100960548004804701b4002402180d6001200fc069000900760328004803700ac0004019804e000200bc025000100560028023000d004e0028021000d0046002801f000d003e002801d000d00360028019000d) (ReplayFast.packedGroup 6 0x2a63d78baa801702ec07b80d11be60554054800a81a303440054155834a377a081cfb914423eea05dcda51b4e040c05d8baa820705545d440a7814e166408141ed83da07ec5d842199f2e27a47ca4217a0960372054c0a9013d08565d98b4b14360432109c185092e11ca108c1b11bc108365a58a1b1645019e0338a6482d30eac1cf400996e20022090c06d02d21bbc090403f80b600fa105cb73142a2c8a01fc03f006908266228666840f17840b6413f959a04fa034c8fb00d223e2102c5990b2a00d40c1c1831751076e036809d0dc6076a033c06714b900be017806e83cf0c3403741d78f1201c205acfed1fde05247ea8fd880933d447b28f788007000c02480b482372ea40bb811a834b38140eb8e0682372ea4037811b008a06920edc0ab03cd071e5d3809901c902960ed81c680970294378804a840738bc71b41fd83d207ac03541fb9d7a0a4475f41ed9d7a228c75f404b80961e0a0f1c1e3174d079e03686d50395078e12d80e483c33da47be41db98b605e2004cae3001104d640b8070809f095c5d3404d8b2223ec026804f188a19aa031cbad026a2ff406c405d80c6017440640b788fa02da0d7cb3b09fe2ec2026c04f009a199a09ec09b027906965d481a917ee06ba0cec58b014106060c0806a82eb05d40a5419b87e206920ccc28503b5046e0e781d300dd02264ea8089109a046a0cbcfc71fb506567e38fd681fb3ef47cc80fc83233dd47c340fb9e9a3d8207ccf251e75001e0038f0e81e33bec78740ef9df63c5206fc0df01f103ae72e8e728127024c7234085810a3882074cde51bf901e603c8df681a737946fb40c5818a066c79340c5800e06647884007818a034c07580071d8903160628efc81a703a406981ed1d1503a607481e71ce903a605c81e31cbd02e604981e11c91024e049819d1c69024e04281971c45021603f80f11c1901fe03c80e91bf101e604280931bcd01d603a80b900fe07ac03c40e18f2e077407d4003800603ba05ac0031ae202d40ca8d88810b000c07081911ae50066042801883f33f847f941f79fc63fc20facfc31fa107ce7b68f8083e33c7479940f581ea3c1a05ece7f017907be7298e688017002c70c40f78016385a077cd7101c1000e07780031a9103be6a28d5c81bb411406e40e7a08a412204fc09f1c01034604f8dfe8017027c0058e02815303446f4409f83de039c07b80ef0152027c6d841ef81a237b20d0c0d11bd5037682380dc810f40e40434019a04e00620c5d023034102167ff808482b33fec0c541019f3e040207fcf9d01fd020e7cd808302b23e9a041c0831f65066e7868199818a3be207acecb01e903ce76480f281db3b1c07640f99d8603aa062c00701f2066476080c51da106660cd8ede81f3066477640bd9d2202f2071ce8f01c5035e74680d681bf3a24069400783da03e40038e8701be3a5a003c0071d4907b673881e79cb6078e72281e19c62067670f81979c1203c66fa80e98126378a070cd870169024e0ca809301e203a46d48d8501c1024e0498dd4832b35bc0c8cd451ab1029e66c80a68207335c05340dd820603740ca905281bb037482d4103820606440ca90508323037482c4085810a404c0cb9008810b021480e418b831640440cb90068317021480d4101820205647d5410181063eda07fc0ff02b23ea207fc0831f6903f607e81591f4903f60418fb081eb03d407e80c51db103f60cd8ee681eb066477a40f381e603d40628ed681eb066c77240f383323bca076c0ed01e6031476a40f383363b8a076c1991de103ae07580ed018a3b4a076c19b1dc103ae0cc8eee817b02f407580df1d3d03ae0038eac81c7040407180df1d39038e0038eaa81af03fc06b80df1d35035e0038ea881a703f406980df1d31034e0038ea681a3034407a80a91b5a03b2068c0931bb102d605a80f301d6038c6d540b58126375a053c0d70322029c06980b501a20672000c001031505ae223816a821301dc08441df86e2306c1b940ad80f602b20edc00104f9052e03b814a83b30d2c5d841d586a22ec20e8c07500f100d60398034800b001415d41af835e2ea20d4c1a9175106ae0d58ba8835b06b45d441cb80ee1b4a0e4c2f9175d071e3a38ba8838b02245c541c386022eba0e0c2f7175d06fe58d8bb2837b2c7c5d9400980122e4a0ddcb17176506e65908bb2836f2c745d9411196322eca087c111174d03960878ba681b308bc5d640a981ca03646c580491b1a2e9c6b68d711ab602a46a0808b1a85036606c8d6c836b2eb44198c69106d069e0d38ba883670b3c16a806a836338143c88e06834b0fcc0354115822a2e9a0d1cadf15723204558419d833a33aa06cc0d91ae9006600c90308343006481740a7814e345a0c8c1911a4d067e8058ae1201905ee78f830b1e41046672b881b1cb103ee3cf81e500e2001403740df9d2a02bc74940db9cca395c6058e5881ab12745d740b7893605ec23940af90ca2eb41308ba6814b1bc43bd40a385fa2eba050c0730b050276393871f00d902465d380c917c20462023cf1f06263c82005c09d033e0244050809f1b66029406d80d50016011c05180af1b26365405b80df1a86360c31f8d1481bf346c69780df1a82360469180fb174d037e69e8d2b1a7635446b18d6d1af1035606a8d4b01be01246af40db81be012406d8d631af6)) (q (ReplayFast.packedGroup 6 0x1840e0410d97661eb45a5810c836b2b7c50d81b4807f06cc01f41d99762247c0ec41cb8266082a08ec47d0395036e71b8e5101b500965d3808f004a045a056c37f011e047405641ab83562ea2096cbaf0392307c0964111976604cc5b98110828b05140d88ba881cb026c072419f97661f040cf417d97662dcc495817c83cf11f410941798b2a05e20dbc31303cd00b60168420807f00fc035412f965a050a046cba7011a04ba0a1c1b719260442097c12f00dd025e04b81191755024e5d580930232025a02aca1b00b9012e378804b100a0154406405d96961bc40a1821b0096015602a805c81bb02bc10e806280cf217439181ec80bb2994033805d00e1021e04380dc83db210411f407d80fa05ba0edcd83028e360207ec09b028503c6378806681df2eb43da884101f9035e0f680d681cf000c06940e19dee03bc1218f0b01e102f60708e04814f02f40534087810e039a028c0511ea9027e04f824082bb38440ae403598e600d2036c06d03b500264348008808b01145d440398f5200e2094c8d5045d02365d381290119092642e87a71079091e47f8c8111ed091637787a9101106ae0d68bd10355090e7958242838b2da4564884f038908f66c1812f1b0108962148bf7084501f603e8046841b11542144127824e2ef2071ce7b01c5062e707815c81c3038470341659e52090a002c3030009057e0b28e3881ef03dc1214025804a0dca03dce051c0e051403d815e81af39dc06b4123976601b40914009969e00220bdc45508ae01ba07ccb2d0419001e00380c501f205ec77b418996e6048a0b6c8d3157900e638f86eb007103460ac80d081ef3c2c5d78f011e2603da0afc7970f3e01c201ac7b70f7605b200bc0170069022e0c5815e80ff0624045807e842f0624045821681f3089407c4163844a058a003c08b0312001a049c08b0312024a05cc08b031202e203cc08b00f1000e045800282cb06240b2400b8312002c7148e40810f08f4043415f847a057a121c2251e7d09060c48e2682bb06247124051844a3d0201ac051006904d640a8134811b0234087414b82ba052a11fcb7b0c5220f2062c189044a022c78580c481a308f400c80d08347286c0d1423da0662d5481a41899c3602a470e41819e3e242479040eb83aa3f7206fc1890301025e07580de80eb025c18d807484730dcc5f28374846b2eb412b80cb00c508ce119808b9a82350c0458ba68467000c6b642318b1623544eb88fe824b01bc1468124845f189c0ce41df86fe023c0ef41e5813206a61b58c2106d9020e0d481ba8093012404141d983b22ec20e5c1510841035e0e580d681bf072c06f40e38396038a05ec1cb0179001e0e58006818b072c06241b9969607d20d4cc730371011602281e5035102ae64a89d7003602ac4de422d863a248c5d84203826601dc05841239766247c09141e3974e017c0f14039943200e206dce6501b6046410141c3974e017c04840479e3e3c8402381e6805b00b421440a3975e070c5eb80a284572afc56c8abc80db1edc3dd806c82df3c7c0b78f208157189c055404f809e018a106c7ad041904065d98101037508a60d781bc83973a1406a8e82813f072c04f82271bf5027e04f8e12844f38147038c051be5089679b8f35063a248c5d8421d90ba08745d6422391a6283456f8ac5157900fe0c4803e843b032c5d3420b96961eb4595820a80c301845d341f58de22b7c52e4101863a247c5d840ed820207d206bc0d701d9072e04f8e14834b08747e740f381e63c120ccc0f31e0504c60458ba681ab21445d5403782620352018c0370062236c103413f95be286c09f4183976602a40cf40b1836601ac0cd8198807f02c401f403b90822eb4428884b030604da019c03b006500061f88317050a0002074c0bb01d104ee5a481b8822f2e9c08b8bed021d0486566806881ff3e3407f40398db2072a019c03900661ea409040858186031c035407f80fe02140b281a51be504565d3811517ae04ea10fcf790107087c7c48082825304a45d341d78f1a075a0c8cd831b0204a45d340f5832203d210cc80b18be20220d7c1af1755081e56f809d156107b672181191c9639820eccb2d040d036e73380db1c86392a0ccc29d062e06620e8c0c303a106a65d4823b0351074604a81d083ab08747e6416797620a345d881d517b6076206ac167025a03540608a5c83bb2b7c0dac8d3027d0686057880c833f2d2c0dd4169974e04740478114817f0c5405f83c902d105167028e0703ba0794037410397662d2c0a240fd975a18a45bc81b481eb040c10c80fc8107086404140bb8176068206fc1ed01bd03b60f680ec81e707b407940a783da03d204fc0bb013d001e05380bb03da001a049c0bb014e024a05cc0bb014e02e2062c0a7017607b40628f3a80f3029c05d8078810b02ec053808480ff02ec053807e800702ec05380028033067c00c4159833e05620fac10303e903fe10c80fe820308647c98100843f040c7df421d82063f020e2c9e70389069e4518291176100860d38021035905b65d8806d043a225c0b640c9974e0f4c08a80c9012a016c035421d924a249c036420793a6081a10dcb4b0de22032024cbb11e92055c0244217814e02ec03f81b102c907ee5d6823b030a04aa0aac8d5139e26f207bcf291e5605ec77b80f081a3021c0c5815f042d) (ReplayFast.packedGroup 6 0x7406180c7010a066c101814b0b1604a40e98061011900765d98a1b175a11f45b983d304ae018c06c81c7046e0184094801c808f01a423e8bad1766000c5d38b7304ae04c43138623009a034406c8237008e00760ae85310a5a026412b8115019e0f4c00e8adf08d20f4c5d987ad007a2d2c378810301820404532820306e601fc10581d0808f011c5d9403593ae2ecc5d885e1123e2cb40aa8035028501260018bad17662dcc5d382350a7e00c40d18a1b0e3e04cc07440479762076444b81228007000c0078bb2808307345d9400f975202242ca884b0f5a275c46980950e22176c02980470cc62cfc5a380ac8007000c5d7400b97662d2c0418935021a2e9c3d683f303360214039808703c6050404d81090fa60912001c069175a2ecc3d68f5d1cde3bdc6ab80bb16e6234c0a28041036a2b7c5a580f9042a286c6f0808317623d2459280e7126a24dc0ab809f013a02e411580e3174e35b40018ba707a62ecc50d8b731696020c07c8bb1000203043d68215035e04045d6805f0086009424d805f02f2072403582d508d605440ba811d0406056c0d381b70461000e6f980d30006035c77f805103c20034025886903b601247c280079f8a3f545d881571eba39bc6ab80bb1bc2039c04f80b901c63bdc7a48df301a6000c06b805103c203fc72181190016029c0cc816303e603b477f8f0b001e3d447b28e2d000d01265d6853f01b900365d881571eba3d247378ef71c8602ec08c800b014e3784073809f0172038c0cc816303e63f1407683d317661eb4080847d175a05241f381e70356077c0928f851c5a003411e80ff018a025c07d80e101ea0124045404197661eb45958039142a0104313811080d32ecc5b980311696068c50d871f0266020a027cbb3123e2cb450d81be801f3c2c789800e809b2eb4098804e8083275c5d98b7311a605145628a1502e201340208b3f168e162c393806903a62e9c0a780a1045604d40a383d300c21dd43b8813d022d01065d987ad165600e4088403d97662cac0b6401395be012a007c1650082355c01e8165002601ea001cd57001e000c0af8d831b02064435d80bc812b2ea42ca81210129024e11187270395014e2ed881700a5021e3b480fd03c501fe0bd8453089a049a03ec2970371010e5d3825b0186010a00cc0c7019d001e7e280eb03f237cc10f8fc91fb202d403f80191fca3f9c0438a8108aa01f403d8159000e024a055c91f0155034631380d081173f240cb808b00fd0346311810a819b015c1848036815b1ae40a6407f9fda01fa049c0fb01ea024a007c0bb001d00465d78bb31436034407b80ad0f5a2d2c08081bd035e019c5d6816700220332056c0f31766286c06880f711a61eb45a58101037a06bc0b38067175a08ec0bb80ad17660344469813e815b046c03c80ac821f206c0d040d196e62eca03fc07f01a103de59687ad1696062a079cbb314362dcc0ee8ba8819b2e9c059810702e5011e5d4884b008d02965d9892b16e6286c0874095959a0292049c1951fd5022e0d28fde80ff07540fb400b801607ba00cd01f003101f680f808a806700cc5d94047823e2ea200ac5910029010e04a80cc807b390c07b816500fe024c01e807c802b1b040e94013802a004c02340418082010c0b7407d832201f203fc16501ee060403f40519dfe014203fc18f01250146079805080f32b3c23e8186800737cc001807900fd062e48f8b2281b702e471780da82e72e9c12d81c280a7198c029821881b32eb40958c0101b1011e0238bae801f039c0078de082bb0a9428b83d303c9000e6f9800280a301447858f12803b2e9c04c801c819f2e9c02d80ce81d32d2c041407f82be084403f40e781d2062c0ae822701a501ae5d781b302e601aa066c05f0199000e0018dfb02ba003c6f080e680a33cbc02840f381e63c620ccc1990351027e04f8e3c8017027c005407f80fe38e2074c23301d102ee11980ba80672dcc01941b1925606c205fc2d1017d03e648f80f8837324ac0dc408381062eca002c297000905b6507810c8007000c05d40b99c8604640b64031943600c204bc0b9012d037e23e80df08e505e60bc8bae82cf2ec41bd816680ab2b7c02a41d781820daa07ccb7301f102fe29f80be83a7082433541cf95ae2afc55e41b596e606d20e6c133020506e6116891f037208e20d8c22d123e0dcc1bf8bb0801f37cc0d8800e831306245d9416187ce05820c9c9d7003500ce5a587ad143600cc0c941c580ce2eaa0dcc37b176106a60f88f0b1e2d05e602f849b0381034e11980d2801f37ec0c54005802a003c00241218b2a04820b6ce4f1cc9047e5668178800b047c1448004829f2b140b6413b853a06a202cc05903a60732087c13b17650236046810e8297053c0a540a191b602820d6c15300dd030606082a503710636146820c8147004c00a8baf0582041414c8497014502965d4871103ae029209bc0af10ba04da0b5c16b005d04ee5a4813b18e606ea0b8cbb3142a0632017c06f02e200ba0d5c47d02d502b65d48153039e06aa03fc21700fe2ea2033c7a700cd020604080ac81cb02bc0724145964e071209dc13b17650036007800d0289008621380210359050e0a18bb281a33fa480f80d0805f0a341124021804200ba105c33b067e10a20f3c3e70a7e0b440f34125837a06340d7812483db))) (q (q (ReplayFast.packedGroup 5 0x292001cbab000a0054001803d051e003423d8bb30f5a1bc45a58baf174e0f4c1608a1b16e61c4401980c1010608a43138589001e0284030803703820414230802c800b2ea400a8003007a0a3c006847b17661eb45a58baf174e0f4c1608a1b16e6001408080a303be05840bf40058006003401e847b17661eb43788b4b002a2ebc5d383d30582286c5b98adf018229940418229001e0334002401597562ecc5d88b4b0f5a013a009cbb316e61c7c3938040800b0a3c0bd8005035a107a007c08f036100365d58bb316962dcc50d87ad037624dc49a88d3040d002e50d8bb28007000c5d7400780322e9a001c0071756000c0548bb31696013a004cbb30312234c0554007975601a40018007015205f2003cbb317622eac5d38007001203ba003cbb31756001c00740098002000c60381e903d602140094007801a2ecc5d5800901de00f45a58ba71762275c7c2800301522dcc4698067028a06d450d801b1ada044c0418935013a073c0058bb31436073c00180a91ada2eac0a2804300aa21a40ed80068017002c24d805510d2076c003400b97662d2c5b98bab1436020c49a809d000602a411481010de22b7c53280c1036a03bc0c2847d007a0f4c0008015001608841078469031a007c1e9805b002e009400e806e803f080c0f6812880172ecc5b988d314362d2c5d58083126a02740e780030152044c10a814501de0f4c4eb800b01be0154015819b015e21a404280c900e6016c102803b028e010407286630faa091200ec1530041005623e89d705aa11ac0d98203031a009c08e858b025204e40d3806108ae091c012812d062601ba006cbb1175600f41f381ab092e2ecc077818516962e9c1e980011e92000c0548ef71aae02ec5b98067036a286c7378d6d1bc2040411480e703be027c06d802f01c638b471b80d71dfe014400a800d1be6096c02180590052021405881b3002d00567ae815703c1004e06780b0801300240528baa80132ecc5d580090c522de442082490e3a1c84099801e80130f240048bb100060c545d98a1b040207fc0eb4009976200d45d6800117662d2c29f83c913ae0b445d5800301522dcc4698adf001e286c0fa80f1030a044c0c18ba700ca24dc4d989a301960274004822b0016004c057813701aa011c5d58145003a00540a3807103a6162c03640478192024403b8061033a0102005c0b70086002a01acbad17662eac0f38ba702ba003a001c00300ce2eaa00fcaa9033d000e5d580a500062eba00ec5db0d7619a2001c003176606d45d44003800601245d38069008e2eb45d98b73006a00044eb801f030a02641e9825711a6064c4de809d00fa) (ReplayFast.packedGroup 3 0x2cc00581b5175208ec00081a300621ca438f81330256020c0fe8b550275000612b807500020012008cbaf11a6003c5d380171766004c5d987ad002e2e9c007801101f2286c5a581010452059c00c8068802706d450d8ba900f201a43d68b4b143608a407c810102ce2ea411d80110de22b7c1e980b3000206140418015126e004c02e80af026e11a4010815302a2041c064401987a62d2c50d810103be06d45d4822911a601e43788adf01660f9c0c281ab02d6011408380570046275c00d80130f05005e0078bb30072024a00ac081021e05a2007cb73176500365d9891f025d001605981fb03d200fa001c0031756)) (q (ReplayFast.packedGroup 1 0x2eb2000cbb316e61eb4000800d176100060008baf017e01a2000c00117622ecc3d68008800302940e28baf00222e9c12b800f000e2ecc1e9809904ae) (ReplayFast.packedGroup 0 0x2eac001800100ce))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88008006000008080006000000000040020008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88008006000008080006000000000040020008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88008006000008080006000000000040020008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 101, 114, 157, 158, 175, 183, 205, 206, 219, 231, 235] 0x88008006000008080006000000000040020008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
