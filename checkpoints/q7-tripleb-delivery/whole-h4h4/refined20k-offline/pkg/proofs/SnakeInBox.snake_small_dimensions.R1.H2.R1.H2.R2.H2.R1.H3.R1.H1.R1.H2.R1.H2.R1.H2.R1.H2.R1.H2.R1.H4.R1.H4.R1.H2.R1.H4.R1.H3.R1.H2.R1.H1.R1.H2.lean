import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c638c3)) (.fork (leaf 0xb215c2a819) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x14620c11803)) (.fork (leaf 0x19e27c4788b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11e88c)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1c61cc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021e43b875) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdedb624c)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1742a84d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de39c53867)) (.fork (leaf 0xf21d439865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd159b244)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ce19c23827) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb155b2b4)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14622c41803) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1298a2)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3344684d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120890)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ca19422825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac568ab)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x114a27)) (.fork (leaf 0x1021f43d85d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe3dc024e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021842e851) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1942a845)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc39857) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd85a9248)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb956b236)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x87)) (.fork (leaf 0x15626c45883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf05d9256)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d232462889)) (.fork (leaf 0x1b21e42c857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xda1341680d)) (.fork (leaf 0x11518f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1141df)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f88e)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ca19431825) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ba3544e895)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe0dba372)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xbe16c2b84f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd4da2246)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xb5563234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15226444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xecdd2254)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be344678c7)) (.fork (leaf 0xc21742d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2644a893) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3a472865)) (.fork (leaf 0xf61cc29833) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcd593242)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ce1a433863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee39c6b8c7)) (leaf 0x14227c4781f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe65c5388)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c234466891)) (.fork (leaf 0xd619431843) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762744d88b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdbdb035e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21b43282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11d80a)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2744888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf45e1258)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0x1b21842c857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x15222414809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc3d802fe)) (leaf 0x1ce2dc53827)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b635c69893)) (.fork (leaf 0xda19431845) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3344e88d)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdfdb836e)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xc217c2d81f) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd2d9e33a)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d21a433865) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x10ea1b)) (.fork (leaf 0x18628c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xeadce252)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x4207c0e81b)) (.fork (leaf 0x1a625c49883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61dc39863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be3646b857)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba354668c5)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233c48851)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xa213c2684b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12581a)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbc5712e0)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5b036)) (.fork (leaf 0x15a2744688b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf25dd256)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da374688cd)) (.fork (leaf 0x1b617c2e85b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a224447889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021c43786d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758730c)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd219422825) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2ec4e89b)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14585a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xbe15c2781f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644b889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1d432855) (leaf 0x141852))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd65a5348)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x102169) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11b806)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e470881)) (.fork (leaf 0x13623445883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xee5d53a8)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1742d84d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcf597242)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c728e3)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2022043f861) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233448851)) (.fork (leaf 0xe61ac33863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc33857) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c237c6789f)) (.fork (leaf 0xda1942682d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc05792f0)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744680d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12d82a)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc21642b849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f23c)) (leaf 0x1ce2dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635469853)) (.fork (leaf 0xd219431845) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc4087f)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021e43a869) (leaf 0x146685508))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdf5b736c)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1742a81d) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2644b893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d439835) (leaf 0x140850))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd1d9c336)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646a859)) (.fork (leaf 0xd219c32849) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb255d2b8)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14624c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe9dcc252)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x16625449883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61d439863) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xca58d240)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2ec5b8b3)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021f43685d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234467891)) (.fork (leaf 0x1021842c851) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde19c27847)) (.fork (leaf 0x13e2744d88b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0xf21dc33857) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd95ab248)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba56d236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5602c)) (.fork (leaf 0x15a2444688b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xf15db256)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d234464889)) (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14224447889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023846f8d9)) (.fork (leaf 0x10116f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc6d8623e)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ca1b434865) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee35c5b897)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf61cc3585b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12789e)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xbe16c2781f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e27c4b817) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd5da4246)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x139842))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb6565234)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f470881)) (.fork (leaf 0x1922a444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xeddd4254)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1742d855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744a893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da39462865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xce595242)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1a433847) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043f87d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe6dc638a)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466891)) (.fork (leaf 0xe619431843) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc39857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbf57723a)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf55e3258)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1b21642b849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x11218f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde19c2782f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4d82302)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1111d3)) (.fork (leaf 0xca18c22825) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1be33c4f88f)) (leaf 0x13a26c4a88d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe05b9370)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xc217c2b81f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x720dc1a833)) (.fork (leaf 0x16e27c4b893) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x123896)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb4561234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15224444809) (leaf 0x149862))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12a824)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xc21742d855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121812)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee35c69857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be35c678c7)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344668c9)) (.fork (leaf 0xce19431823) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdb5af24a)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbd5732e4)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x6a054)) (.fork (leaf 0x19a2b44688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12c8a8)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3446684d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224446889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c437831) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc8589310)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1b432845) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f89b)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x102a03) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe35bf24e)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x1be17c2b81f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba15426845)) (.fork (leaf 0x1b22644a889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ea1d432835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x124898)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61b435863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb8569236)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x85)) (.fork (leaf 0x13623c45883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x12b826)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3446784f)) (.fork (leaf 0xc21742a84d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x15a29416825)) (.fork (leaf 0x16a2744c895) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x122894)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce19c31827) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de3ac738e3)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2022043c871) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe7dc838e)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619c31823) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xf61cc35863)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc157b2f4)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11620c05803)) (.fork (leaf 0x13e2444788b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf75e725a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b21642b855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x18620c21803)) (.fork (leaf 0x19e27c4780f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469893)) (.fork (leaf 0xda1a432863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f44087d)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43b869) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdf5b724c)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c6384f)) (.fork (leaf 0xba1542681d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2744a815) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd1d9c244)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235464859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x112a23)) (.fork (leaf 0x18622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe95cb252)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1b617c2d81b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xbe15c0f817)) (.fork (leaf 0x12e25449883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc9d8c240)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1722dc5a8b3)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021f43a85d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c64851)) (.fork (leaf 0x1021842e821) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x13e2744d893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf21dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd8daa248)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ec35863) (leaf 0x13a844))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb9d6c236)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x4f01e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf0dda256)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 18 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b234464889)) (.fork (leaf 0x1b21642b819) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x116a2b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc658523e)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa34c62855)) (.fork (leaf 0xda1a432845) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17e2dc4f897)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12781e)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xbe16c2b81f) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xd55a3246)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d21a432849) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb5d64234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19226444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xed5d3254)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 17 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c6388f)) (.fork (leaf 0xba16c2a84d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf616c1d81b)) (.fork (leaf 0x1aa2644a893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239462865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcdd94242)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1bc34867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c6a8d3)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe6dc6250)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234466851)) (.fork (leaf 0xd619431823) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21b42682d) (leaf 0x13b846))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11d88a)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44888d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf4de2258)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0xf21642b849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x19222424809)) (.fork (leaf 0x10d18f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc4581300)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ca1b432863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3345688d)) (leaf 0x1422744d895))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe05b924c)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be33c4784f)) (.fork (leaf 0xc217c2b84f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x123816)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1d21c434865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11a804)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13224444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a62cc49883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61dc39833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae34c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4b81f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1288a0)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe619c32863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e2744d81b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfe1dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12589a)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x125643484))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbcd722e2)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x6704e)) (.fork (leaf 0x19a2744688b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12c828)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3446688d)) (.fork (leaf 0x1b61742d84b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba1540e815)) (.fork (leaf 0x14224446889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021c437869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc7d8830e)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1d436865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba36c4e89b)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c66891)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x1422644a889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0xea1942a835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x124818)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb7d68236)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5)) (.fork (leaf 0x15623445883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xeedd63aa)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1742d81d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xda19416825)) (.fork (leaf 0x1aa25449815) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x122814)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce1a433827) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3ac728e3)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2022043f841) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe619c31843) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xee19c2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44680d) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12d8aa)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c63847)) (.fork (leaf 0xc21642b819) (leaf 0x12e82c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be36c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xc357f2fc)) (leaf 0x1ce2dc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1a432863) (leaf 0x110619430))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17a2b44e88d)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e434839) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdfdb824c)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de37c6788f)) (.fork (leaf 0xc217c2d84f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e27c4c897) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439865) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xd259d338)) (leaf 0x3603c0588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b23544c859)) (.fork (leaf 0xd219c32829) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb2d5e2ba)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x18624c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea5cd252)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 9 6 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1b616c2581b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xee15c1b817)) (.fork (leaf 0x1a625449883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61d439853) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcad8e240)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1a2334648c5)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021f42e83d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe45c1380)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e234467891)) (.fork (leaf 0x1021842c821) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee19c2b847)) (.fork (leaf 0x17627c4e89b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd9dac248)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbbd702de)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5702e)) (.fork (leaf 0x19a2444688b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf1ddc256)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da344668c5)) (.fork (leaf 0xf21642a849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xde13c1780f)) (.fork (leaf 0x16224447889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846f8d1)) (.fork (leaf 0x10616f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc758723e)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa3144a855)) (.fork (leaf 0xea1a432825) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x14227c4e89b)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe25bd24e)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe17c2b84f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf61cc1d833)) (.fork (leaf 0x1422644b889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d42a835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd5da4346)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb6d66234)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023f460881)) (.fork (leaf 0x11e23445883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee5d5254)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3446788f)) (.fork (leaf 0xba16c2a81d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2744a893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xced96242)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1bc34867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c6b8d3)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x2022043f879) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe75c7250)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e234466851)) (.fork (leaf 0xe619431823) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x20238440861)) (.fork (leaf 0x1b62744d81b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b43282d) (leaf 0x128649276))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbfd782ee)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744680d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf5de4258)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a232462889)) (.fork (leaf 0xf21642b819) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a2340e80d)) (.fork (leaf 0x11318f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11f80e)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ca19431845) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x17a2d44e895)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe0dba24c)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2781f) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd45a1246)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21a432829) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb4d62234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc778df)) (.fork (leaf 0x19224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xc21742d84d) (leaf 0x130830))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a2644a893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da39471865)) (.fork (leaf 0xf61cc31853) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121892)) (leaf 0x1622b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be35c63857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c678c7)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233464851)) (.fork (leaf 0xe61ac32863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb215c2a853)) (.fork (leaf 0x1b62744d893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d638c5586b)) (.fork (leaf 0xee1cc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1ac2682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbdd742e6)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x79072)) (.fork (leaf 0x15a2744888d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf3de0258)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0x1b61742d81b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xea1541a815)) (.fork (leaf 0x1a228448889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c436851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x120810)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1d432825) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c5b8a7)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe35bf37c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe17c2781f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda19426845)) (.fork (leaf 0x1722844c889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc39867) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xd7da8248)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc35863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb8d6a236)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7)) (.fork (leaf 0x15623c45883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12b8a6)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de37c678c7)) (.fork (leaf 0xc21742a81d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2744c895) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda13425845) (leaf 0xd0d9a244)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646a859)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x12622c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x129822)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xe61ac31823) (leaf 0x134838))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4758e5)) (.fork (leaf 0x106a0b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12681c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e80c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12620c09803)) (.fork (leaf 0x19e27c4888f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf7de825a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17862f08bca8d0b17845e446838bc22f1a33fc5e1178919f62f08bc28cd7002c5dd46618c162d9232fc60b16c519763058b608cb7182c5af46598bba2d0a2f2c5e51665195e2f28b308bdb17b459246138bda2c8a2eccb150c26176458346558c262c0a304c9e10c1118164f086048c9320144a14643815618ae22c810c8c5323ec4664627875216da312c5c10c72220c316462399e633d4185c807061627aa310ccd50002335a30fc77f0f021e0c3c285bd10e221d44fd461d839a279a0b3c9df02ca059a031c10d00c6044a30dc99b13ce017c4f546199336253230bc39107fa0bec1fa460396762cf404cc643013227b2057c655015e27a22f0cbbf0b862f022efcbdd17be05964f381650e1227a22edcbcd147a2f3a2ebcbf917f617560ce89e68ba72fac2e38bec87332eac5d48a3516fd040e0818b948017002c5d28b950ba2002c303860b174a0e645aa8b6516ee002c30585dd174a0e645d38b8b171a2dfc5b98b630c2e2d4a2e8cb6914622daa1cccb95169628945a6400b8c320e643058b670c0e2d643018b490bca2ce42ea85d30bae176c2ef85d1001639fc73e8ac88017002c56b45d18ba22b922efc5df15dd176e2ed8afc8baf175c58645d38ba62c722eac5e116550e6630586070bba17942f68b7b16fa2da45b58b6516aa2d5c5a58b4516662c9430d85d90baa2c145838b0115ea0e64579461b962a2c3c08246198c16181c2ee8b8f17222dfc30a8b7716ca2d5c30bcb431676287459e461596fe2da45168b6a8c27184c57885bf15e5184e2ea8af48c172d6c2e28b5c8c0f17743018b468bbb181c30585dd0bb2175458b8b1916222c145838b0115ea0d7c579460b8bda2c9a303c5e51669180e30185ed0bc22ca2301c5e5166d17b658f80031641179659685c1165d17862e985dd1635174e2eb85d31615175e2ed85d715f5176e2ef85db15d9177e2ef85e11cfa39ec56345e180162b522efc5d115c517762e985d91611174e2eb85d315f1175e2ed85d715d5176e2ed85dd1cf639e456245dd80162b4a2edc5d115c117662e985d515ed174e2eb85d315d1175e2eb85d91cf239dc56145d980162b422ebc5d115bd17562e98ae70baa175c73a8e73157d175e0058acc8bab174456d45d38ba6175473b8e75158117560058ace8ba72b742e8c9df15b1002e4ed8aca80130024542800a8b9f0024541800a8b9b0024540800a8b97002453f800a8b93002453b800a800f002452d800a800b001450580068b8f001450480068b8b001450380068007001450280068003000450180028b87000450080028b8300044ff80028b7f00044fe80028b7b27844ee89f68b77277c4ed89f48b7327744f089f28b6f276c4ef89f08b6b002c4ec80088b63002c4ea80088b5f274400545ad939e002a2d5c9cd0015169e4e2800a8b4b269400545a39232002a2d0c9170015167e48a800a8b0f205400345859022001a2c1c80f000d160640680068aeb202c00345719012001a2afc7e1000515663ef80028aab1f74001451f8fb6000a28ec7d70015146e38d80068a331c6400345038e2e001a27ac715000d12863898006893f1c44003449d8e1e001a24dc70d000d12663858006892f1bd400144958de6000a248c6f10005123e32f80068907196c00344818cb2001a23cc62b0005119e314800288cb189c00144638c4a000a230c6230005116e3108006889f187c003444b8c3a001a211c61b000d0f8e30c800687c3185400343d98c26001a1e7c5e100050f1e2ef80028777177400143b78bb6000a1ccc5d900050d7e2eb800286a7001c2ea8004869f001c2e980048687001c2e88004863f001c2e78004863b001c2e580048637000c2e480008633000c2e38000862f000c2e28000862b000c2e180008627000c2e080008623000c2df8000861f00242de800a861b00242dd800a85cb00242dc800a85c700242db800a85c300242da800a85bf16bc00442dd8b5a002216cc5ab00110b2e2d38008856f169400442938b460022142c5a100110a062cf8008849f161c004424d8b0a0022124c5830011091e2c08008848b147c00442418a3a002211fc51b0011084628c80088383119c00441bb88ca00220dcc4630011068e18f800483430c74002417d863600120bdc319000905e618b800482ef0c540024175862600120b9c311000905c6187800482df0c34002416d85ca00020b5c2e30001050616f8008827f05f4002413d82f6001209dc179000904e60bb8004826f05d4002413582e60012099c171000903be0b7800481db05b400240d182d60012061c1410001030609f8000817f04f400040bd8186001205dc0c1000902e605f8004816f02f400240b581760012059c0b9000902c605b8004813b02d400240818166001203fc0b1000901f6040800080f701fc000407980fa000203ac07b000101ce03c800080e301d4002406f80e60012036c071000901ae037800480d301b4002406780d60012032c0690009018e033800480870194002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15344f485bd0a6e1c144e08770815f019c012802713ce02bc3b344619c8e15f472443a3915e233a1b2c70d0b7a1f9441542d18ab60ef210eca3f03a5042e4ad896113f50426013802b005200cc01c8037006a27940128067015e042c08a89ef0fba1eec4c588e500d601a400185bf13ce08743ac889711620b4408484990942140c3e889e911d2245210ec9e7004e00ac0148033007200dc01a89e5004a019c057810b022a27bc3ee87bb131623940358069000616fc2308027005200cc01c8037006a009403380af0216045403480030b7e266c4f289ef13161eec3ee88b10932239441284f510c2128448189e7043a27944f7898b0fba239448188570aea27b454b83a30fa215cc438421d93d222dc45d890d0cd21a6c23182d115261ab4388821d13820fb41b288070ec9118e4f484a1093224544f4849f092a125c3ad885f13820c2c1f6446193d60dbc1b58511061611844f3857113dd11864f485870e0a128442f86f90a0624a42dc846308c21dec16888128b0f27a447287d7153e1c1c31788e5125225342c388530b7918be2dc862f0b7a209c2c188248faf27a43eb82d10f8e204a3ebc8e513d227bc48c862f0c6e118c23085bd13da1dc441d89c10aa624b43eb491991ca214c2de883b122f24ac49485b8922b16e423184610ef524361d783a70cd22352458c8e51161241e1b589ea91f330d462548ed98fe0994640485390a61df22bac5750cd21a6a42bc857058e204a459c6470eed042e0138029006600d401b80af00ce00e400180251166279c3b388b713de082414c810a91d327bc2b6874113da0e4c235881c90c3266c43048bb93d2194c4df821c916f27944c586f8843b27a43b9877505a2087414c48b393ca27bc3dd88e5131622cc334869b0da2209c4128aa70b7922ce3b389e6916319a4413869b0da21c32457c51f1049228626889f8912f279c0eb8a410e21223e4a38aaf1295128625089e48ecf0b3408b475b93d2279424c84a10ef115de71585cb1c5915d63d787c10ece294c14d45718fa2279c4f2857509060b1c4f789e703ae1c440b281630a221be42de85710b0e20ec4a2892d0aee1d6a3e8c2c70fa121d6237853c90e3215c4f6880b13dd0e8e1cd83a311a9100e6c384031b1121666fb8df912ce25a42de48338f5e0b1c3b347bb8f5e1eea408c3930a6d1e861c985388e3f358c6b943db9b8217246e1424b9c9620ca057c24b006a2794057898b13de279c511806700d600ac01280270b32295c24788e50f9a27ac1b7836b0a220f6c1f2897b125a14262a78536849727bc511806b00560094125836f07b60f941048810891f0b34088424b93ce0b340018027006600e401b803514460094014806713ce1e84438810993ca262c472882710b21ebc37c85bd090619d434d40af93de165c012802b00d6288c4f38851006a00dc019806700d200e40148027000616fc3d08875111e27944c588e50f5e15d42418827091e1c3435a89e513161ebc24f871f093213d4481885713da199c0578825021227bc4f381d70e22290428488610b72118c23288d50aa60e6c43289ef0406092c29c488f90e2042243ac2cd022121c601380291025219e538853a90cb1dec4f4475f88de14d2247c82710b2123c3af4861900215544a4485793ca1ebc41287410fe218fc31b88568f4327943d082cc90bf13d424c894890af16e42de871f093d214e241882290a327ac283836a907715c42c389488937126c72a48338936394a3fac7f513d920be4a9895113f5208e334869a903b153429e48158a7a294429945878b0a161c4114813853a293c14c45758f5e199c34d45718ae215d441146f993ca1ebc37c47398f021dea37cc723093f279439e849f0e7513d627a89e48a07279439086f90e75128628184a10e7120464f7853914f214ca24cc49913c9203e331862c901b153429b45198b321f8227ac51909ea1ce23eec8e50fba1eec3be480b8aa6202610185388fff154c29c47f5878229841e147e993ce141c38844c99bee13246fc449b9c9e173472844998932126c39c47e191ca19a448388d08fbf23943e647dd8f5e199c34c47db8e4625e23ecc66f0d311f5e1c9853c8fa3084c14c47a191ca1e843d7873e83af075c4f347cd8cd21f1648188d08f771f043d9c2090535123e24784a10b791e8614e81110f821df634c8a970d2d1d9e3e087188eb727bc101875a8ecb21344f547618f5e1cfa3afc9e50e72209c281870c8eb7153c29d475993d60dbc532836a86df0dbc4f545898b9a16223a4c2cd05451cde4f287af0e461cda3a3c53713dd1d063f588248e7f239433a86988e6f27942fa898b0e751cce19483230b6d1cbe4f4815b04b11cb61578209053d1c6e2e186fb0e421bda38cc1fd05451c5e1518a5705391c5610b89e88e2710041fe85ba8e2307444f3470f909e2abc429470d90b621642de470b88d614fa384c8b70e110ec61d883b30b6d1c2645d85bc8dfb046c08e85ba8deb15cc29946f390fa21fc2dc46f1875a0eac2db46df90a227aa36ec3a1073e16da314c87b0c511b6e1ba837b0b751b5e7388e808c43188467046d58c42337a367c62119b91b363108cda8d97188466c45d38ba62fda364c5d317e91b1e2e98bf28d8b174c5f846b98ba62fba2efc5df17d11a9e2ef8be68d4b177c5f246938bbe2f8a347c5df17c1) (ReplayFast.packedGroup 6 0x333a32ac6cd0caa22e465f4655800e3332309c6130d8e033c5ea86a48c27175c60046038c061b14349867f17a5180e2eb8bfe89eb196c42986030cae184c32a889888f311e44f440a58b82029427a4633855a0554119462d8b8218cc316463b8b8218ec31640838b82022c04147f180021fc22c3c5c1018e0294041450384be053c2c385028a7b27bc2a68874805327bc1c9854d0052295c29e480f805227ba332c5bf0cc91f4e2e080a9010512562e084f4821327a40ad8494815f25444a98109015d050e2e1819502c2050a30cc5c1101d0c1e1828301060e18644f546f585aa1f4a1d7c9ef075e1bd2406c3f314ce0fd21cac0dd0b82029c1ca8207101926a634387530c49269e1fb8a2307e1269634d8a910d41268e4678a9d11ad14ee14d8a47053d06c60bb81a1095106be4f281af147206c229bc9ef0a7629d429b499d93de14f452b8536818b171406249978a7627ba299c53313dd264629e89ee8ef31de44f447758eea27a23bbc77713d11dce3b989e8877b0ef44f6484d80021f8a2e6c5cd138d173e42689ea8b53173c2d4489f913e27b2173c00105cd24762e4891c8e1f1c3c4f5497f90aa27aa427c84f13d524662e18142877f0efc4f643c1878227b21e2c3c513d911a62e4846887870f0c4f6471d8b8e1c7239dc5c10105172e2df803083a7074c4f34321800a0c820bfc5c702fd14862e58520839f073c4f341b5836a279237bc1af13c901de0018076835706ac4f24683836227920d9c1b313c919762e186f684a7094c4f4425584aa27a212bc25713d10da61b489ea8bf71cec4f245ed8b9e272a1b8c37113d50d9e1b389ea801300244e945358a6a27ba2e8c5c10c5916ce00485b2809301242fd89e4819f1a0c0678bb307322ea45d58bb50db22e545cc8b830bda2da40738b6a819f246432e8b950ba2246406785ed170a2db432d88530c06195c30988990caa2bfc5078b008ba32dfc5c185d10bd9033e5b480cf16d5258616482a4835b06b44f2495d91c219d4467433386660ce42db495b81c6037c2db493d8f56190434e493593ce056c0ed81d692470b5c02c810c88e711cc2db436b93d60d9c1b582fd00df01bc2dd489991322c4a32ec65d173915462a88e449237154472149198cba2e7a301c603167d214e4298b4e8a1727a405582d704a113fe28584ff13f12456710899d1c4524360a9813f04650df66a2837d1a8d23a62e0839d1019231663f8787190122f66c388bd1b111e2663f8789190122ee16a845d0d86043a45cccbb05aa32e245bcc8d191e31fc6408c7314b231aa45acd4510ba351a3b8c77113d11f7638687dd0b7922c60728599054907560ea89e6915f0bd42ad84a4913b22e445a89fa91370bd42a684a4902b141c0c384e88d171c8439285b88cd7086c10c85b68cbf20544f7465983220a6a30ac03b03590db61b689ea8c171c9c39485b88c0f11bc27584a48bc716fc2f145e1930a20b22efc9e90e0a1e043ba45dd910622042dc41178222288c08b45db87fe0fec4fc45d39a8a0e246a3410391a22ad4466400b8bb6226c2e985df0bca2f6c2f0865f0cb2002c2ee86070c162eec5d48bbd16d218540818b6b17561a2c59e410396862d5c0818b6917522d2c07f410396ca2d4c5b18b791716040c5d046598cb22dcc3358399170d197e33583990cbe2e2c5d1800b1779226e2eb8c048bb7306460b889b180e176c604489b8bca2f5c35386c90d0b175c60145e58d0a226c32e8ba30bca197c5c6489b977219745ce8b95176e2eac51b8ba88cbb17945c48b870c2a17b62ec8b6e8bcb176432c8b748bb3197444d889d0bca17b444c85d8913b180c5a0489b90a62d4244ccb0f00c22c42003ccc7000e332243ccd01000a340a438cdb708ba36d2437ce17131a38622a8c9ef1c82154471f48619cc2173c73146619cd20024735465f8cb22de433088530c0e2d5232cc65f10c2180c32c486190a62d4a42fc09511c227b2128c25113d1215e4f381df00a61c4213acc7f04ea3202429cb4b015a2d3241dcba917561bac37285bc906734fc6a88d531a8a351c69c8a6d1a5d2036047808283a317a434c41cd91ca17ac41240ed93ce073407681d0900f17142dd47f186020ccc17347dd8fe220b23ebc7830f021c32265cdf7099637e2332c6650bd2178a331c6630cca16e21c6c89913d90e2e1c6838b0b751eee4f484790ef7028c2dd47679b0e362420188c513d9189e1d2862684b309644f4476580fe0274117475b817a02dc11745398a7227ba0b9c3ed02e60fca3acc99b0c3618ac4f5473d924a249c2dc46ed8e7a2792317c6d30b7907fe0ff82010b6d161e50f82328aeb27940c3857193ca053c0ed81b28a07097c0a7823489eb0804041406180c2279a262c4c5098e16ea250c86f10f216f224cc9ed113a2aac44f4497913627b224ac25f04ad11e6128825501de118e13085ba82131b9c37489fa815f255c4a9895112aa16f437086e313f500e66fb89591bf100de46188c70b7900d64968970806708bc50c823280570b340c1871680530e4c40640278dda1bbc4fd4025805200ac01280270b7e000c019803900d600dc01a8109015e27944f785971316279c2cc8a570a32239433483a30f9a209441388cf11a227ac2c1836b0a220ebc4ba897b0e4224b42dc846508f2119c441877d0d3e27b441986d10d66))) (q (q (ReplayFast.packedGroup 6 0x1c343eb88b28bb319343b843998bb20e64301434d86960d340d64b0f9a4634e23a1cc2f0e8630c2586c9e503062c1a585c9ed012610043fa4b09985e078c61844139b0e104c6c44b0793ca16ec50a804115091b2636489ea960b37746f64b0381560432580c98b131a2bdc4f24aff98aa317257ec15504592bee2a7853e95f331fc3c68c80806f361c01b8d8895ef05542554af5931625ca579c7eb10992bc619b83310b6d2ab610282070b6d213e4f5884f155a1b7a577cce305ee3392576c2ed0b6d2bae67187f919c92b5e4f989c313ea36844fb86cd15ad2b963bf8ae495172a2c4154ae993d21e0454945e18fee1782573c2cd02192b963c289fa95c735bc570cd7f1b210216042873a95bf17042db4add859a066c14c4adb80ba294256cc68b12e52b5e4ff8dd50d0a2b566f08ad39bde3802364c805133625fa342c87110a6126c45c868504961b22568c2b300552b3e3c185bc959b0b3c4fc4acb93162aa64138aa91051291631c85d08ddb1e0c32587768be718d42e8429f8532291414f445b8be6209c22d86ec8bcf179c2f1451b8a3612743bc4ac9930a2b1e3fb844b904a112c4164ac58be21b4c34f4ac393de0824560c5530a6920562768814957f27b43fb89b5092d2ad62fa899310492abe4758aab8bea2a9e32087b90d310aae15582c30e2d2a5e4f4857b02c6142a51fc0e505920432323c64713d1035e06980d70b6d094e1298a3f04a92a4e38287789413084c5044a91930225ea2d3c5a713f52a164f286f7147606d2541c9ed05e60ff41e24a8193de15cc4054a7f8bd6178a53bc9e904be056c12b418d831a16da538c2c7054907fe2db81ff14cd29ae0a481611231299e0a4818112311ce64f487050e7129962de870d0ffa25fa3d4c7a90e461e8a323c6470f0629864328a9f0eed282606c8a0883cb07940f5871292ab25544ab85bc84b327940ef8045035d095e4f48257144e096210ec9e7043a1c4252dc723130e25f2239c47108e5294e4f68a2b142a024c3fa4a518076035c0c285ca949f27945158713148f05440d94a4193da154c04783bc9017202c4f74a3d8f46084c51bc7c713d128d610b82150b6d28c64f7854f041a14d2516c2ed05cd28ae0ed81df0e2528960af8918944711f423d85b69443279427c8a1d82aa28660d58a43035928560ed81df0b75283e04b83bc941711dc2a6853e94130b1c15981830549281e4f2804503be1a0a33cc6790ba1272619d833d0b6d270e6c88d93080635ec6b28d6a935f376c6f546c79ba236b436349ab9b16366a4d0cd691af9254e6b48d7892a335246ae49139a3e34d243ccd1f1a751b2e3658878921f321464c4899990a327a446c7e318dd21d662c8c6e90df316463a468f8d1e312a2ebc5d7184d19fe6068c268cab175c6104623981a3082003c6230caa19fc0038cea8c47188c690465590de19544d78cb090df21844d58c9a90c321544a98c8690ab1f8c4a88c708fc71f8c44c8c5a8fc71a3c43a8c4c8d7300044f5880110aa205c3f1468f8cfa1ae461b467d8bae1a3c61145d78aee175c6074031801e00342df805b0e6600c2308c45d121d183e48986108b3b2684307457f938622320b4c57f02d113662ce84d88bb317644e446038bb22e64301886f176115de2ec867d10c22e6a2a8c5770aa127162bb89c490e321c44e24a059bea381a501cdf31c0d28066fa8e0493ff37cc70249fd9bae379a4fbcdd71bc927d66d286ce93e736146cb49f19b06365a4f1cd851b2927866c18d9493bf358c6ba49dd9a8235524edcd431aa927666a18d5693af1b146954621994a18824eacca70c41274e63e8c9093a331ec64849cf98fa324a4e6cc5318c9002e0058c429397002c62049c9973219f22ecc9c90bb22dc24e4cb6d1709198672c86608d93395c33046a79cb23972342ce571cb9033e0678c2a8c27033c614400b819e002c61645e58c263042067c9c90d0a1b2435380cf0bca2f624e4c6131829271e3098c128cc3396c330449b9c9a126a2a8ce3d0aa1271671d8550923738e448d48b99c6e246a2bbce150aed21c6709857690a7383c42946d59c161b52367cdb30d9d1b366d886cc87b736bc1ed88711b750f6e1ed8dc68d8b33c436246a599de1a92349cced0d2521e6674867e8c47001c45c887919ce188c67b487990f2341245ccd0f1a21188665b86208cb732d432d46579966195a365ccaf0ca9001e4d786cb000e32b445c8cbc800f001c66549af992e26ae641895398da254662b8899989221d661986b9983e1a3e2eb8c0a8cfb2ebc30145d790de175c35c868f17a22eb433e45d78bae2ff2437cb9710c32db45c044f5960213d236bcaff09e9198636b866110c2399a330c6611cdd1b5e36b886f10c23992437c6611cd915de2bb8e2910de387a2bbc5771c65214e4298e2710de3872429c5771c611b5636a8e2510de386a36ac5771c5d1b3e36788711b7d1b3e1ed8dca8d9b1b344388dbc8d9b0f6c6e446c78d8e21c46dc46c787b63712362c6c50d8e188c67f46c790f23432362cd0f1a311a9635286c50c4633f2362c8791a151a966878d168d271a4c352862319f51a9643c8d088d27343c68a467f8cfe1a4c3118cf88d2721e4683467f9a1e344a310c6210cfe22e4662467f800e334a32dc6d50cb622e4661465b800e334232bc6cf0cae22e46604657800e) (ReplayFast.packedGroup 6 0x2f411840b9816602e41184a878d3a2a1c34f4c0b94ea2ff447288ce8eab1d5c3aa85b8980b2eac5d481268cef29d433b8bf997fa233c4708bf897eb02cc5fa4c0397fa233c46f8bf88cef149c298876514ea2ff433b85270a621d9453a8bfd017202d4116827f04ee19a46014677846608bc05986770cd209dc601c11308ba2a6a1c3cd45070e351a600cd31109234ba536c73d0fde21321c1cd471a8a0e0c4d5c8b513d521766a28a6d1a8d0e1e42e838713d51b1e4d586c697fb22145fe4bff82062ff61c989ec97f727e428081e10e212fe61c989ec97ef017c0874bf5817208ba4cbc9ef0a6a29cc4cb4bf38d121a1c48b4bf18e4e24ac4b84bef92062fb647088d897d726344bd4a1193ca06d450881b297d31d3c32885f297cf0b240894649933619225f2c66f0c6a1d3c3c74be38316063c2db4a458de629125f0c39313da22144ae4bdf82fa16ea5eec22d016a08ca5edc9e918d223145eccc7319112d664f285f516b12b564298b6f15a92f5e7008852906720cc5a94b938cee2e4a0dbc1df036d2a6e46b8a9b1199118e12f846297ab221c44485b897a7221c467478f911219442e8478998fe32043c4878f13f50c0e1cf82e906460c0a45bcc8f116e31a46394a6393d60db4531890697a30c041c88a2c979f1ee45e4456793d20b241318567015609525e6c5e90bc52f2e5898af90b792f2647285f50d352f1e47088ce91430a5c64a41fb9bee37e426588a083f307e40fd89f8978b029c39d40c7818e03242db4b9f89a616ec4b38b9e978736447008da11bde1b345e0cb6f1bc12efe18489a6931f1eb44c785ec977b02b45d74bbb85de16ea5dcca5d07812ede34486870b712ed64f682f3143528a60868a29021d2ece47388df07812ec618589a6975f0fcc53183f0943727b41e28a1b077d2eb63e38770974f11644f5485180be21425d2c0ab07e52e8e3d586410d312e86001840d0b752e7e00185bc973b200c4264b9b93ce074c50981d497330aec1164b978cea2e4e47288ce972305342524b8f83f207ec2ed42458086045a0ddc1bb048a27e25c6c8e711be0ef23b0c5f50ec12e2e0ab8682971302ac0874b8787820f1404782e90b6d1d6e4f6875b012a0f025c2c111010204325c1c9eb116a35325c0c45901560fb2317c6d10c5d04d60d681350ded2df647288d0824308b409b8230823f047c09089f896f7068c2dd4b7993ca1c0c4c385fa8ebf27bc2a6875e96ef0bc42514b3f93ca0554577c03f15af063c0d642218446088425249f593da0e4c2a983bc922b171c2de46d7922a2cfc5778d531ac2353456b45e58dae30744f389e518122c242f28c2518711a1648a8684938f2cfc4fa46c795de2cfc36346d5922a1b521edcb3f07b51b2e36b89c689eb2bac36540078dae2bac27a80071a751a4e575869290c31b5c27a8861193d1a9657586a493af2bac4eb46138dae184a5bac6d70bc9175e27a86d70bad033e36b80ce911b1b5c27a888c90ab1b5c27a88548cab13d436b865496e713d436b886119311a3e36b84f50d1d19f636b84f50cf915de36b84f50aed0e6636b84f507311f8e36b84f50fc631d24e6c00b139921c648a88708aa324542a849c5922a2712429c91510a527f657789fc93ef2bbc4fb46cd967e1b32367cb3f1b4e1b3a5b8caef1ba52dbe5778dd491df19b433885b88ff323bc2f642f78ff20bdc4f64b6d860a0fb2034c1ad00d206ca5b3c195033216da519c2a114660a8a5b2c8ed19192d8e22e890311fe27ac18483ec96c30ddc23489f895e720045794a49839e29240eb4b5f93ca011c15d8a20881f27b41c787130fe9101e203840f13f10cae195832f0b6d20264f7857310112d764f684370fe92d6e5d586d9175122ce4f68d67080622ca5acc7b90bf50de627a86d7183a1a3a1bbc37706f227e25abc8fb11b12d564f382c702c6075258ac55b16292d4e69889eb1aa2354c5a8c37d1a722d3e68d8d22969b2bbc59f8dd91a6227ac6928d391aa635846b78d7f1b2236843668dd51bc22d246ee8dd307b636746c68d7b1ad6357c5a5cd4d1a9e0df468d8912969324546f88b17140a27144298b47893622e41258b3c95471dcc55187708bb31f1c3ab85d8968b182c4b84b4393162b6206cc0d9055e166429d4b3b8a0e14444e5c98512f5002e36b89cb1686306c5a08b3b00152d0e309800a96832c246034aef9b9a24b46e746d7979a055c5e744f589ea17e436b4aeb95d62bbc4f64b3f9b5623c46d44b3d9cbe198259dc5e5019d19ee33d864d0ba12ce60aa81ac80a3014401285ca966f10fc22289f8966b066c0ce8972948f076c5234ad181962b42585cb0b150616ea599c45d11fe0fda17fc2ff07fa269a3f2c7e50ff621322c0c58112952cc621b842a965f036c06c88ce8e3716e448b87070e351bb637689e8965b00ec2e54b2b8da617c45628a8f951e1a6a594c0990c821fd2027c025009e172a580c98516012c9e415882d0bf226340d646198c9a1862592c7b90bea1df2591c19b16430b344094b1f931a209a2c1c8270b06209258ec5f90bea172c0c789e486070c0c17345818b02250a58dc13d0b752b5e6af8d711afe2b5a545ca8b10592c661c085ba962f380470184c91bd237b23f3c7e710992c5604b8afc83e330bc0f88c30962731fc3c58c809623307431148b39ad635ec6c6460393d2)) (q (ReplayFast.packedGroup 6 0x64e17a8606831b064c0c642358a0608d2487c90f09e917de17a8d04809717dc02589e49a0b15342564d038ce62394468423588c616ec04a8234944f0fd451383f69a0331544768c5d17b133fe16480e5053d33f62a7823295ef11bc2a78af699f705443414cf98b722f544264ced8ae6142a5b5c98d131627943198155055a060c67645778aee2da65b48b6b01cd32b662f8c7319591e862b987a099ef237c67ac5dd134532660558c9899e71f0469e438d93da23ac320838c99e31534237875f14aa2642677c88710992b566198ad495ef13b457b4ced80d2118a405c5730726154c3a38a7d10152bee2378595074e2bea5adca790a711d4e3a887530b712b5e2378a5884d31b6c13483768aef15dc1cc8b5b172929762888451197d1d6e4f683930aa602543ad840114ba0efa32ec7270cb92ac64a48ab11295196615682090cb124564f2803b15ad230e20688c3122933ae184857b1701203620080a1101933a632b8c8919390e2e6a2838b1a8d339e09d85ba99cb0e4c66c4ce38412166456c4ce193ca09fc2c6859303f21bda66fc3db1bb929be1f68a6f07dd1c66156871899bb22cc1ed4cdb824a11a266cc71305fe0fcc05085ba946707f45194cd793ca0ab40aa863300d206cc5ee813b098a2ddc2dd4cd58296129205bc3bd016e0f1232bcc830cad13d664184f48cb7320c32d49d599062752310cc830c41334e2a6846b09592fbe3348bee99a319a447288d8922b24542dd4ccf85f60b9a666c99b12f5332e226812b023133261638298998f038c02c85ca8a93150c2a48c6e998b15242d44cc38de21d1a5f3c0ab17cd01f61cb888513d901ee03d807d07d933061fb80b107d932fe219838f085529c61568a70997b17d44f24cbb91d617d434c48339a7e20ca65cc05f15cd32de0aa82ad155a023c1164cb58cce1eac3d14b3d841e0eb40538082917b35ac6c089f3138e27fc438849b167a092c45c88531c0237bc5e08c331b22270c45e8d7695ff323445b88c515fd32ce02f8116848f092412384aa9963153c2b683a7041214fa657c55b045924be4c6892f125a1292271c53909c61d1a3a2cc2f0e8a30c2656c8ed1911152e2a585a89573250c55c8944935f37f46ff80391bb226ba63dcdf71bf225a463d4cab9a8a351c2e98b18995300142de4ca793d20b2412a80ef04a1247644e891c994b08cc117829d193f026434c4c9b827212b264cc2c904a1325e1568bdc9927098c12e89f8894335142508d46992327ac286805f06cd323e383865c990f26344b94c858d0e182a373c0ab08a60fb2370c6e10dce21623c2c9e913721e143ba4c8399560a7465440cf819e30746124c7d9ab635641cb888513d931ee6fb84711bf10afe15f8c75933627aa638c67114fd05f64f582fd07ee05f41b74a4d85e6128a115ca4d0455010e0328043036928de16a82a5102607f451b4431885610ec21889f8958327bc36e8ac098df07840ee89f898db18dc2e84c658b76118c04a80b9181a304c0624aa192f62a844b84c5b8b36066c1524c598cd62a7448c4bc78bba2f1a61fc39317fa2f1c4f649bd937a002261ec9c10ada250a61ac7eb0bba2132611c3930bb60fd2538c1fd14e130866c68d8f117a35dc4a94c1b8c361872332c3150cc92f863f68ab4973f120c6104a1f8466287c11a4b6f8e260f0a0f3c1e703de1c4a332c68b0cc90f0e4f683c3143e0f1256cc29b145e0a8252cc9ef0a9e265a4e9c98715b1273e4e989cf18fe320463b8c6b14b231a2575ca9d0a9a2672241c69b09061a62536c2af0b57082415245a78b56169a4fec45d12060fb418089ea828705340a148779a8a21dc6a3455793da176c4fc8557077d27de60d89ee8d9f1b3c4fe46938d9e27da32bc6570d25184e3098c3c819f033c61f49fd96de27f2362cb6f1bc51a963528aeb0d8a34b2535c6a51a511f063528d268d9b368c366451181d2308a15fc51113cd0a7615f87c113c9036e5db80db053a0b32532ca6513d50c6618c8a6c948b0c5c5224a4791d630d2507c3a717c128264f6855b141d21a652389e490c71664504481d8ea618e433c47f1830229aa298c9ef125a207223dc31b0a61032602c80c8860711ec181438b90c60e2c434891488e313545cf439188e20e4417687f0949329244f346318e9e18c432285d08bb317644f4467f8d9619fa62bc2d50f8e1c5a626c8e10cd2234a38dc74f0e35312e41780af0f6a1a72551caa313d1312608a8a2f021d2fde1668bf69887262c2c14c418fee26144124c3785ce16da61ac64111471fdc4da88a2986736843664c2d925a14d2615c05d0b9530a64c585f51049309e51685b6984703ac2db4c218b0616f25bcc9e50bd22de260fc9ef0b3214e22f6c9b30bd9306e29a873b1539306625384ad02ae26342fd4c178b322a6a596c5310b712a7623a878f88ee16da38dc6390f1d19de22a842a8a630c5c189874d0e35149e06e80e10b6d09de60586770a4e14c422e8a9d13ce09dc02c814d0de1284e3fb8ab48227044c5098114938f271c4fb4387887a27e2064c0c9030a2cb2143c383070e27e213bc28704fe09dc5c242878172304c0878287022930560a486dc982701fc04e823094b7247c4cd8a5a96e336341edcb711b3a0f6a129c021003227a4231809f04a507ce61781f31861304602f848e981f094c4f44c0d816e) (ReplayFast.packedGroup 6 0x31ba6f2c049008e20926f0c9e505360aec46f8b2f0056279a5a9c4a5094614a46f2474f8cde2f1a33dc74f0cf518963a78624969b361c6c4840d082210240fc432186ea0c82485cdd916a635846b78d771afe27cc4e38de912162d346af8d871b12104c6f088c718f5385605383ec978b0a743504a3982be142a3c0cb451bf11c760ba8a148e031c144ab87010f021c72118c95b178908be1178a390461384e0a48dea9c2323e462f4e0f942a075a706c971125f24bc4ba4e0b939625ec4c684a49c0f303c231c17308c5351e47c887490ef1c4c3bd48739a8a351c43b887313f5230e6c38d890826230a702c91b0495230e46388c29bff21d44874241842209040d943819a8a0e046a34dfb9216357a6fac03f035d37ae4f282ad03062842131c25904ba098c09584fb13f135664f582fd06ea0dba14dc29b1ab237aa6f9cd8b000a2f2a6f5c9e513ce27bc14d88e1055a379e46780e7005534de62f8d369bcb04f45bd4b3f93ca0ab459f4de3800a20ea6e8cbc11c6a3742577caef13c934de6348bdb18e634da6f0cd771ae2374a3bdc3f707e60bf43bd4c9d993a195a6edc8f918be31ca043c0870e752dee1fb8cc116f5375e18083ec9bab02ac6534dd39afe27cc4e189c7186627fc5e08dd19bde373e7008dcd90a627126e5c13113f1372605589228a1324b4284429b853616644f7429b853627ba035c9e503be01ac0d74dc186020b9a45ec91f1395152e2b085450a710af615e854a85370a6c33a8dc113ca0afc15682091a9225c44bd8797131a153c0aa88bd045a06b404c8d729b8f1444152429b9b8227941568209053603a40758c449b8b153c0aa84f9153a12926e1c561198137064f2818313cd36fe496891f1b7b13e46a54ad381be029c086468593fe2f0456986849b7725c44ba8035123e36e64c68d4a9a9324b468e4d11855a08246a44b4589a613542dd4b2181ca2c82404c9e51012060c4f34809874e27ac579845313ca338c33a8db70a9e20244f48b4501be038c54e8d10968b34444f389e502aa0afc4968b4517d617043ab8c6d153a02b402c810d03860ab40d94d6d923e266c4e54ce3855a338a622c9ef153a2962610cd6d1af630846228d8c9b6f1a0448189ac9b6b02840894af392522bca623c215188d36ce3828969128936c60558a2897232fcc467495392a2254a4d9c54f172126b646f88d8903b26cc4d689fa8c9f193c40e4daf86fa346a4a8c91312a136b63f58b9c918323042e64dab8e9a1d3c2dc4da9970a16ea6d3ca770f753266002862e934b053448c47fb993227a22f7c5ef0da626923f3c7fb0fcd369631b868a893f27942fa898b093d366e3ab8d9a9b4717144aa44df89be08244f744df89be138452c4c3f874e30fa6d0c4230d39367e0b984789b3b238434c4d9b8ca231b26cbc60b1695352616688b0957f190455f46798c6e193c33c440d882616ec6c3840d1b112d2e4c2897c921734c44f58d251a722d2a004c90b00112e8643d8d48806f361c6c48413174200da30cc6370c3136560a485b69b1f0a743d78d3a9b1731fc1398c809b0b23fc46c4d838e0a16f26bec3a70cbd35e64df86489ac717142de47b58f7a1ed44fd4d5d950e1a7c2fc81ac9907358c2de404d804a013263ecd87081236224afc95f12ca27ea633cd5d0b71314e33985eb0d31235643d88fb11a931162018d64860f0c2c4a48a9f060d26be6f48ded135d22e645c824a96d321ec47f8c4c917b19045578d730359118623088bc969311845a446d798fa118436b4b4d88c231f45a64379988a2da41bc468588c21a124a8cc7d12a1001e6228b691906001a430cb69188a21824efcc7d13bd1c7e63e871e8baf2da42eb488d96d23114446485596d2311442a465596d219525b9cb69188a2dca347cb69188a1a3a33ecb690cf90e665b4839891f3311447c47e3988a2da43f149cd988a2732005cc450016314c633449b88c2126a125c4610495357e63e8d5e98a331146284c4f988a313a6b0cc7d1ac135d615c81dd036535ce47585f90d312afe4758abe9ad305542a784ae9ac727ac3fe8a65151a1b7a6aec9170e0e250a6adc9eb121218042e7454193de15042b08990809b01342e54a5593de264452a8534959f1e045674d5991c219d44674031807e00c204fc09f021d355e0a589189aab00fc6634d4b82aa153c2524d4991c219d45ab4d438cea1e8a5a3c3b10a690936252824d095109264f785411322092425649c588c227145a34d4191da31a269dc9e5029e284409d82329a6f322c62a88748bfb261c39189728af3240c468426b84d627e22b2c5650af231ba2f3c5fd0bcd226644c86569a6b26344b94d3380c21872696c9e5029613e40d64caf829a32ba695c98712f11ea63e3874b0f51115e22b85b29a5304f409c81b49a4f05546574d219a5e2174698446188c2391c4e08e4888c311844f4485198f222da0f3c85113d507960f281e70bb51a8634e8a890d41347e227882a84e709cc13785ba9a3b082452c4d198312279a623c14b14493116622820b188d2d964f48c6b18ee2d9268bc9ef0a9a0e6c29a4d1593de0e9c2b98b5a9a2727bc2ca839b0ebd34464f7820914b12d6e4f78b5b0a65343e096810e9a1b01b42dd4d0b9b1a337a57dc57315f534265e08dee9a0f27bc2378d0593de15cc4074bc98e260efa3dbc7b71791)))) (q (q (ReplayFast.packedGroup 6 0x379c33a809f1bce2e84024479392be37e233cc9e90ca62eb22f9c54f0a69027e4f58de700920afc4f38a1713de2aec4f281550a9e3834394809f125a245c6cd89e9040615cc29b409f93ca27ac04f81550a9e38343948d1917e22aec71288090b8218dc23b8a9d15e219e43c98d73198d027e55d88eb0f5619045d1893d1ae617ac04f8929122e2fa43a985f30c9e27a40568455147d027e5f88abb12e236b47128d190ea617046cd85f30c9e27a40568c47013d19e62a789e502aa366c4f482030c6e17046368679015a115416b810d126a043c0718e3b153a28945fa85b705ce0be42dd8a1500ce04b45e28a84813f0b1c22a8cc7126a043c04f8e3b153a04b46b485bb0b6e0be4173432f865e3552052c08f014939063c08e00810f026c0434a71830629c25b9c185030216da27acb7309e938fe69e8d509aab06146aa44cd899e13342dd47818f0237da04fc127013d37367008e351b9938ee1d98e3a9c7b1d2c3d14e3b87622a746b44e139c262792430cc891131198e3318cac8caf218432b48b184260b244584de79bce27ba5f4cbe90d3217ac48b4de79bce27944f3818319c51d364f487070e9a1dd271cc54f1c6f2a7429a4de793ce279447582ad1bcd28ce1568a328d9323ec3644d5b93d620146ad4da78ae6369a719c66f1c6319cc2dc4e2f93d61b6c2dd82f906dd38b61e385b89c5715344cb4e2991f62a6a150c2ad04120a82713c8ff13592bf62a78afc9c4b36b42dc45ed91d626242f64dbb953a352a3dec8f910dd17b63de85ec9b0b237c46b4cff8b3233fa6afc8e10cd236126a7c853049533fe1098cfe95c735845718c328fa702643e94683836628343414a3b853a2a122f2c5e5189d25866a78d5e92372854341474f97c62582331cdbb191101c603883f68b5318bc331869e8abb2eac0968ba88497154436a849b12361a9c1258660886311642184547862e1d3a256c4ad1476129a018c0e10061125e2ae854d092d047e066850f0a02285c08f848e858313dc2a382c088770b3415242c188760b042d44e2388ee2a745788a509c43047c0884c47866e311c5784e1f83be01da6e5cba90ed704bc6e54769959e1dac3b485809c3b245c4b84e1b8c8e2ba42de4e199bb21b5a70ac9c11bc327bc1d38b5a9b9f171c6554dbb918a31aa6dac9851b67247c4bc48079bee37e442c84d509a6201a1b1c3631b81368606e80e10a4e052c62c4c47953a311a6bec165129535a60c08c469a9b0b5c0864d2993de084c2cc8b5a9a3b02ac16b8a288b47168c2d786b30c2133f626984ac99630f6c3628ca19bde2d245028ddd1bb200e46e74c398d8a37ba304c0610c1129e654e8d16895312a453c84a2986f368434c4bdf8ac21d1a238c96908e12e464f38c1d161221525c1c57715a22dfa06dcc0913ca279c60e8b0901b521766af885d17052db62cc8cb096a734e40e24a31955a0a9225acd3711da3222024c4b5009227bc2358a3113de12d42cc8b52946328c45cb4b538cea2aea59eca1515092aee46f88ce90b727bc2358aa88813361c6c48409082227e225ac85b096a2aa668e89ee946327bc2b68d7c92d7009402185ca90b7012423589ee9023171c2dd426f84de05fa25ac81113dd12ce25a84b3098e2dea418c9e509f22bba408c9e511be0ab42cc88cf01ce00ac4f34809939636e44bd47dd9942196a33dc37706dd0af62c584390579197e0aa8cfc8c7315b42db86f116d901c6660807117bd18b661c8c4e8c2b25d455d897088630eb470a43618aa6204216fc4f91ad10a6e31c867a809301244f741c59a9a357a069c2d70c85012606989e50536378415f8bf115e635b40aa854f1c1a182c4f382bb0b8207144968d4b04220d841d380491462197c27b82df08620d8c404443195e617041b083a711be2edc6db88d908ba03340648431186d07164f28e0d1a32382c5f58615153901266f080d315e60afc5f883610b160b641d3829b1ada27940aa854f13ce2d7c706860b0b82346415d88df176e36dc2128429084223640648a9d16a6352c253896b0422071402480411552216c4188b3d0eae18b43ee85c71b6617644e0817516f52cf64f48645840615cc284462d8c8a18b22eccb070dfa36d2218c56107ca047c08941c5950a34a40e281c30222047c26686fc86c3237c5db88ce81b7188c47c40d393ca0afc0698d191b75034e4f58de105360afc06980db057e153c4f281551c1a0afc14d89e5057637844f580d302aa10c42a7836117e222f446f842517222d4a06dc9e502aa153c4f382bb0862237c06d83a7084e0cc459e892d185a28c42ec4b3d93ca05542a78e0b153a2cf23c7c20d0bb3083c2db443193ca00ec19b81ad131a237c5c8897a81a727ac6f089e505360aec15f85d911be05544f3850f0a02032406d8e1908a227946dd89e702aa1ca42b08a730f1e17040698917086225ec4c68d749c330e9c3c7820f16b51e3e54e8dc1146216da06dc54f17e2233c07380db17e600047058b3d0f1d385e04e80bd175d17664f2829b1bc227ac4f380c90a020b6415d82bf11be22f45f88dbb0e5205542a78e1716a624b448b8bf31a9617044678281074e10a46e085b7041a311c533874713d205940e485611382176408f8cb296a71ca44bd8e0b131a14bc54e806903662d4c2e0830b186a182a70bc45d0842235a6e1ca151b86) (q (ReplayFast.packedGroup 6 0xb640c189e91bb205542a7824d060a37a404889e7196e06fc46f824113de153c4f2815518122dd40678b0911063074612862d18c62e0c06d8c5f18f222dc63482c10cb6325464e8a6b1a36348c419800b139e275c69f89d913be295c71a887b1aee0ab42708e0913d20b7c07889e5055a060c07383cf0546245c0e18beb1ad103c60818839005603740708a9d1a96382c58f83b7122d02464f58d311a720d8c1358d1b1a4634c469c89eb13ca295c2c682ad09c2382416c89e7030602440e28d4507060e041ae835b1b8635a4542898d12f614242b0828701e20aaa048c54f13ca05546ec8a571aee0ab45d6886f1afe37dc6fc89f31386134c4b484d5138e30cc5868037178200640488b49100e08dc6ee8e1707b614a46c68d4b1af626346b5844b11263592135c6690fc2040c2278ced038a35141c1838106b609ac6e1890f150a21d42fc8c550d6e190434f444f9c122eb44378d7f1bee37e44f989c312ce25a426a89c7186618bc01b8bc1169237741ed8d8d1af635ac6b288951aba1a7c4c683b7122e25ea1b1c88510f627bc2a7830513ca05546048b75019e2c244418c1d184a18b46318b8301b6317c63c88b70582196c64a8c9d14d6346c69188330016273c4eb8d3f13b2277c71a82ad11be38245ca8ad1005603745bf80e701c22a746a587471c1626342b089171a220edc0e6888d0b062c7c44988911aca1a7c485844f17950c164f7846b0ada1d1a16fcde9116a37646cc8c9513ca2c246048d2f1a7207145d6886f1afe37dc6fc89f31386259c4b489c718662f045a48ddd07b6193c28d82df16fe1f3441d8b9505cf2fa44468dce85bf2794568424189c2027a0dfc9e7196e374c43d888513de379c4f2859914ae163415684e105b2060c4f484f902aa2cfc51085711ad209641208abf037e070c5e287171bfa039c4f7854f02061174293847505be0d8c3a384b30a26158428a89f91b7e256426c830509ae0b9c20281a1068e11a41fa4dfd93d636fc59d446981fe11a26f3c9e5055a060c6de84f9167e2a746b481c30e2e03726e9c4e1013d32de4f389e5030627bc554847708ea32da6e7c8c5121d372e4c287f7139620941db873c9b731fdc6a54d6993ca0ab46b44d9b925a36e2497c92f12e135d62cb89ee8daf2c3c36b44818ee212043bc4331866237026b8c21b01ba0a7a6b7cc530bb9146e4f58d2f116a2542240c4810a3535a60aa81b29ac332ac2e284a09aab23ac2f588249a9b153c10485349a6f27ac698837d16a52ce604385b68b030aec59c451b9296160428d85bc97972f2c4874d1f855a2ab456c46618006362a24dc49b0cc1316e3d58d42884f1a0471341158142045219dc33b084e19ac62d4a65874e2992688cdcb175529962298a2e8e1f27ac3868a650bfe1c3a366cd8d0d9931b60658c6c99e30e4c5614a33858e28ca589cb1310752b8e5358d3c952b354457145879b9e128210bc2170b0d219654a886499db34c44f58d2510f234e468d837d038928be2b98ba48cb3064432c8a2f054128e626f809e842b27a42b98215147133863f78b9c996f27944f3843a996b0b5c05584531b3d10ee10482ad0a4e10ea3ffc3930ffd2f6e5ed8c9c995b23ac2f58ba294f729ec29a4677864a19da651c031060619aa636c2b3030610ea62cc3990c45314669e8c4f9aa22db2623c74b196930ee0c182a0986b060c68846d59bbe37b470188530aa2126c3308e050daa13246fe4c219a3621e260cc3930bb60fca4b0c04d0b6d21be5d68dd2896b315462e886f0969244e6c08d9090f321e40e28961116a34c4489424b9bfa092a5f4cc5510aa243c6a084f484d309a4133837684eb19b46cd426b98fe320413a826a978b005c0098c5893ab00540068cb68a8f0c6c61a446d8622151a0a1c46d040a050a352c9d50d49188631086a493af27544eb46a78c42275a24dc49b0d4d277e6b089de975b35846b84b6d9ac235ba309c61318a1033e0678c508cb7328c32d49c19876313a2bec9c10afa27a2148c29119c129761928a5c94f312b460c430794f227ba182c305060d2bae57589ee947b082c51e454b8a9627ba1b0c36113dd2bee67689e8957f35d44f24a4599e227ba405c80b13dd1e863d089ee947f080c57d49fd88d62db24afc8fb13d6117402f89068ccb0c443324319862a0c62404c8ff13f90a6e441829a8eaf11dc6b442bd89f60af23a7cabf13d9108e2118d1e8c0b018430246638cc634da327cc2111650b066568d368063063c018409f80920afc6f382c1013d18ee48b8e2485832fcc344868717e23892126c211047e12a204fc09f0192012208fc2130e9d032646f8b56813f20244f7892d1576027c2a782030ae614da04fc9eb13ce20244f7891f125224b46f38abb013e01244f282bf13d203244f489eb13ce14042878a17101227bc48f8929125a379c55d809f0092279415f874b12be0b0471380cd08aa193c3058917056625d42df898d023e0ec40c0814b036609340e18e2081930aec6a581550a9e263412485c10eae194431d822d041a2bc406485b707623702124c60b12e9047e22a8249023d257e4f785991575193e188864e8cf31c1c33c4809857e01246f389ef12e2257c4f289e70b8227ac55d8809013d193e522864f015a194451f89e89013285c15f8e23101128fe22a8d4c92bf1c9c3948e24813f) (ReplayFast.packedGroup 6 0x4a42dd4e4385ee12b2716c46f10291be64f2898b0bea1be237dc9e50d16262c37d4491892238b271ec435085a31ba71dc2f30959206e40d870d1032120a6cbc25f03b605fa526cb45149a16ea115c1550ab608ac6934d8f8f5e363c6cb4b1b80d22c6a504c9ed05ea28225acc0570e21215e4f382cd10ad1bee37d8b58951327b421b808d077920a6544882898e3182c6384d5b93d6266c6ad4e2585da129a3dfc5f50f7e1a6a213c87b084d284e10e81d500ae284a710c0bd0162096a70bc99b123e2a82032c1d500ca1872706c6811206040a2c0c99b17e625c20d5c9e5057605542c08a43035521b643689749c0b29b46ffca43039d25de496846f133625da6a4c7ab0d361a742f8863d12a932464f5850d00be35246484217811a085a694c9ef074e34a26fec6db04d2379e04a822e9bbf27a4572874b05bd2bd63918af49ba702ac3ac4dcf911238a26e5c99b1541370e0fe82ad0a0536d600b80110de215cc1f64a2583fa06540a68a249b63117422988d098f308242a9812096270b9c589890e9657239459543f1861620141f846638cc6327212bc15b03aa04ec12b4a6184be29825cdc099077903be4f385bb142a03bc5cd4bbb812a31e4117485f91ce27b43898bb9078a217c5dd4b3387fa0bf45994da793ce28542dd815d1735366e0b182d704b5365e12c85ba816b02d463c4115823604526a7c9e7030e141c56142b9857208ca4d7cde91bbe37b44d78e031a9d2e665cc89ee9b1b15cc5c04d6f93d60afc30d83671a9329a41b44d458fee35064c288249a5725d4436cabd12e521ae4f7856d14462672174c2e91a55187e436886b0c3d34ae3998dc09a1b0a7415986989963060c4f340bb96da35fc6c889e118661b3c6b58d7b1b1a32c2040c0bb01020fca685c5b70e66330e5b38c2a977327b45dc83be98f327b405e8bb91985210e36589e7183a30944214aff98ba2d9463c8afe99f7007c00c80a10e260fca624ccfb189202ec05983be99f701fc05883be99db1904470869c99c327ac47d88050b9d330e05e80b5077d33062ea8d2a996f066c0c18b4313c932b64c6898b03651f8e1848cc08cc715dc3658c250c5a317c3f186630969271642989c49937261c4b949c988aa039465c4037806e342a048ce010f8202446f744f598d613d23c9c7931bed1a0e34189e48de7022c37947a98b6e2724663452185e6285228dcd1b0a350e161c2852083e31ea40c189e483d330bc61889e703e207a235ec0ad0d7a0432285c9e902b6142a09aca85026a3432644c713143531461f9845d0b9d16062c089e49587077c02b821c91f327943898a2b19f522664f785971585195e62a89e918d623b46ff44b58aee1b2c612862d0c4623e425a8c5510aa195c6a0889890db2b94436861e97bf1a045884bc582ea0da25ccc56f0e8d19e65e289ee86eb29dc1ba8678963318dc65d46f382aa2e621c4c389163118ee379863a81a304cc06884a897b3326c2524bcb840627a25e2c59708de2aa25a4c90702e20d9a536c2d514d92c463e38e3c8ba71a043d443a58c5e2a1a198c3a506610dd61ba85d2959b080c6074ab38c6e2a1a134c37506f609a2552c9bb0011284e0ad85ba85871d0c3a285bc84db0b0c566426984da09a22e9c2fd06e10e060e28ced0702174c6c5890e92432484670424391d6284a11dc23b048608ca54fc8eb0bea20922cdc19b0b3613a20f4c1e90b75051e0a3815917892136185884c8e371a1c38d457191fe1a04466419f833e15c254ac133027a2e6a536c1650c39133e267858884e30b54574426d84e209b42dd4a6182b6096a128c9e905ae09423f8c20d0fe1210e44a8b410c5920ce02f82d710650db642488430581083e3b98775154a27a2041c20f010505de0b7817706d928e62b489f893e7080c2b9874688af15a422b4333841a083c199425193d215bc0b182509217369c4f448b797b2327244ac67f16222702448c573198515162cb80cb0a8921be0b7817706d120ce22c8db08cf31eec338c05706f6298a2b8c1970b6d157e2fa898b104910ae228842a8a8b066c1668a6c8a2b157c4bd44df9912196a139c78b195209ca26dc60b1c39136644684b397562ea409684b289af24b44b844cd8a8a2f7a259cc05099a3442160c94d153e252204fc9e9137e19e2024c049058221ec04f40f18f823142048cbc11a7a2a52024c2c1009203c44c682bf012225ec2af88830c1625d2234c79712e1113e1668ad2879f2204441860b00690e362f886d30d350e0e3388cac86c72f742dd40f1857e024407888810582220c30589e513de0d8c01a8d4a86c72204441835d8c1618521adc787015a0b7e53089e88583136c4f7854f08de27940aa84a514720afc04882bf123e22044418d96855723ac6b741c38be21a6a048c9ef012227940e1859712ea36d46cd8970838727bc4f282ad0122279c0c182a1038635241558979131a35a2155c9e509b605540d9424d80360932135cab30719093600c801d160d09066a889de837f243c4628be881e3137c04f4091996e02442cc89ee812306fc46f8cb709c209044418dcb18122dd406789e513ce2c2465b81bf11be09044418c1d184a18b463189ef1706036c62f8c79116e31a4160865b192a32745358d1b1a4620cc00589cf13ae34fc4ec89df14ae163471a887b1aee22146cc82ad09c2))) (q (q (ReplayFast.packedGroup 6 0x115a67cc9e9014600bc12a4cc5872621da520ce9313cd04ee09d89e484af279c12b89e889f7200c67c42b5856a163427d8cc48fe327b41d08a4088fb11f43f8426f83b6053c1374d3d93de14d4496846f1c75276e4708cf493b327644ed8d211a7933962b68ce484eb201430182749d7723dc6ef4dd78b6e1bc46eb4db588b202ac1808db4999f0bec6678179134d188e2bb86229d7303ec08b4eb78b1616444fc4eb580be11545144eb38cea23ec5be4d498236028408c40af815e35225f6c87b17d93ac6612862c9d5f27b42ed8a1a956723843378ab29bab37544f44ead925a2aa2751c9eb0042008c75149a3910a0e9c4d14e978046007474b4c7585fa31d2262c021004600742a684c4904718bc4114eab928e2af44a24c438bea310a646c9ef0ada11ac014409d93ca262c04e4c7798ee32325cfc9ef0ada0e4c4ce4b538aba37ca55bc73d193501ee0738b93156e2df2016c9eb061215b403d802c90d727bc1c9886a817b27ac69788b516a5027647285f5093e116c5cf402f813a02f41f9402d88fa288c017802d06cd3aa642b8da69d4f27ac1b78369057e3a52752c7c30f4533263a28cc89d4711441464ea1942a384a74fc15903ad3a764708e9b8c821a8a626c553003e3a0c42f4ba793362e9c4d747fb93d215cc3fd407d80fa0e4c6264e99933625ea626cc4d13d91f6e4c387da9d2f1c4c17783209d2b0c9c30a4cf199e227ba749c15b03b6285a30cc8830c3104ee02281df0ded04de09b813b036539c63d58e709d1b3a344f3496f92de219a6a1c7af1a8517ee2fd89e491bb23744fd43e387c625fa6a1c7231a853a465f2860b18b5255e3828957123e251a747c9e700be279c0b08e8d8a1a187269ac72917a9299e0af8a6689bb24b426e8d3484eb26fc13a8c6697ef304c05c8bf6803f008c00f89e5029e28546f54e8b857e0cc2744cdeb03be2792743c50f0b6503163058ce6816b27b46068095016a0312742c60b1cf13a0e4c6898704b13a064f58d311956277271fc9eb1a6232ac71f4e7f80c20afc30e4e7d92e20afc30e4e7b91a22adc4674e79930a21b24ddcbd51c5100264dd87cb1332002249ac9350b75306e15f8c1a8e5f097c3974e7782aa01a2673c99b12e10a364f5832519cd05b6070828d01ba2a744f7402f82da00bc2db4e7393ca13e473989e49ceb27b43898bb89ce721a45158713008a2a123a0c8eb0e8139c631e86a09cdf18f42de4d0f80a6343a736c45b0b7938ae71589ee9cd7262c731470b8a9a1c2a64ccc050e86378c0f4433d83ca0cf209ec54d072604f229fc4eb0a0e13a209ec5730a7d04ce09e8133142d088604a855b131a262c4c28b1b05e60882198c9e703be2d62176c2ed066117ee2fa85fa952727a43c58a92962332642dd428d852e0a3452c43b791c21eac5d18b11076e1c9c67a4d739ae632ec0d64c418bd631020dbc045036d39a65ee8b1a895f153444d82f512b212ba733c2bf1336298a67ec2f319f939964f6854d1615195e4f4815f15f5036e06d86569b83053400b878f0a9e2f721fcc3930e260fe2641ca9d0b6e1bc4432c2eb1b811c2e2b6870a8cb3165c32c468f93ca0ab450c46039252219206ac9eb0c8e2ba43018c82807b035401e868e942f279c0ea8a1703ad398e391886c9cc3358c345886c9ac724a44bd4cc98e86358c0f440d98412036227fc59308ad0c3639185d51992279a172c30d05ca13fc22b4e5f80ca05742dd4e5d93da10dc2074e5b90f6361272cc2191aad395e376870c979304845e44c79812e31e25a5c9ef0cd61d7a39dc73d1695026e044809b0e7539562a689ee9663014c08b465d82ca1972518c2ad14610cee16683930b2e114c19d8b3088e716dc2398d569ca7346415f89f28fa32d9c3e84e3b933625c271cc3d7145129ee4f78a7b0a71131623585bb098a38ea713c9e51a322a1451589e69c0f266c4f543558bf20d544154db993de11bc2cb8aa89b5b15cc05582d702e6043c04085ba9b1f1b843c94bcb8cea24045be45ab855a16aa485cbcb121535be17b8db89abf05e40d184a2998718d43504829905220b258ac2bb162928e62b08a38997f15cc3bd4cb593ca05440ed868298e3013c2db45f38be627ba57cc8ed15f227a2525c54f041218ca445c453197d184e3098c2f019e2dd46048c07149630c21cbc9ed072e222a1bac37513d5311e3d58d8e964f32d44f44a139c0e27a219eca1313cd0cee19e833a8877060c21d4a8b90f6357a3d4ca8b164d1a3e0088cc2833f067c3d446638d1e198a22dc45b13c90e061c089ea95b738e44f74891912227ba474c87b1c4d080610088e88df70c6c37d4ac3862231c24f9cac313cd26be4cd8d6e819321ec064487f93e627ba266c4cd13dd051e00781468ce319c44f547ff8ffe27ba36ac6d5135d219e3e38c4690cb21f46d64513857e144a299c9ef10ce14ca10bc3a1042d1e364f488650ef11af616a86bc866f0cdc56d42738f1a09ca13ac87f04e9151e18a85469ca302545dc4e4f803a00640f44b5593ce060c5aa4e4d93da0bbc1fe83c29c9707f42128d14952326545484d5d8d3a0a746ae4db78bba36da724c98d10d1118e50a868284b7118c12d48e9815223a258dc4ab163606ca457c15509f222ba50cca1913c9391e2ed83c299cf1b6c1b8406583aa0194673437193d60dbc50b83709c8b) (ReplayFast.packedGroup 6 0x19d45be485d9362263a1d4c4771cb10cb656b89ee807b0ca401e422b875208aa188c31113dd0046008832c856b110415a485585fa3a5a421c00f1b811bee18a8ac2862f0c5c37d480990fa24820a3c195028d1ffe47f8bd511b11f2e5ea85708f67273c3d946218fba18823d9cec90c411ec61cc86ca8f4f1804332440993d231a44628c7683ef1ca44ed41f5969a07d40fb84088f4b05ec58d408181420204087478b855a1eca3a4c99b117906fe42a81be8e5f279429286f9188616f2373c8e50cea39ea348c09b0b75073e30d82bf13ce073c5218c1a88bf279c16a81651c090b6e16d845f1d0d13d623b89b2837f06fc27a413f827e129a341c015001a1e3c379465f93ca052c0c08cd50a421a0a019c13f006516ce2d989ec8caf2fd43b281128c8f32d437e44c58a9a131467e82c08c4f26342768cbd104916ce1fe8bb48b170b1416d8eae88e714142d9418d831a11ca069c05f01a511fe4f6838f1c9905160a2815908fe24622b3c9ed0726322229fcd77116514be3a587a51d490f8e1f185ce8a4b17d4241450393d21d2c3e3864689c734dc42e81c489bb189c59c424581420204089406780ce091224acbfd13dd122e0738675053111864f783a7183d10964f68443141110864f7854f06090eb64f7855310d50e162db803f1a150d9e00a80130b32371a196c01505d63712168c9ed011e0b42193c2cd1461099620b841518dd0956196859509d109460b6842a84630c9c0cd853e845700540098230844719d45d14211951e1a7a052c0dd014908064ca898112f9030e0b680c283f31c4c2dd8c7507ed07063c5826513d106166c388bf1b11047e4758c428187166453840bb91e210cc2bc40559bfe1872028c9e913de15cc10180510a16279a028c69116fe15dc40487ab0f5e31ac3a489e91a021b2c0678c6316ca196c00589cf0d4a030c0c28051038235944f68a99053a01544f789e90ae6080c61f854f09c501565bf857700aa27bc4f4854f0175036e69889eb13b227746d787c0817727bc2b9820310fe14dc4428aba80ab27ac4f489ef1b6a047c4968e091aee27ac22c89ef13d215cc05582031c6a14942978baf19d605cc6068de90b763a0400180550e3e02ec4f485730156080c45082c9052a159c2c685930232095466581f91926019c37b821110ad02ee64e80bb14d6036c6c48c7d1c7e2eb420888c710b211846ec865f02aa121c245825d00d2346474289710b22162c75b82bf03f20e1208fc9ef13d215cc0558203059205b412a811f075a12541118538838327ac4f489ef1aee11642b980ab040638d414e83930aa6140c632880b0ffe0d845d78ceb10ee3a046f481c100aa11644f480ab053a22841648797052a16342c98119171e019c26e86f68383100c4f48503193a29ac71f89df0176359c1da8d268177382464e8a6b01b638fc05d405190122a641288809030a27ac4f789e90ae61eac101829d074e392c115805110122a64474405193da154c2818c650ffe10a420e820103822a0c02885ba84a323fc5be422b93d227bc2b982030a9e14da0e0c47513dd036e06d8dfa830b20243d887a71532061448489ef13d215cc0558203174227b44058361125a279c1288afb02ca266c74c81c10c922ac445689b70b4a237446c418593de27a42b9880904062a641b3880913de38341d389e9045606121b3c9ed0726202c3ff8361125a240c4f3865719ce34645be89e90dce10942148b2702d608044b0422b93de165411540c39b32030c115c9ef13d2080c68a422185e216ea0e0c99f0f962a92061c0c313d220246cc89ef13da165453a818513d610a421084250b16164410180ab0ae6279c16b872f04a6017c607811906d614046498427038229920c2c9ef13362fbc1e781718a9e21fa061cd9913d227bc40487ab04060a741cd85530a0608ac2ca8425084210a405283670f5636644f7859508421094101829d0aa6140c632817113de36642ca839b0852029411080c308ea16dc0c289e6844334641018d2b1086279c4c68d4b14ce0614576417182e208821b3ca65015615cc43f86450e2629bc0b5805113d6339c4f381890cae2582115c9e913de36641cd8a8080a3279c32b85b7030a01420b8c2bf1336186c10e836713ce241c0b88a14844323fc1018cd1110e2224115865f02aa182c12480350441210e47f8e7919a21c9c69a480993de27a467f829d108627bc4f482130ae602ac33480e113ce195c29386f110122df2421c02b13cd1a5606589e90592084c6c680ab0ae6116417e8ca719f2210c2dd4691912a27bc34886950af230d44f3489593d627a44f780cb0592080c348829d112a060c4f348959162225447f8b7c912b1164055857310862fe46cf4843823a015408c474993de225460487af180e279c5c188428e6b060c3a4472b8e6a1cac4b94895912a27ba3b8c3f5134e02b42be8770912b2dd444a862d183a309244acc310bca225439a872b10d922562cb88950aee2dfc3d780cb1646279a764caff0fb93a4e4f381831d253b1e33a8d9c8fdb26143f6882486eb27ac2288374862314e453e8746818b0c5418880c49d8b11744818a2886ab0bdc1aa413793ca053c09b82329d87154c4f74c65803200846324e518e2639442dd4ec193de0e4c4468a8118d13a1655d888311023a1275fce93198b15cc6624ebd8a1e)) (q (ReplayFast.packedGroup 6 0xafc45e8dd91cd630240b28de91c12359c4f688b5108223d442580d11a5e24b44ee871f13c2271c26c835102cd136668d8cf3189e35fc6c88c3307fa2f041ed8def0a7e28140e289c51a7238046918df709961364430423f8c0a167448885a30d3617e41418a84833f1eac33a88f100c20b545be86c101e6070c5bf8c1d112e39ac2f28613161230245ca8c591c22214438882bf1c6a39ec6bb85af1b32002c4e788bd1bb237a40eb8e0913da359c0cf8a8113d9067e4f48c69118a1f0c63984df0d4a067c4f682bf13de15345be8165108223d406882091859067e69880db0e3e067c68d8cf30c0a167448885a30c222eac73885b10b6a3b0442c8873047d13862be8a9d1321110e2fc85ca847f218436b40f381e63ae20cfc35906ae06ba068ca9112f6250c4a489890b4d02be16a8061030e1c44270807f13da02bc33a8437086a107c20d841900c20b540c3871109fa14145248a4513d21f1c5698117033e0432057c4ed00c20b543f489eb015e061c44b8711057e29240b2807f11e227b433a8b7d044e210429e875f0afa250c4b6827b104e103c068419f93de14f43af846f0ac20f9405f8a2d0ed6190c0cf41c387c2070a068c5f90ded02be03082d5030e1c44270807f13da110c2198441087a0d5c1a8806105aa1fa44f58187112e1c4427e82bf14920594478867501a2247c05740d182ca27b433a82d500c21f145be845d108227bc29e80d10a9a11bc2be8a390bee3aac269816d1892391408b40af97962df442e8841015e2522113c83711a105a623b8cd482cf13e4068854d0bee335411f816702d2145c289407f93de1eac33a822703b601fa113c1830c8e17d42fc8a85044e2a0c030879d18192a0e0c186470bea17e427681ae82ef27ac437817708ba2a9203fc9ed1456077c47282d500c21fd4594854d1cca2a0c3508a150d5a049c03f8db1021d307e4f682f50a9a0f12606c9ed05aa060c38882bf006a1fd40b680290ae60f2c1e989e90f8e04325fec9eb061211646484bc391ca19d416a80610e7e1a8c35681230196045a44cc2130f411fa60c387e89017080c40546478f3a27bc323892d030627b416a87ab00c22f0c53e88989787339c4b88bc313d522660c182d502da16aa323c9ef1132060c4f6867505aa1eac0308e6b11ca21b40b680290a9a26342b98a8313d21f1c08b86471b621cfc57383d316512f264f682f50a9a0ef25e1c2bf0a9a03b43888331161628ac594873e913322644f644c1897e130402a4a51815a2b9a4b1c00502ca383a241c32f00b216fc16a845314a2331c2fc88e50d36120c34c851d0d6a18d46e481170b7227a437786eb10021f244fd836512c60b025a8c99b13d62bc4267417982de05e41f7417182e227ba272c92d1a3213944b84313931a25d20e8c313062a074233bc39b086619da374c1231d391b8637088590dd21e4a4cfcc4f16a2267a5d6cd7f178627125d1c4e318412e3e1e28a1b077e026447887ab0d312e264cd8ce09707117447d80ab02e52db651c89a696cb1c9c4b94b578f56330a5a6c1df00ae01da2a1c5610a86267259cc40918aa2bfa598c16d18212c6e0b68c10823f279408f8e6c94e71eac74d43ef87de29cc1fa4aed8b72182c6474ad7859a32ca52fc59914bd1a5e372863d0d2d2b0e4728b56956313b46a54aa5866a23424dec50d1461081e4cc89bc810f037410380868eef2794276806888bf1ddc22f877489df27940c384ef04b1095627782548c9f35dc32747e38ada1f8a4d5ccab1355263e1208a8f131d09861308de69533313c4cf8a8f9a4234e253ac9e5055a39da321c5f911ca084202dc05b0c8529b63f385b88b370cd4283859a94d71d042dc4a6793de15cc6944a658eee29b4107499382ae1c0c2a681928bf727944c985fa907b047459841a7907a20b20d0ca15034e0bcc0d084a2899f0afc076836a83f70ddc13484ce824b1e0409281fa93830e9c4f745778aee270460e862294bf0394166829880ab01544f34a3384ca28522b7c57d0ade25322b1c5630ad60dda19ec33d13cd23b63de8ce9121212ae47684aa9463279c02f82cd01d90ff63628ca0867b10041fe833c91df0b5c5c4440b830628ca202ca15080a102c63744318ada0c2421841d191de1ebc0e84a0993de15b41b049df8bba25724ecc6f108410b9671082e48c57017c31549cd8fee237c41641d593ce0754388815d00a61c4a4dbc8fb11122332255cc691a8d103e2fa88e5104d02ce4f6838f081e2a0c05985ba894f12ac52f84a687930f241e98746916f27a463588ed18e6137a3a7ce11116d0e661cc89c1183a3162135c9ed0fee26d4135874e8f6727343d9462190ea23744e784090c4126ce1c98c4c93633afc4f345d78f62175a4cfcd5316d926566a98bac931f354c4ef497d9aa22eb2490ca6b13b124665358d3e8f831f044ec465b9916196a484cc8b1939184e3098c628017184c00540cf819e318246ec0cf18c521d6067800a86f30de443a467f86f2317a2bbc5770cfd1b2e2bb86ca87330e6433f48bf979227b23b8ca270ee10c9e0c1832689bb256c26e48b19ca227b244ac74b1d210ba63918e2685cb397c4f34015802a0ba2170c2e105c9189e3998c8289d713b4643419789d6189a0a2c19702890d9e10d836690fb266c6d9486586462192385c3930e1501f61d3807c90d7) (ReplayFast.packedGroup 6 0xe4c2a1802917b20f241f286db183e2ee450d836911e205ba0bcc02702ce02bc4f682d500c236e42a681790f8e22644f4417993ca1c8c0b68179130e21b20bcc9e50e4621b44c6817913ca1c8c4f6854d0726082469e417993d618ac0bc892d15e905e605389eb08b22e144f682f50a9a2f640148e2b0db60f9410c873306e2279a0b7c0990a021dac543416793ca1c8c3d588e50df217d44c58c431786116c737408181022792068c3cb07a60432057c675015e1f1c36089e914ce040a057c02713ca0b54030816d022e17d405440818e0617ea02cc9e9015615cc566404b86be02a2013c675004e30fc4f74027804e19d4470804b0d5a1f1c360893d13d202bc4f7404b93de009c47086751b62018416a816715a605f403f864102de18242ce89110c1e1f540c187ab043e16bc464804b01a2020403087ab0cea009c4708db100fe19040b786090c1e1f5416a817d02ce087c2d780d10f86012c46485ed0192211c42088f5117a2fc457985b90c4a18c40bc847508ee256c22985c1153a1934056805915cd05e60568a510ede1db445d8ec5085233b42a7812d132215b47558471021612b42de8179102102064f5808113d62b4c2e181b916350206735822313d6011c27c832f064a35640408626844708fc16a86250e3602b42d18222847f16e431d80010fd618442d184970b42167c49e889f1c4620a45238337131a197c2db4223945224f210fc8e10cea36c4569818311b217742e1816d022e2e140dccb5117e1067e4cd8bf082cf009c0be867511c201fc320816f0c1216744888db103061eac0308abb08da234473d88810c16059c2d7804b178617e40cf859305061634542840503c2077450a81b9108e0c4c50e41b993d6184417e85c916d9067e16a816d0b5505f66ba846f155105be3d585eb1785059e3d585f5178503464f486f51a3a147467640af91c219d443188d08153238433a87ab0dd2088a040c14b123501fe1f083d914e5012e16a80a1145222ec0938cec808f011c0258ec6804f27b40138495071e2e5a013c7ab0cea01fc47889ed010210dc0e18435083e10b420c802703ba078403080a913de28e405787c71a5227a2054c9ed00fe020421b87ab0cea23c421a841f085a106c20c80271456290c0ee81e100c227bc51c83f307ee03440b386ad0f8e1a6c4f480a10bf202a450a85cb05f61d5c2db416793da28ac20c81dd03c210d421689ef14720fdc185841f083a106c52181db03be0b545698b85160628544f4817d02de05d40b38d6d0a6207e45488ccd17e22fac262898909062a72057c2d5170a2c0c08b86bd142a27a400289bf015d059e4f789ed085a11cc71e85490b1208941df40af8bbe05dc2de40819b32009c0ed81df00fe23c44f684031ace2c2433a8c1d00160b543d58061015e346c4f78e3502ce2df45cb8e7b08ba1b046bb8dad172a03cc4f48c6919ca1ec40e188c5184a2744735862d1812184c62c8c771c22275c63984df0f821c7c4f081b9050a11744f681db03be1b046728de91aee16bc51581dd03c2100c6b382d500c21534403819f0c0a167448885a30c221a842e4809914720efc0408520837339ac6f486751ace346c6348c1d001627a446289d10d822e543d88c250c5a184c63b89d7181231647088c7309be1f0438f87c316fe35dc2d78e091c6a27bc4f6854d100e06e44f782090f3a34f20dccd310c0a33cc306859d0afe24442d1861117562d5c2d885b50b423b041cb887310c2147c69188291a72261470c419f9c1222d46b6884b1bb234bc4e38cf313fe313c5d641778dca39c20b3c07f11e219d416a806111a21b040b381b902da045a0b3c07f00c20b544788027015e27bc33a8e7b11a21b042d781df08ba076c6d689e90f86067c1658293056e27b45158a4302ce0bdc0bb8675044e05543d4417793d6141c0bb8a1502da2e120cfc45d13da076c0ef8ce51b5a27a451581dd03c228e404083f7176207e450a817505fa27ac47a8af710ba247c41782c082cf0efc5c785f90bea08a450c40af93da009c51581dd03c2076c0ef807f11e219d416a806106a20d5c21e844113de28e40b389ed145619d4057416793d21f1c0b38e7b1b6202044d38a1503f205d445e81550951059e0ee81e113de28e44f681db03be0b54468845d02ce163c53e85491cea087c3a3416783ba07844f78a3913da076c0ef84730a9239d410f853881a3076c0ef856519b102be73d88d108ba2e92013c07f11e227b433a82d50f56018405781830e22225c0eb82bf02ca22f40688419083610dc20e841f086a070c4f7854d004e27bc16a80611606295468a86ad08ea28d4221869a804f27a43e38a5115a6045c0868b850f0a009c4f489ef0a9a05943d58167125a14c4616857d07ca02fc3ba8a2d159e1f5c2db87fd009a172c4a28b4506aa12b20b3c9e913de2fc4548897b0ed22624107848309c1009e4f585010a1e009c4968c2d17a2150405f85b70ed6190c2e5402793d21f244f787ab152225ec3b48989041e009c2be869b132217e46638a9c81a3307400580af00c20b540c188971cd6179430989cf0e2230240eb807f11e227b42018b090cea1eac6cc8b7d1cf61b044f78e35172a3164708885101e62dfc0e1819f050a0b640688b7d0d82117416a806102da2c0a068c9e918d223143e18c7309be1a9411f8c691aee))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe03f808980960224105874b152d022601383fa80ff27b402582090e15012e33a80270112030c0258601079236da025c0270112012c4f4874b07f623ac03f806101ca114c52882df01222b3a061c04b01aa27ac4f4874b0112009c1fd89ef0ba6030c19a89e4818717b44f4874b0c320f2462d83c7122e030c548839081ab27ac06a804b13d21d2c04488eb00fe009c4e480ad05be024456740d5809627a43a58089004e0fea048c9a90792316c1e389170bba29b2025c9ef00960244044802700c228fc47586410f5638344688abb0792117468e82aa80970244044802713de03542cc88eb1c1a23441fb845d02da012c5f340d5811202444cd82131a2a2aec1e783ae818717744d640918cf227bc013808913d6024441980c31cd6218c4f24091804e022473589e5012227ba061c3c907a502461c180c307ed022604489ee8017002c4e889d713ba1c7c4f089c716fe0e3431188591c2227fc63989c509be024205fc5f91509022633a80f30b320222059c6310b7102264f68393011214f4044846f004e10644f4874b067202cc2ff8503151a03cc2be8ae91c361ff44cd896f0e1e0b042cd88e50b0a065a044c9ed01121534079820908c1022620c89e9004e0ce44cd80b30a0617fc30080f30e9627b41c980610afa15a42b08ae901aa386c4228179017e23940028d43122e319c4f2848112f6060c0b2898d075229741b285f9026a28ac71e8a150fea09440448af0826b075c13c86f6816704d4013841913d21d2c0cd80f308a627b419c839300c205b4166811714a20b7c3eb853d059a27b40598354826b03cc22989ed0a9a10644f4874b0726009c030816d059a045c5288135185a14c414580b31a86279209ac339083227a4013874b00c203cc229816d14a20b7c3eb82cd170a045c4cd89ed0a9a0e4c3d5897b131a262c4f28183043e0f040598293133625ec4c589e50306263400287fd05821614472882b0bf204d413d846085272b3c2f88292816727b42a6857d0ad21584551816503ae076c0ef80b281e710644f4874b067227b41c980270f560184472841d16fa1f7c5cb87a308ba211c1e3859705120a0c14b8ae71cd602b416f87390a9a1e0c079863509b6245c548845a883b36e473589e502da060c16685aa883310642cc8419067201845be87df08ba0a5c20e441993da153410987a086730ce43a589e9041627b4683843f086a0ce43a589e90ae627b4105880f125a2bd44f281830b322bd43a589e513d227ac37387e10512106474589b082df27a40b7443f886a0ce43a589e913d60a5c069443586721d2c4f48573041627b41c98b5a867310d42cb8338886f28c43484391920a10da19cc9eb086a009c4f68d4313ca0e4c1c8846f102a0ce45a54435886a166421a89eb13da009c3d586e710d619d44728c5b119e06740b682890506164c2c6843f1cd6279422e88e50cea018420e89b10d5e077c221443f93d2009c62d87ab0cea05b40ce8e6b13ca117447289ed07261534239863508ce0b7c39c87870f0603cc3578b570d4616cc2fc8a8505d207840ee8a53143610fc59b8a3908e111ce4f6854d13d2009c62d83c70f5619d40b6819d1cd62794472839300c2182c48b8a9108b61abc35d8905086e0b7c4c487f90f0e358c3b182bf1cfe1a840768711066205947328a2b03c207742b38aa3166e15f423841c38b9228e40fc40f3833a2794030848f170a03cc0e186990b7a17e40028b3c88e3150c242858888b715644f487ab004e06744f2845d00c2123c5288b8501e60b7c0e18acf000a28543888a85057e17e428a82c10d3626243bf86ef0dd6169c56789631545110e1268a850bf21a6a21ac16d1cd627940c18434817f17040bc8b670a9a05b433687ab1cd627942218477075202fc4cb44438b8216dc0068af1066e30ac31a85f911ca1a6221bc6bb1d7510d616685aa885b27a44df8ae888531e7c43643c190420f0220fcae50f19107616b8b0282df0b5c0b7441b900a266c4a6849d0c9110663cf897087f7316c1e383f78cea0f245e343cb8796231426f43e1933600d468243d993da279415a8c1f07f60ffc739828305523af45fd43d38cea040c47086af14e60d7c67a40158726005c23a80148797384445b43c98ea21c9c62d4335866a165471640278f32009a1e0c9ed103e10cc17a8b9b0d3103d64f6843301e90e5e0d184ac871f28cc1e2435d933638721aac9e50e6e262c4c9840e862723943ff42fb930a1cf44b942ed8976334a16cce291b9e221c1ae42cb9d5605940e742b78d7a117a05bc2f50a9a02da149c3e111ca1a6a142cae3133d088e1118c72847f348c068422993362a82111ce11193219fa07cc7431a8d03d64f682f50a9a307c05b8a3281e727b407980f901ee03d417483c0843f32d408e80cd1cba03d408b41b9980a26aa0bec9e50e061cda059ce3d016505e623a82ec82df114c4f4821512b62c0a0b3ce0712f5049e0508127021d034648c8a98815f076c74f402793de02bc4f6802713ca19d416a806107261c8c0b381790b32165c14b8593051e163414a80d10f8e1b044f488d111e2307c0f28711057e00d468240d185aa045c33a872310da26344c3816f13da0bd42a6839305aa266c01a892f005203441148bb882df27ac22c862b170a029c0b78477006a1ccc267416f93d611644f682f50a9a) (q (ReplayFast.packedGroup 6 0x1b9c00541f783a61c440b282d51545078e4f5800b00962e2206ac7ab0df6009c06a41d18b2215ac16d41339b1e1b8c370410b86f22182005cdb9001503c633a8723013902f621e8c1e8153029c31540899a3627ac69788b501e1020e69180bc806b078c380400b9cd6002a012c7430e8a0a4a005c00b006a0b1c4f28e9313de020c4f683930ae6106401289e5056627b41c9854d0b662c32012c7ab001600d416389e51d2605b4069818313de084c04189ed072615cc20c8d2916b61f842c9858d050626c40448a850bf2009439f87d315d5028e47b88db11a1022e6bb81d08113077c0454083810627bc00585731a5200d4044868111be040c4d18695070624f435983f6805f028c0178c0e811710143bd40898106002c4f289ef0112218c0fb40898d0227bc2b98d29076d020e01a800b02da034a005c00b13de020c4f2820918d9020e4f2818300160acc01a816d13de0a2404189ed072615342d9854d049a017c22c80a91a921ca42dd8e491a55020e041808913d20a6c34087c70e96237c55d81031102241447b860b17be14bc69587ad13022b9440e89fb13721de43838cf50bce386c08588c081072794005803502da02244f487c70e9627bc1d38599066e020a005c9e51612302401a816d011208940458e3513de27b41c98c8d1bd204cc005801513ca00c4193413393de279461a408b811208944f68c8d1bd227bc2a683930d0227940c1803502da2c246048e350b321634141800b002a0bd473983c5171e2ee421e85f91a5a2a141c281e103ba01cc099400b9b322dd45bf857711ba10244f488c518d2307411289ed0806359c3d586810a061f1c3a58e091aee346c4728b2b16fa1f7c48288f71a62022c0058dd9123e09e45488ddf0d7d022e19c84a10b0e386c39c84010afa2ef2041c2b313d227bc104854f02aa2b6c045808306b608da174c48d0912118a0fbc7c710ce0f240fb422593d2219c39487c707921eac340874b053633b42ee88e10c16245c36988d90fce2b3c35482de83a3270c0bb8d7e838735dc4f889e11afe100c6b2823e82ef25f45478994826728e45d740f78b223af2057c30f0ac23062054c45900be27946a48a15160e2a143888151015e04cc01d82bf195a22f44bd892d122e389456f408993de27940c1816d059a16ac01a845902da017c1668ae7014e02244f7828313da0e4c4f28183015200c431383d906b234b2054c28313de16342cc808913da15341c9803508b2017c0b68ae7015a0b345c289e503062cc433a88e510d602a407b8dd9123e09e445e8e7916762a444cc879d10ae1c445188ddf03c207740e140f7811227b42018d771ace30245ba887513d2231463489d1172a0e6446e84091a36275c4f28b09183a31647088c7307961f0438f89e113de16646cc89c7050616342c98c8d1bd215341c9803502da116402f82cd170a060c5988e351c122dfc0bb858718f627fc4e28e011bde2f046198d911afe313c11f8cf310c234c444688391756055409781310f522fec17b830f0ac20ffc2598557044a1622054c0fb01ee16cc1a9408993de27940c1816d059a16ac01a8459166202a42fc867500be05b457380ad059a2e144f2818313de164c2cc858d05062a142028a15000a0bf44f485f10bd630fc5678bc7134e15f43a6406797561bac5d4403593d60f6c033808900ce27ac1ed81d101960f6c05580670e4627ac4cd89ef042615cc694803512e216041f089ed020611744918a250de214220e8c72313de084c2b9843f0b3216041f0819f03a227b2044c72313de084c2b98d291c1a0f844f6406787b627bc2b989eb011234a402587df13de15cc1098d2913d6283c5ad8283033e05b44f2818313360b1c05583af00ce19d45e3872914fd019e4f68d0507c224b41748beb00ce293a044c3db13de084c2b989eb1a5211ac68289ed0cea02240cf8bc70e5229fa221c3a7072638344f6443f93de283c5ad43fd922e08542df86f087b70ff439189eb07b627bc2cc8ead19cd0ff61ed89ef13ca30d21edce6b07b5074632088e103a22f1a1edc9eb033e36644f488c518d234bc71a8e091aee27946048b0916ea21d44e881830886100c21f8d1b1ada22d46ec8c8d02da37a43ef886b172e012c60e85e5172a117437d88dd18b217742048e111ace275c63989dd09be1c7c67989e1189e271c6bf8d9118662f041fe8def07b6281445989c5038a380469c8df71bf2348c269896909aa259c430883b111a2dfc15685d8887f110c4f289ef09f2116c21f89ea88b70bd40088b3f09ea16dc1ca444393d6067c4f6867501121bec5e3443f923e261474c4435939a20d4081441d80a6225a14bcd2f13d62b8c14b4419814610045d743fb93e60afc4b843d399f21b642fc86db169a16ea1e0c2fd1d450ebe1d789ea877727ac36f894d1286127440d43af87e231421c8c7570de10dfe15f8cad12f50d966928d3909c50d5665f840708090d4e4f28a53150907064598cde804732040e08c7e8043008c01089aa86730d3c1a984a08557006400d89aa852f22d46274293995207a2145c64f07b509e6471885c81672edc059425587261c4c5d7421f986638d434241978d9227aa09ac37f06d103ce4f4874b0c961e0c53240b397aa02ca06ac3c707761e8a064c687136d030e5db80c88123061c12a407f80fe012c2b682091bc1) (ReplayFast.packedGroup 6 0x66e0ef81db03c207741aa415d82ba131c26141979a12380442989e316e2271c6ee83f71bda092a0bec17d0e4202e20bfca9d144905f605c872519ed055e2cb8e1682470f341b8411d8f9e2414103411b8a8e2d0a08ac1e516b21c4a079c8811099035e238857681ab382442940cd8a9a38da064c19b033a21b2063c66916f9030e0ca86268173262c695400980122b444f282cd019602e42cb898b10da175415787168173002416680cb0e5902ce2e78491157102c6190809f882a105c4fc409393ca0c5c4728be50abe39ec2aa8e30811b30cc61c86cf14063732042c38b18f6116a03fcdd907b5007643781b1178a12a2004c67900160024213800b0012007441989eb033e01fa00ec01d00160024042805f011a27a44df871b0e9621ec3018e5b1576182c22e88f311fa039c5f98bb710da25c4100870713120afc57282b7046d023600e8085001627a44df80090e361d2c301860b10da26244c0808d11e623f44658ae5059a14bc75a881d113a27ec05685cd0f0a24e449d8970811b002400589e90e36180c305886d130226244df887b135a1a2426d82bf13320b3400488df08aa033402f89e90e96002c75a8111015a048c22f877f0c3e24745724085801600244f5819f00ff180c061401d9cd62792004c01d064e002c03f868111fe2df44f6807f0d02002c4f788ff04f62794046811b0012024c00e847708ea035c19b8b5d153a02c447280850e2a1f1c3a5866700160f2406a87fe811b00744f7846b03c50026005807f11fe1a040be89ed13de153400e892d04f62794059811b0012023413d818313c9023604f8a1b011a27b42a6833715122a72046c5711cf622244438b8d0c16023427581a9153a32d42df805d0b761f2c3a98d5f058e055c32e8e7c801327b403f8681001627bc47f827b13ca0074059811b125a2a4400489e90f8e194c0f8805f013e02e44f6854d1512388a05cc0a31cf6238c6ef40b38d0224b44f58d5b033e3a643ff8819032d01fe4f7801d00fe11ac0f1847508ee031c02f8115003a27bc235845903c501fe4f789ed00fe085c419800b13de007454e85bf125a27ac0cb88fb1336067c74c8bd50d7220645db88d880ff27bc4f6839313da27bc2a685b3001627bc4f4807f04f627944f6801d016624b4064809f023a1a2402f89bf0e96153405c87270f3632145ea842d0dda1f942de80030b7632d44c684f112f60afc27b858b01d902e63438689019209ec4f2801d001627bc03f80b300be27a44df847508ee031c49684eb12e232d405c82bf01e504764f6800b13de153450d827b003a279473d8b8d011a2a7401d82b314562a12064c27b03062792059c0c9001501fe4f4801d001627bc23589ed0a9a24b413d89e5073601fc04f8a89153a0cdc4df89eb032e20140cf8e9908360314386881719de02ca04fc2db13c901fe13d818313c90076005807f11fe1a045be827b13ca27bc431801c80ff0074419807e803b27a400e800b0e96027c00580d50625046e1cd8bfe803b27bc13d89e500fe007419a86e7001502e600589e9137e1d2c13d89e50b7628540018041171607dc44387e5023a09c42de401d82fa27b44f7854d04f6002c11280b90d0e087408d801d05e6159a08dc00b02fa09ec4f689ef0a9a01fc11280b90d0e087437e80e708b2304205cc2250236093408d800b04f627944f6817d00fe39ec11289e913de153402f89bf0e9605440ed8cb5131a21b4393872917aa233422e821d0ca20e5c05c820f0f0e0e4c47383bd1766124c0bf81c91c7109364f689ef0726002c73d827b13ca27b447389ef0a9a0acc1268b0a843b32d44c6886d0e52245c10e420f841e0b7c0b282d5142d089613d818313c9046e13d89e513da05f403f89ef0a9a27a43a5800b08aa0e6c08d822501aa2f940c18917086e08764f28cb5131a25ec5b282bf043a2a54721443785662c1a112c9ed05e60892064c9eb100a23ec4cd897f0506032421b407f80160a0c4f7848100fe1b9c005407f8b2a01fa240c00b13d6201447d899b12fe0a0c24089ef0b3201fa240c437019327ac064899b17e223ec394860b17aa245c35c8d62886f16044368819044d0f6e1ed8b1710a60ea421b849a88e731ec19d447196823ac21ecc64b0f061d3219dc3cb1af6271c1ec833a84f709ec373800a85270e645a0829288b727fc627845a88cf278462789c715c20cee4ff8c331ba109ee06689ed13de39ac689827b0675087e4f08ae1138e087a231cbd707510f861f08dd088b70ebc570843f89362b541d444378aa2107e50183e1099237a220ccddd07b50fee69789eb116a27721fbc6c514010f865e08a0087b72f046f843d99b02364a1e5cd7f13e10f0643a89d0876f21d44e743af9c6a21c21d4ce3511710e5e04c85d08707261c4d9435b81ba10da1accbfb13cd06a66a783fa834306a40d043138cd20c4a10ec4fb0b7107de48b8aec817308740fb402f805e27a205acc13017202d205bc0b713d90d4e1c98542864f11bc4f742e3937a279a170c2e305c10c3e1e089ea85d3202c4f74145841a051201ec18b07510036006803c850b0a1414b411d823a014c08b42db85e60ba2112c3971769046e06689ed0236024c08980b116b905f6112817d13de30d2149c5d70c59020e68d808285072e244f5427993d226fc2168e56846f27a43a5841e844b))) (q (q (ReplayFast.packedGroup 6 0x346c47286a701ee3024033800501b633cc69183071a72070c4e382eb027e2a1465685f9104a0bdc0a6417f83060ab40aa84f9036e106a0a6c0490e2104fe0ef81db03c503de47280b90bea1cc434c40b582fe279c05a89eb021a27bc19289c108b2153c02f82cd02da27241048599089e030c128846101ee0a942a5843907ca0a9c33d40b593d605fc4f289ef13ce02d404e8e6a821b27bc2cc810c825327b46b3840308cd019e62a8b95073231746348c7313d22dfc36580cf15fe137c32d806706f1048e6fb8df909961e042688129064102f65bf86cb18aa033c5ca839915fe1f740028356816b05fc4f289ef13ce27ac22d85930b1a02a404e80c304120b3422c805f0bea262c05c87210e4a02f44f389eb13de239410484590a9e039c09f80e104fe30fc5e38a9d0c4e02d44f6899d029a1b6c44d831f0696048c60f40bd970a1c5c14e82a7017a0d547308917135e0c2c08d40bd93d627b417a80bd0696068a05ec9ed072627ac1f483db1542140405e8508800b31545ca839918ba31cc5bf824b19d224240028d8b0aba0de205ec5db017a28e20bfc02913de27ac4f3817f1b6a038c069417f93d627bc4f383dd0b32279408687af01e1038e070817e81bf27bc06f80e30f1e2b6a1eecc6913ca0f743d780f087bb279c01489e511ca36645bf86cb18aa033c5ca8c0707322bfc1ce8d1b13ae17d44f584591aee27bc02f8de91a62376464a810d059a36e43ee8e0901b633cc4c580b90b060324390872504960c1c0e189c707ba36e470489ef041236644f584590a9e34c4073827f178e2fdc17543dd970a1c5c14e82eb06aa29aa175c9ed1ace100c1ab410d93de0b3410480a9188a03840cc8812805327ac01489ef0a9e279c4e482090b320432168c98b166900a64f584590051054e62a815284630ab439a41fb872622c20d1c4f50e65054e3de82d08223060c216410d87d60f7c29c409d8b2e08c2014c6e713d602744f7820913ce0b342a7805f00522e1408780dd01c20534313402993d602744f382cd13de153c02f8111065204344f780e701ba39ec54e88e111e227b417a8c3f05d600a2086c437021904464f5809d02220dec4f389ef02a60dc40fd89ef0a9e03740708a9d03450bae1ea83c283470f741f3899c822327ac04e89ef13ce0b342a7805f05d60ca4191841513de279c0738527022239ec0a388e111e216ec17881a3187e0f0a20ac43702190bae04e89e713de0bac20a81fa886f27bc05483eb07be2a744ce41fb859a27ac02f810d0b2616342a780a9018607ec1538716882b08242a789eb00be0374070827f153a1054717843702210bae4f5809d08b6279a0a9c45b13d504fe4f3814702a608242a780e701ba03842938ca5153a0bac09f417f81ba05fc293424b873231745bf8c7319d22424011824a88b727bc10482cd0152030c20bcc4501c2204a088c2090a9e0374070852716ce2a7420b89a4813b27bc4f3809d055a01ec015409d91ca27bc10489e7059a153c4f5805f13ca17d40888b85021e2fdc07380dd01c209fc0a6829d153a16dc5608699013a00046d289ec8223279447289ef13ce0b344f5805f1cf6039c337811108b6262c064840f1cc20afc0768711071201b41b482fd0b75116e2cb8b22849b11d45b3824c887f16ec5bb843793d61b6c2dd817506e10bce17989ec885b153c27c815502da0ab41048cb9006206dc11680730835109e4f58459083b356445842f39abe0bcc1e2410f8eca2fd4087441b855a05542a78209153a37145ee8221882a08821bfc37f0e2107ee1f581fa882f053406084a687d30afc1ed406f92be2d2403743d78b7601b438841fb93d60fa41eb837103f61b6a20ac153121a129a1edc3db13d50fde05486268187066406140a9859a037405443db81da1b6c483423188de08c21e6cb9315b904961d48bab17521574429812f024a38021e4c4f90a9e0bd44ea8dba877b0b244f78d05072a2a7402dc0e100b50e7e5ca8b7f10c2019c25a439d819e0eda1c5cde91bb20a145708c331a12280c4f7854f06ae0ebc2e2849b0716118a1cbc67515750e2e63d885917ba0a741c6436593b227ba1abcdd9050a348c5708d39186601fc6848ddd14062dc41d78d7b093635ac1d481c510a60aac72041bf9ac206fc4a8421d886608720dfc90f0cc209c2095c12b1925064623789e515622bdc0bd84ed02aa153c1048191055a39a20dccc21038a06e40df43558cde2c620c5c9ef0412153c0c589d5055a038456c80cd073e2f8a1a8c0e50ced0c9e627899f00420aac6c58ce8864304ac4fc431f86a20d5c252431397562ea460286e50b0d0c4653782fd08f109c662a880710b2393c13843078482263c1be8b4e831f31545bf86231a8e063a16dc87b1c510b564f785730406153c507831085a3137c255865a856f04bc09241f783ee35aa159caef155a335a033c06716a5063e589831f031d09ee4c58a9e821720ec08542719a8e2be4487424d8a4e204a125c83b06f108de07480eb060d08964f783931a7908764f6839d05a1085e2ae8d8a841f280c36a418f98aa243c5a981be831727bc104855b0f1627540c7818b153a2b02004c00913dd081e0ef82cd083908065ed808283ef0d9404141f1859a3a3a0f4cc2f186207cc0f481ed013d078e3c089ab13fe07141d7808b087d06c629685290a75) (ReplayFast.packedGroup 6 0x5f432289e5196e05540cd82ad1496285c1bf823d0472015c6cf411193de03e4074801d0b322da2085c9ef01d216640888c6913d203e447589ef01d2346c00e8d3113d6279c5bf86cb18aa0e7406786690216031c08e8abb11ee11b40f388811612099c3058c09055a15dc62e8aff18e6275c2cb8d2b183a26244c086230f12054c6a380db19e62184183815513de153c147829517ba0532085cd99022235dc63480f913de153c68d801d1bd234c44f589e71bb22dfc3658c55073a033c64a8db904121a9c704817d13ca30240aa8b09055a15dc5ee8c5d15fe31cc3ee80db19e6042c6988d1b192a2dfc3658c55019e27bc07c8db9003a05f4604857715fe1f74679839d0d4e036c62e854f041227940aa82ad17ba279c0c18b090cd22aec7048d9911d637a44f58dd91126307431188ed1a460c1c0e18d39138e04fc5428cad037d042e6b283270e3e30743118d47021604346c38d891ad6231c239411181f227bc074801d0b322da207cc9ef01d2166407c410b98aa351c0868d6b021503e600e866913de2fe410b80f913d627b42b980c71666191410182e90fc2153c07489e7058e16342c98b6b12f6032415f833d145d03e64f780e90b3203e2085cde91a6227ac6ec89e3138e244c6198d0900fe280c6ee83af16e2126c4d083a910a6062c70040f993de03a452b89e7003a03a44f682170fc219a44f78bf901f231a46cc8d77021627ac1338111018e27a43e3866911ca279c15681831496068457e898d013210a46958ac50f2e1cfc35085f90d522a1416f81df04e504464f784e714ae0ab4088410b82aa27b4201801d0cd223946b389ef1a3637a46988dd916fe1b2c62a839d019e32541568db904121a9c57e8e0901322b1407b8c090aee317457f8c730fba036c679871f13c2271c1c58ce900462be42508859025103e6472801d0cd2233c10b8d9918d2359c4f7854f1a3634c45bf86cb18aa0e7406789e5180e079c2fa898b188630a42bb8c95074636e417b8c5d15fe1a9c70480b9012a31cc3ee8c1d0e421a2c06d8cf30c46119438f810b01f216a20dfc5f9104906ce12e82b88217359c69889eb064e042a0d0c8e50cce05542ad89e7051e0ab40c1868f1ad218cc5ee8d270bf228ac50a809905fa2ccc39f8137144e15f43c881978f2a2a4a0c5cdf71bf2134c26a8969037d03a6074820913dd03a64f38a5913de11dc23a80e913de10ea09bcbdd026e01a45888d5c8217043408541118ab6061c276815513d62f742ba8777143206cc2dd81a105fa0dc2074c0e913ca1ebc07840e993ce03a4156818315b1042e6ec8de913da100c6bb8ae11ace35ac6bd86cd1a122784349819719ba31ec3c0820f063a0aac363827112a503a600e89e713ca17d44c580e90e8227bc1968a590a9e24b4088846d168503a66988d1b192a2dfc3658c55019e301c2bb8aff0fba33cc1ce86a701b6317407489e5131635dc00e8de913d6279c4f68d670ab6100c38f832d0f42265c70489e918d224b4639832704a237646cc80c711ca047410f88f7016b19a46fb8df9016a259c4b4862f0f7d03a600e824513d6007410b80e9021627b40c589ef1a2e11dc1cd81550cce153c4f3816d023e292c156818313aa23944f48afd18ae2b6c5788653013201744b58b1d158a1df4139879505bd062e4f380e913d627bc00e821702160cd44f68d17125a2bd2085c01d01d227943d7818b0c06042a0c5c9e5003a03a4391898b042e27b4689886c81d300744f3821701d2062c00e89e713de153c10b86030221094659a8b20848b19a4474418b803a085c4f6818b1a26345c4f2892d11fe09144438cd0848b23fc66888891685085e47f80c683cf27943d78667071a1cba08fc16d14e100860e28ba300420ce46648be881d3060c4f782090f1603a40758c44822327944f7899708c211d423b851102160a743d781b0821723ac4f285f50efa18dc31f868b021504366988909161e0e02085c9e51316127c08f40b582661edc3c9409593da0e4c04a8401077d00764f389ef016a30d400e40298d9631540678aff18ee085c149401d93d6279c22c810d016a27bc08889ef041227ac4f3825101a631a462a8b95016a04341338c09073231746398d311a36019c6798b7f0d96033c57f839d0d4a036c0aa845913de153c32b801d04820c1c01082ab067226ac6c585c7021500764f389ef0a9e27ac0148459016a05541288657003a034c6348c55172a04344f4826718120e6462e8c731a62346c0338b0916fe0ab40c1814d183a188c6a3839e829b2e5c7048cf31b3235dc6f48dd91a46070c69c89c7027e0bac656846d1102182c695401d93d6279c0148251016a043413389ef02aa11642a7805f0a0e11bc57b818709da2e5c00e814d092a139c0f38a9500d616ec32b852b0489099e6dc8e6a84a305b408641e382aa27bc2a7824b1a7237a46ec81c5011630cc684807f140637741d7828b093625441d488531c02132c3c08d110006078a125c9ab050e099c15c41e38cfa09c201fc03f1b75076e3c08128834701141568a20829b27bc237832d066613a2086c0b5005227bc4f589e701520ab401580e102fe04346da80e2821b31a44f780b504120ab457e809913ce00ac07389eb00be153c0aa802908b20b3408786591c1204346cc8183192a35dc6f48d311bb22dfc3658c55073a)) (q (ReplayFast.packedGroup 6 0x245a042c9ef0a9e00142358015132e165c4cd8aa080a727a44f7854f0ae621fc593847500a605ba011c7e70b71001e4cd89ef0a9e14d4616846f12e1001600a89ef000a266c2a785991b720e9c6168aa0800b27bc00a89e7000a001c6dc899b13d22a8423683fd0c89001e00289e913de00544cd8007141e008c68389ec804719145504007800a00544cd89ed13d227bc4f383930216165c3228aa0800b005400289030cd22df2002c01513de0014507854f0e4634f42cb80b8800b00544cd89ef000a31a40038db908da2a8432289170ce630fa003c00518d200544cd89ef13ce27b41c9810b0b2e19145504005802a266c4f78005000e165c236898b1cc1001e4f38015059a266c4f78db9155224b423b84750a4e204c2ea898b12f100164f789ed002a279c014839305ea32544cd8d990a9e36e404a81231c122a842c68593125a36fc495850906a6301c012812d1aee30746ec8d6713ce008c3ee8b7f0d9631541ce86a5000a248438f89ed080627844e389ef00520bd42a78095172a37a400a818f1a4a2464068808515c20d0c1a78af9186620ec003807f00420702096c9bb11f60f5433988d111e20f0a091c2cd13de2aa41ca84770499047e4f281fd055a3a2411a40eb93d20b1c0fe8a76818727b438983bf10be327a05ec85f1b61019e4f682f50439010e2cc811e805300a44f7846b0a9e010c2b68a0f1339010e014801513ce050c03389ef008608246dc80bd046203841b240bd93de08242a789e504f603ac4c587eb060a22142368d850d1620d44ba406793da3234014c9ef0052279c61a801513ce00a404e804393de153c61a859904122794590898b033a06640ca8977168d00a600a88e50f9a27bc4728015041200a41568afd013202f433a8b970ec206440cf899b008611b444085dd079e092437d835f131a089c061404393ce00a40aa82ad030627bc2a7820917ba02f40b68afd01321d8416685ab0b1a164c00a867516fa117403387810246010c24740679a362dfc3658c55073a033c604857715fe275c0c88e090dce35dc6018b97149636646f488b51bb227b46b389d500ce266c33a816d13de0824166854f11ca20e442583bd0c5632cc3d486fb13d202b417b851f0eaa24bc3cb879d0d3a30dc16f812d04e5019e69789dd0e3e04a4679806710fe02ac4918a9c818735bc41540bd93de082401482ad15fa02642a7815517ba279c0c182cd172a239400a8d991bd222d468d8dd916fe1b2c62a839d192a196401582a10d4e3824073807b01ba03842c6859313362df460180f71aee2a746048171099a31a403380050f82348c48c898f0386271c0f18d2f10721ea417b8e0b1a9624ac58f85f90bd6030c5e381df03b500a64f280291b7239aa014c9e5002a3254014846d1b720532014cd1b16fe1b2c62a839d019e301c2bb8aff13ae1f743e089e513de08242a788e5002a36646f48dd913da359c38f80291c12266c4c580e918522a8473082f7125a19bc6e788d11aee20e46828403012a27846978c69138e02f20a6c99b027f262c730402993de165c4f783930ebd008e5ca8b7f0d9631540678aff18ee00a414980231bc501764f7846b0a9e0c146058996802b00544f3805d17f904de23e84310b6d03ae2fa8aca80bb00544f38143026e27ac28689ef0a9e11ac104885b061227f41b283050ada0174442815d072e36145c9845906d209dc1c4823101d504de00a8c8d13d904463998c7081e31ccc4b040eb93ca03a64c5840e81870ab40c181b4816b0d143f8409d93ca1ebc0784015802a27ba026cbdd188d00762fc8a20802b027402680e9002a13e40aa854f003a27ac4f38209055a060c5258831003e3a246f58afd17ba05fc2dd81e1013201e403a807305e2357c6de84a3049e05d405a82bd06ce0a34223826c816b1a3c2fc8183055a08245b4866911c236745d781370afa14a42b981b1146e065a04ec04d13d603a400a801d11d6279c4c585f5013a08241568afd01321df4398886c809b279c00e80e9002a27b427c82f509ea153c0aa84a3002227ac10482ad03060f244ea8bdd121a06dc1948385087e03ac3f04015802a030c4f289eb01d200744f3809d0b3219a4088402593da30bc61881f303d207b41c38c1e802b27ac07489e5002a279c04e8e6a802b03a44f389ed0a9e0e4c012887f08ee0b1c2b989eb13da00541c982090a9e017c055839501c629845b387330b6e0134213402581d227b417a854f012a27ac1be8d3116fe31546038577192a030c2cc89e7013a007462e89e51bd227a4634811d18e6009410b801c804b35dc6b38b7f0d96315406785770f66277438f8d991c122bfc3ee866918ba376447280a3183a02d43118129004a2b8a085c54f14aa029423a810a8187007433489e501861c8c3d78a3d065a39aa061c01d0a9e2aa410489e5018627ac074847708ea19a44f3813f064a0e9c22884610a22152c2b4853b08560a7415882a7085e28e41bb850106e2298c1f2805d13ee026465d413f803a279406189eb01d2279c04e86690223262c55d846d10da220434540c393d603a4554847708ea279c4f680c28217038c3e840f986f60dc2061c2cd072a149c0618812804b31544768ce915f20092074c01d0cd2279c4f580e901f2042c088801d13de15cc1018db90b320b1c2c685930a322aec24a88811106) (ReplayFast.packedGroup 6 0xa6236886b13be20d4393873a802b000c4f680050fee26140088007002a00b42cc8597039a11b401082fb1396279c68c803f000635945bf86cb18aa346c0168c95019e00144f680110b32090c604857715fe1f7462e80070b2e26143fb81cd08da279c5848c1d0c4623ac01089cb034e34c467987bd064e0afc17d8d19055a2b247048d990b26163400a845900560b3402f80e70e2230fc0cd8c69084200a201fc9e90ae60b1c72987191216039c17e8c3f170100a600280391bd22dfc3658c55073a1a9c067857715fe1f743e0871f1aee0f2c62e89e71612307431188ed1a4634c467987bd1a8e04340458d6b0052243c42b8df2805b000c4f680050fee2614008802d0b320042016c397039a220c2ee80210b2e2d92014cd771af630cc36789ff0a9e0ebc24d83a910a6380461c8b711b0e36242098411008d005600189ed11d6004400285991cb6351443d88a91cf61a3424c4003802200144f3800313d6165c6b6400380a60014014891f0726154c0088007167600fc156858d0b2e060c4e5805d005200fc002891f0022165c33488e5000e2cec2c68593139614644c282ad0726154c001806700a6004447280c70cd215e428c80050052247c2cb89cb000e060c1568b3b0726154c2b687e316c62ccc0568a1516aa2e7c49f894113d20e4c3f1856d097a00b4258801518ae07e4137877280cf060c48f805f04620b3442b8a31020e073c388811504aa0fbc0b2857d06160bf44a38da31429017622c805f04620b3442b8a3117ee039c38881f90b762df40f081dd05fa212409a8a38807f0044002802900a6001c5bf886b172e00fc029886b08ba00a40088007000a01742cb891f130a25ec4b98e531b86331202ec0110b2e014c4358005123e2cec003898512e6346400389e90f8e19d447283930aa61adc35f82ad10ae1e5c3cf80030d420b7c04c8273045d00fe2cb8b9508ba247c59d8b091b32100c6bb89850d9631541ce80cf1a3638242fe897b12e600fc5b28c1d0bca30244248c011a3217743118c5d15fe359c0a989d70f8233cc38f89e100ce37a401c805d1a32017c1c9855311420ab4144858d0b262fdc573885714621e7c3ce81cf022a07e40b283e50ee1017602e8d47172231a42ae82d71361019e02f83930ada0c2417f880d177e369c1b48a1507fe075403582dd058a0a040dd405d8f7a35dc476810d1a46022c66e808c80a71664008404798661b3c4ff83af09360ea44298e0118720a2c0aa824b12a100fe39489728053001c0148599002100a6373807b0462279a011c14f1b2d00460038011186a279a00ac01513cd0046008800513ce001c33a832d1d0a27b42a9899708ee11d421d402191d624944938c410b7100560ef805703a5004600382ad19622b62001c00500062b14563844b01320bdc45f4007813a00444f285f5000a23946a289ed000e11ac50440079a362dfc3658c55073a033c603857715fe275c64a87dd0f8200142cc88e513ca17d46a28d670e3e27b46a087f305ee1fb42a785971c12366462e8de902ae00e405c891f13d634c460e868b0c4619bc4678e7b08ca35dc34c869f0806025439589e1186223b4691823f1a722b8461986cf13fe0ebc24d83a910a6380461c8cdd038a001c2c386d11729004604e8005002223ac4f285f51a8900464f689e70245001e68d8c5516fe301c2bb8c5d0c4623b469189e5037200842e3883a800b27bc104800513ce005401489ef000e011c02989e50046110c2c881a300ba266c2ca803f002101764f782ad021d014e4f380150052001400389ef0046266c22180470a9e0cb44cb8de10ad2004401fc3cf17dd00464f282bd002213e403380d101ea00fa023c0230cce279400884f902aa153c7068579120627b4478807d05ea1d6c3f882f3142a36ec01fcb731be9008e4f2801109f205542a78209167e007c15681831d12106c5ee8afd0566043c03a80730b7601e449681b105460bc46af899b058e12a41f889e909a60b02003c9ef041200144f7802913ca00444f38015010a042c01f82bd065e0e9c22980d1000e16542c88047125a11dc2948a9d09ba08ac053809907e605cc2028023031238ea023c02913de00144f289e703460ab4087402393ca13e42a781af188e011a003c9ef13ce00a401f8015021600144f2832f13360e9c02980d108a6021400884f902aa153c04886751bc2037c6168c45000e03142e0822b014e1c9c0c488e10bba182c04c8113004620046ae86e50dd6360c61e403f8216279c01489ef000a02144f284f90a9e005433a805d133630fc09680bd010a19d461f899b13ca068c01f895d08da220430582ad021e11bc26b403f933602144f284f902aa153c4f6875b05ea22bc0c984a91b7e24bc29484e5168a0b044008bb10c1623e42e0803e817b27a402c82d705aa15cc43f86450156097c0cf84e5018a09645e380bd1b3d04b64f3802913de00144f280110a9e265c23b843a821f05542a78bdd044236f2085c9e7005227bc00289e5010a30d437340d189f227b403382f51b7502464f2832f13de0af400884f902aa153c277846f0c0e061c04885370a6a0bc455f84fd0a0a091c1d983b113f206340a284490392072c08785ba810b279427c8231167e03740bf400593de08244f7854f000a11ac042856d060a282429b89ed110a238446786730cde)))) (q (q (q (ReplayFast.packedGroup 6 0x2c2401b8c8d133637a4201803f0b1a164c6bb80730fbe2e546cc8e090006019c6ec846d027e30243118e1110a21f74679824113c2271c03a8d050eae11d4293823080eb376468d89e918d22f6c6918083011630cc03f8d091bba280c14583af0a36126c09282e6806b01d4682875708ea00d203acdd91a5e27ac45a8d1b0d9623741db86a713ba359c38f89e1138e2ce43ee8cf3011204a45708df7099630cc259807f0caa3774708820119b900de01b82c913ce060c3ab854f0e32038406e8a9d112100de001801113d6019c0398d991aca34bc45a8c951a3627a44628b7f0d9631a41e086a713ba1c7c4f688e51c12279c60e8b0901ae237459c87dd19e6022401b89e7084208c40738c02806f37a401b8bdb1c22188c1188c0901ce2aaa01bcdd91aee0f2c4e38d6513da346c6918083006d00fe00889eb007e1534715822508ea11dc68c85270f1500fe4f689e7007e060c166848a80e71664072829f059a279a033c7490cb100e60c18206802b149c166829e8023000c0088039002a166468a40398dce002c4f34011802223ac0018641007227943dc835518a6008201cc01513ce00b403389e70eae11d401c852680cf30fc0b84039858e060c38c402d81ce19a40694015802a165c1964015802223ac00180150cea02744f3800b1cf630d200acc6916fe000c4f48d1b192a00440338aaf181215dc01c859911d639ec4678881110a040c4f2846d1b32164c2c685ed002a279c60e81831612188c7088bdb1a4610846f4805f059a00b44f4811d01461adc10885eb1b56245c0398046805b2e54054802d10f20b9c5d58ba9026204bc118835901c22a74266402d93ce0b346ec8b7f0d962abc604857711ba2ce43ee89e5161230743118e1117b6346c63489e9118a0f0435387c11a4624644c781c3138e060c70488eb02ee022c01b8c331aca34244498a03005a0ebc24d83a910a638046fb8807066201242498a7480cf000c00880390b3211b43398067004101ce5488ae4806f35dc6ec808b1ad630cc6bd833b00fe37dc6fc896909aa00da033c9e701ce08c201cc011007200fe0018aaf13ca279c1668c3a8073004400186730cde0084073829f059a279a010c9e5062e17d44c58a6a802b27a46dc801111d6000c3208ac90072005443d826b1cf62fb4451839b0a9a166438488a7114a00fa00ac003002200e44c289cd0fee07342f689b511d619040108003002200543fb88eb156a27944f3818314bd0086081846d178e168401086ff12f624dc2d68c4a807f29ec4ab40398fee23ac55a89e501ce19d411889e6805b17c421182108023279c00880390b2e00b44f6875f092a0f3201cc003005a279c373800a805b27b468980108053182c433401193da000c01489e50f7217d4008802d0ae627944c583930b3205e4505813d0a2224b41868972805b239402e88e5131617d4682892d12f62d0c4f383a3058e039c3348dd2802300a44f285f500061ee44f6803f072635dc0088c9513ce307401c89e713da00442cc8d17046e24b4016403991ca310c02e80670a9a00e416187431046014a033c9e50bea1ee404087ed0d15017631a87d8806b0b2429387188053279c0148003002200fc01a805d0eae27b4682892d08ea019c4f689e7058e060c3f089b10352394c4bd8aa1131a29d2035cdb50a4d019e29380d280bb27b42a689e7161230741c98d77192a00e2023c6c30d7e0b7a01ccd671a362dfc36580d711ba0edc3538b390fba1f0438f88e51b3237644f684031c1232346f480471bb2366468d8b7f0d9623741db86a716721f743e0871f13c2271c47280c70cd21f345958d3100722f6c708862318121adc5e74047972a116402f80471812262c0748c2910da0bdc3928c4900a6161c63d812919e634c46668839122e19bc5be40538bea1ee4292869701ce2b5a023cdd913da100c6b38d1b16fe1b2c46e83b70d4e2ce43ee87c10e3e27844e38c6913d2188c7088bdb1a4608fc48c8ae1186601fc6ee8cdd10f20b9c5d58ba9180a0c4c3728c7b025100e66ec823f06ae2b8400c8c33100e0f8201ac9ed0022279c0c18599046e1e2a014c047123e37a44c2801113ce060c4f6803f072635dc64a8e09000600a44f6801113ce060c2cc82370f1500a66cc88e51676333473c8d310072247c4f38b3b11ca36640c18d7713da1f840148c09006a0b1c4f989b08073116402f8a3110ae36b401a8c0917c2274c31a866f01ed00d64f684031ace346c5bf86cb13ce307406b88dd076e1a9c58486231c2221443ee87c10e3e278401c818313d22f6c691823f1a722b8461986cf13fe0ebc24d83a910a6380461c8cdd038a017c1668a310e2200d46b04047991a27b201fc047042e01ec01f80d313cd00fe02388e51cf619cc10b807b000627a401f8011008e01ec11889e6807f279418b809301d226ec5ea803f15422a6c2ea89e7057e117402f82cd01da1c446088b8500da0e242dd82fd06d1011e008859913da345c496804713ce00440ce8a5e808f00fc4f689e7046e0ab429d403f93ca262c4b9402d8b320b3452f829f05a22792014c5f5164a1fb431a868a8023000c008800b13cd005600589e68023279c04e86e71869001e4408b968007001c002800313da00544f589e70052166400840298fee26146aa88eb0bc211b401080290cb208c44e580e70869) (ReplayFast.packedGroup 6 0x50c00e8091150e1b6435b86ab0d6a27bc01f89e908f60a6c2ee8c1702ba245c46987e7005e2b3c39c8705028a1dca01fc2cd14ce02ac46988831102177448b868b0b8638ec4f5805f08b236d4025402f8cd20e9200eca8b13d9005e4f7816f14ae27944f3801701ce08c200bc9ef02de16644f289ed11c2279c3208003059a007402f803108b2005c0328b691aee279c00189ed13de05bc00e801717fa37a460e8b7f1812188c06b86cb11ba27945848123076e32543ee86a501b634c4018805f059a13e42cc8d990b1a164c52b818311c219046b28051118a04740178c691bb633a4571899f025200fc4f389e513da27bc0b7801d0306295c0018031059a01442c9858d005e16644da891f023a238432085ed0fee261405180c71522312c57289370eba011a01fcdd9138e00fc6c38d89029a31f4208813b05520d62032c9e5000613e40c180a90c4e1d5c0a3814b1aba281c09385bb0db60bf4178804906d100fe4f288e1007d00be22c89e5000600c402f82cd03061d5c0558db50722149c0cd81190db202fa00bc45913ca000c01889e700be0b3427c858d0b26166452b818311c219040538579187e041c054802f0c4e01c400b81470296357450381270b760bf417881010952148c5bd401d93de05bc2cc8d990b1a164c52b8c95183a2dfc604862301ae279c4f28b0913da23843208d6513d6029c2bc8c3f020e36c46bb8b950116376401788c500e627bc0b78a57187e15cc2848b7f13ca30244f7816f14ae27b4470859913d615e45ca89e70b2616340538c3f020e36c401785731706019c51780ab07da01d46f4808b1bb224044cd82cd000613e40c18ccd00ca169400e407398d2376c674807313ca000c27c818303ea06bc2fc80451a1a21a4206407380c610846f440638d96035c46e83b70c46048c3ee810b052e04a44e38ae1186603546848b71140635ec096815109360b9c1d48bab1752157415b8132803b007400181570036018a00ec9eb13de05bc4f68107120223d42cc80a71aee2dfc3658c1d01ae23741db8c090c46279c4f28b09024632543ee810b1b32359400182970252271c5708c331a12280c096849b075204cc6fb89650f6a01cc156801c80cf279c1668c1d03062c2464a866300ce08c203ac9e7059a060c01c816300ea12fc172402f859a27940c189e90ff615cc0558a2f02b62e0c01784050b76343c05f408b8e9227aa01fcae118663424501812d09360ea409985ed007d01c648f89e7030623843208003199a30fc083898311ea2404625836d01160c8c038406593ce15cc0558a2f17060fb418582c102c6366c25f8e2100c9014622c89ef11c2279c320800313d20854028857301562904378877d19da05cc1e940718ada01c20b7c9e713ca27bc61d82cc80e30c244f3850d059a017c22c807082bb11ec4708e3301222cb20abc6410ece061446187b5186d054e10c821b0c4d018e6c489e51b0e31f4206841100c6011414840d58832107c09680d5093504f663d813c82a334bc0fb414d9186103436981511ab902fe4708ced04220a7405f41458416385206ac3a9026603542648de91609050e3dc85ee827b04cc1d4406f88ba23ec037413593ce06540f840d78d96035c4f340d59c060352099ce0101a904b670483ae82531c7c1e5412584822782091ce1110a1045608a89e6806f00dc4f4412183462792021c0430815033606689ee81ef164c07b41138b320d42087c35313dd04361c189ec82171a941fd41078b32040a080c03109f205a42db40f785a60b8201cc03913cd021e15680871b2a2f7207ac2ad1a7604840478be280e328c444b807106e503c6181808a81d32d9c07840df85ea153427c816900621b72068c3950759033e4728e7a814b154c5cc80a5144502f61348dfd029e08ca05cc3a1014902c63398bcc815b261c2cc859708da02b43458881124a2a6c18c883f12f502b62368ab70bd211b44c38975156e19cc2f188470205029e2cc82da813b11fc458409385de02c2044c9e50f720222048c5e9154d023621e8cda8117279c0c181f10a4e0e12044c72516f101763dc85f511ca0172042c2f5055a39cc1e140838cea22544438ac28007000c10489ee80532f94014831b17ca19d401483150ffd02060738675005501fe6bb840315c101f6185837080f30b2c160402382b6008a03ac0ab0af6366a001c00313dd01ce3208d9c80cf2ea4602855d020224d201fc133042217c401f404b8a4e046201fc2110bf22164403863d03be28ec34e403788b2375443b4035859a122a010c2cf08ad00460c182cd14be122c46a4003802227ac0018021006a3acc00589e6806b16641968035004200440018a0f16b634542b680370096279a01bc9eb133620144f4874b16b615f43d586fb109e09d413c89ed1caa34f4616879b077625ea01ac0210006002c4f34021806a000c01b846f0b2e38ac01089ec806f00d44f285f500061ee400889eb11ca01740a6402193ca1ee42fa88e500ba19046298020806b36e400889eb00e600d416d8e291b9e23ec4f68d03110e27ac45688ab191a266c141891706ba12444a14035806e32346f48403007e16342c98d77002227ac03987df172a3664704800300ce32545bf86cb13ce3074584818301ae00d40088d2f13d622d464a8d1b16fe1b2c4f38c1d01ae23741db86a713ba)) (q (ReplayFast.packedGroup 6 0x40c1802d137e24a40298803128605946d082ad0055015601289ef002e00b45f2805513ca016c496847b1c6605742a6800305ea0e4c025899d07aa0f1202dc025005a01544f28be50d16016c4bc405d8436037414c405b9316279202ac01700060bd44f78dbf002e00f401289ef00a600b45f2805b00ba279c00182f50a9a13e40b480310616015410d80dd046101764f3805f0006037c0898183056a0b344df8c670ce6153400182f51cf6238447380b713ce319c4a1867302ca39ec30e81d711ce143c1c7405b93d60a0c6bc849112e1014e01e802513de005c02989e500b624a4550405b805a00945f2801713de00f402989e50f7211ac2a6800305ea279c166868b165a16fc2f480b114f2018425c84bb096e18740ca86dd1339014e235854d00060bd44f382cd030613e400a84ad05da0a0c25b8d32807b279c012802d17ca26fc48f803d13ca022423d8b2d17aa200c5ce805300b6000c4cd8bfd13cd016e4c3891f059a032460d81651266251a029c02d004a2f9401e89e501122cb44c38d62807b00b448f89e713de005c104823101ba00f44cd805b13d500f601289ef002e00b402e8155000613e44f382090462038406e8a9d095e0b3448f89bf00a6005403c803d0616015202ec91f13ce0b344df888710062e744998c8d00f1016e1668062807b000c27c814b007a12bc6be4055953a1ccc36e8c2680a700944f78209005a247c5f289bf002e27ac14188fb100a0e4c71d849107c6253c05983c712aa02941ec85b8807f0afc0018ba706020bf41ad85b68073000c5d3830107ce19ac2db80c10a6500564f3805f000600c40c182b5059a328c181813501e20b8c01c84c11d1a225c00a85270dba026c2dd84bb03ba07842c98092804b27bc02a8025157a017409f4025807e2dfc60e80d7041200940388c95005a23146748055172a005c029855313ce02a402f82cd08b20e4c05585731b6a21fc477805b0116375c5b3806d0182285a029cc6900a62dfc60e80d713ce017c166845900060ad461d8cb1161208c42c98ddb0caa2eac5d4812f026203fc057835880a7301c3118222807f000c00b8025022636641be805500e2100c6bb8c9516fe1b2c2a98395011a376417a8c8d007e37a40808c070aee23744f380751b9618842048d310fba27745718125138e014c02a88e101220212029cd67012a0a1403f8c331a12107c096849b11ca014c09e40918ce60242046c209002e0e540018025005a01543dc807113ce0b3401f806316ce022420b8593010a23942fa8b3b008e28c406380e7193d02160018025007e005c089802d00aa11ec0388bc701ce011a03ac0e301a5018e6468393000613e40188aeb153a189c2be803d02960212012c017072601540388b95080635dc01688c5192a000c5bf89e7183a035c2a98209011a24b448f89290a121914616810f115e28246ec856918d216642c68c071bd201d417a8d990c46359c04a80250e9e018a046c0551b9627aa03ac46d02b901564f7800313ca0154018801707260e5406882f509f205543138a9d15d636fc257803d0afa05944a58075128d022e1c983611bae030412d408582ca12bc03c894b00eb0c2c5d34055805a005c4f589e513ce060c1668c8d000613e417a899b056a0e4c1ca82091b7e2cfc0aa8c3b046235a454e8aeb157e164c0f08d05095e15f451c82c1111e10f4226830b02ca02146118049020a0152039c9ef072600c46b8808a80e301d4038807300ba245a038c017005a01d404689ef0006044c038803f019a0afc4f380bf072a2d9a05fc9e7059a13fc00181130cd228c4063809911ca02fa066caa100e9031e2a6839317922ee42208114817f2a1c35b88d080e719a433285e90d6201ca05dcd710201023603a89eb0f4e372c02e89168117054c066407593de005c2a6800313ca022c4f5807505ea00fc1ca8100811727bc3348017000602ec48189e50726279c0c1808b0206021203ac9e5002e000c4f78393056a279c166818300ea27ac22c805f117a0afc5d3885714621c4427f82fd0e2616ec0ee81e119f6158451c8377011901d6001801713ca27bc0c183930cd202ec03a80848147017c0188459059a0ad41c9856d0a1a10c407b8303177e203420285b702c20762045c2cd0b3203944458a5f1ae20864195407591c227bc48f86691c7615e468c8ce280e72394108407188f619a4470809113b501be399806e80a3116406e85270e660c0407c83f8805b27bc03985f50f7223944f389e900e200b434c8099155e01744c580170726084c163800300a2032409f82bf04ae15345e48e75069219c2039c01713ca279c0c189e904260b1c3ab8d0508ea149c38c407193d2005c4f5805193360144550406793d2034c6da82150a4d012e219804a806f27a410983930ae600da028c92d13de084c682404b91ce39ea017c603168500762cc8bc6802f005c00e802f13d211ec02580e70cde19cc71989170002011a025c017155e27b2023c9e7059a000c1148aa113d60afc3ac861b174e02a465980a105fa2d9c51883d6807f11d41d58864805f27bc00e801713ce0b344f688e1005e00fc5338e7a807f0b3405589ed0c82238454380910ae6084c533846d187e36c45e389171a1e11ec39089710a16186c6d6402f81ce19bc3398dd3122e2a8200ec01713ce27b447086410cd2) (ReplayFast.packedGroup 6 0x46a01fc02f0016001448f8dca807b002c002891f1b9627aa018c00b000a247c6e589ea805f27bc001800b002e00f476189e7005e27ac02f84591ab20e4c4f282ad059a060c10482b5072a05b401885ab0b2602f41b78301007e0e12017c00b000a279448f8ce71a32000c4cd84f904b20e4c7618675055a30d4234802f11620bbc06185f91441007610485531776305400e403d800600f4005801713ce27bc4f5845900be3564166839513ca00c42a98209056a30ec1c985931bfa0dc418085b7007f021c750403d80161d24002403780161d24002402580161d2400240178016001400b89871cc6009201ac2cd01c206640278da8804b27b400b802913d61164005800513ce017c1668987004a039c3348034804b005c4f68025006e1c943908bc6806f002c73c8004806b19bc5c28c111cc20afc1b54029801600144f382cd13de082448f899b015a330402e8416804b002c00289ef002e08244f38987123e000c52f8453033a33040ca819910fa186c4d78e6713d60c0426e86da802f000c013800b002e27b4014802f13ce017c22c8d5913ca19d44f78183055a0824001854f02aa13e40268024805f002c002891f018a067c4ef402993ce279461a89ee802f27944f782ad0052279c040802f0052279400582ad13de279c040820904620374013805f000600c400b84590306000c01889ef026e143423e8639144615b41d58ccf01423aa200bc459005a356400b402f93da238473d402d8016001400a89ed11c2247c66688d112620db2014c9e513de30d44f34027801600144f5899b1179009600182ad03062bf40aa84f9013235ca011c00b000a266c16c401d8412325a00bc1210c4e210c2dd401593de279c00b800313d2007405c801501d6279a00ac015042a1cca00ac9e90ae6000c00b89e700be27a410182530db6399c00589e7000a005448f8dcb0006005c00e8cc113d2080c12986db0172017c16b80ab08b208546ac836106e20144485816b0221005e0058005002a247c6e589ea802b005c4f48025004e008c00a800313d619d44f789e5003a279c73d88e111ce00b200bc9e913de15cc012802313d227bc10189e513ce016400b8afa802b00944f5801d001627bc2a989e9040627944f382d7000a247c00182bd08aa0c94014815b029e04240e781b3002a158c03e4029800600944f5832508aa279c4f2801d13d2002c02f89ef0406154c1308005123e1b6c59d8906804b008c33a800b13ca27a44f7801d0aa6009c4f382d7000a247c001899b1c7633344028393004a03140cf8d191d0600544dd804b0139008e4f289e913de080c00e89e7000600a400189ef001627a410189e513ce0b5c61d840b0462009c0738183000a247c6668023021a39ea016c2f50eae1fc4399402993d20b5c53b80ab0ae60854014402793ce00740058005123e000c01389ef1b9627a416b820314ee0e544f589e9015615cc10a8db5006e01440744027804e27ac22c800b13d227944f380ab05ae0074002800303fa0e5415680310ab60554744811f0622215430b823b090e07fa014c9eb00a208c2013c00b0e92001200ac9e90406005200ec9ef13da279c00580050006009c6b68e6b0cea279400e8e84804f009c4f589e713d2002c10182c7000a26144f6891f117a032460d8a5f02be11b4014807b00d500a611889e502fa00bc033402780161d2400240178006002c4f3825313d627a416b8a770db6116402f8005123e298c6ac8e670a02143c0e387bb0fb6098c00b401d93d627a40e882bd0039009633a89e90016080c4f38005123e000c4cd8a5b141e2e8430a8e99018a067c4f28d191d062f1c2b98b26804727a4005820311c2279c002891f000618a44678ccd020e1254741845d0ae602ac509401d80be0c944f482d7040615cc02c830f14ee0dd43dd85010256005a00ac109004625642b7400b802a002c00e874b17ca279c01285d30e4605b46a1802701622cb448b8001008d009600589ef0052000c01280150cea044c0674029804a005400e89e7001627bc33a89ed0c822e844708bed005239ec22e82cd00be000c4f2832f00c9009600a800b003a279c4f58283004e020a00ec01d13ca39ac00a401d8016005433a80cf13d227bc02189e6802f0dec0228e1e8017005400589e6802b005c4f78393002e009401689bf13de00f4029803f006a000c4438c1708ba26bc47f8001002a279455e899b13d6044c2a682f5003a039c023401d862a0c6c00e8bd311ce0f441e24035802e00944f78053007e221c001899b13d6044c2a682f513ce2a6c47f8035032a06641fb40358006221c54d845d135e23fc4cd89eb0c360afc4f382cd13de03b402e805b01ce00d408b8b8500a9016e18a831b178e2f4c47383d10789015610c806e802b000c4cd89eb0226186c15f854d05ea279c1668183002a215c05d80ed0e22305c02a82cd039e059400182f50a9a13e40b4899b13d6037c30d845d11fe26bc624830b142a3aac17c8a4d0a4e0694015403f804a014c0168be5007e2af45a1403f800627bc00b8053133627ac15f803d0a9a0bd44f389e5030613e442b803101be05a402d8a57007d016e4f389e5133627ac16680730005015600184f90c36238443d8b69119e235c073808108ba06944d78b850e3a12a2029c0551252014c55089e480a7279c01289ef00aa))) (q (q (ReplayFast.packedGroup 5 0x217a00ec003001608244f28027002e005419180110652007408982b5055a00944f38183010208c401c8e7b0a4e239c70981dd03c2285404f82ef07260f0a00ac003004e279415a800b055a00441048553002a00944df8005123e27ac4f38283133623ec40282cd003e060c61a808100c2008c1188c3b01c2164c60b83931cf6333471d8dcf003a221c4738e83016616ec23e889704ca2e1a008c003004e002c0028011130e398c012802913d6044c48f8809005d004601288e1004e000c4f282ad0022044c01689e680232384104802513d6279c5d080a70021009e0058005123e005c4f680251012009c00189871cc600a44f58325005f11b44e94027804a27b44708017000627941568027064a279c016c0811cf500960058005006e27944f3802d072a000c00b802f007a0c8c5b3805f0e661164166802504120e4c2a9891f15420afc5d38c1b0e2213fc17e80c1116207bc0f5806d007e16340f28361021e28e421e8b60807f002c002803713ca279c01683950006005c01e832316ce0b3448f8aa10e66306c0608cf0806f0094005802d072a08241c98553002e001448f8003055a0ad45dd803706520c8c3998be30292287c01c803f15420afc5d3885705fa03ba01bc03713d500fe50f8d3b142200fc0a0833f068a13cc723403985a6164c01c403f835a01a41a0834716dd0096021803f005a0e4c012845900160ab42a98209072a005c0018733029208b41da8a2f07720c8c5f18329010e29a400a8005123e284402489e7059a028c040805f142a00e4083885505fa25641b68368808700fc4f24025804a27aa016c9ed005a279401fc003002e002c00289871cc600a44f58325123e11b455089d3174e1fbc079402d8016279c0c182cd004e000c00b8329064600e42c9858d007e000c00b89e7004e0c8c1948137055a020461a802c807f017c22c8a6913da30d4156808104122384002891f08da30fc467888113a600fc3058e951d4e0afc17e8711142a07840ee80870142101c29183f2807f060c156802b0a4e05241a640399a3e05b42d5403583ca01da018c0311c261cca018c9ed0aa6023c73a8259067e02d200bc01713ce00be001800b003e00140188987123e2cec0648a30802f27bc0178017000600f41bd89e700be399c00588bd0009005e017803f008600f422c8035005e000c00b803d13ce017c2a98393083900d6001802f002e002c002803d02262da44f3805f0412154c1668987072a11646ac85bb006a049c5fb8b85156609f413f8e610072306a021c02f0006005c01e811313ce017c2a9839308b21c4c01f8d590b7607ec05083f50616002c002891f08da) (ReplayFast.packedGroup 4 0x262c014400d803a0d8a005c0090d0e220c55d400993de002c4f5800d13ce004400187df00120b3400b400d93da000c1c98424801727bc00c89e7001a00264f680030012009c4f2855b00160bdc2b3401993ce009c4f2898b13da156c00180970032006c02b800d081e002c1c482f7072627d40108a1b088a03ec07e8034801b000c00689ed012e0abc01186dd0849009e4f78027000627b41048b14805b000c4c681aa8043164c287802080130abc0048c788047008c004c009000900a64f280410355009e0048004802f032c41e401580060abc4c58e6b11be21b406487250e42177459782cd0e2e27ba008c0170012153c2cc820900220e9c616802713ca05543798c4513ce0cdc00a8166804f009c0088e6a804f005c06c89e6802311bc2cc83a70021005e1d385990412005a00ac2af00290096004800480470814657401f8a9e1a0a00ec1390065005e001846f0be5002600489e6802b26344c58914802335344f7400b91ca30a2002c9ef0006165c104832d000727bc0018027002a044c00580050022005c1918025123e326c392872117aa2a6c47f801d01ce011a00ec015004a009c0018113019d005600580050022385c4f5401193ca005c005801d13ce060c0018027002a044c01286751cf608242a9832301ea004461f803103be)) (q (ReplayFast.packedGroup 3 0x279c157854501960004015801513c900064f7800b125200044f38025000600340038e6b13c900364f5899b12f6262c016854f13ca00ec5068155003e1e3c5ee8b73153a005a003c00900161fac49489e7004a000c15d80070026003c10681810292153c54e8d571086056457a8017160e2d7c4bd82fd057e266c0068de5105a2a141c481bd06d21162006c8df0011001e4f3800b0002000c0128007066e007c2db40078012001c005c00d001600444f7401793ca26344c28b010f4a36ea006c9ef13ce0094305886d1316000c4c289e5005a00ec0aa82bb002e26342a7801f1b762a74580817b0412003200bc003131a) (ReplayFast.packedGroup 0 0x9ef000236e40044001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404088008002400000040002000000000000020008000000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404088008002400000040002000000000000020008000000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404088008002400000040002000000000000020008000000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 87, 101, 157, 174, 202, 205, 219, 231, 235, 242, 250] 0x404088008002400000040002000000000000020008000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
