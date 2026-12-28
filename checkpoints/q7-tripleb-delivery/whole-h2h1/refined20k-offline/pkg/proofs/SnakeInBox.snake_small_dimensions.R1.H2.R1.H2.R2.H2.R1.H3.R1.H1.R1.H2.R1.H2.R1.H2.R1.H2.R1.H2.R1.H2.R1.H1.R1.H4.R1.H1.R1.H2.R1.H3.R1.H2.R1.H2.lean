import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1b434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x14620c11803)) (.fork (leaf 0x13225c4a889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1e61dc39863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xc758730c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xe35bf37c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfa1d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd65a5348)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11b806)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x10ea1b)) (.fork (leaf 0x19a2b44888d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xf05d9256)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcf597242)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21b43284d) (leaf 0x1378be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14624c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1298a2)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xea1cc32863)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e43b869) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c436831) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5602c)) (.fork (leaf 0x12e25449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf85e925a)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ca1d432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61ec39833) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xcb58f240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21b43582d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x10e1b1) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043c861) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe65c5250)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x114a27)) (.fork (leaf 0xfe1dc39867) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12581a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de39c53867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x10d18f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf45e1258)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b235464859)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd2d9e33a)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3b472865)) (.fork (leaf 0xe21bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb355f2bc)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xecdd2254)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61b43584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1ec3986b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe05b924c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc3d802fe)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xfbdf025c)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xd219422825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc31853) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x120890)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e22c456891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe45c1380)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba15426845)) (.fork (leaf 0x1111a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd85a9248)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb956b236)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf25dd256)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce1dc37867) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21d439865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd159b244)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3a4728c5)) (.fork (leaf 0xda1942682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb155b2b4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15224444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xeadce252)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61b435863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021e434839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdedb624c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x13c848))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x6704e)) (.fork (leaf 0x1aa25449815) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12e8ac)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x420740c815)) (.fork (leaf 0x17e27c4d81f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc29833) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xcd593242)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x20220430841) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe75c738c)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb035e)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c43786d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x107147) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x85)) (.fork (leaf 0x14224447889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12d82a)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3746d89b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ea1d439865) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd4da2246)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x112a23)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee5d53a8)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023846f8d9)) (.fork (leaf 0xf61bc3582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021f43d86d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe25bd24e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61dc39853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11f88e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14b866))) (.fork (.fork (leaf 0xd219431845) (leaf 0xfcdf23e2)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1a432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x12222408809)) (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1e61dc39853) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc8589310)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x148689288))) (.fork (.fork (leaf 0x10c153) (leaf 0xe3dc037e)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc53827) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de3ac7386f)) (.fork (leaf 0xea1942a835) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x124898)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c71867)) (.fork (leaf 0x1de1bc3584f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb8569236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023f47a8ed)) (.fork (leaf 0x10e18d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10815f) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23646b859)) (.fork (leaf 0xee1a433847) (leaf 0x131832))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c629c51883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x122894)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da39471865)) (.fork (leaf 0xfa1b43284d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18628c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe9dcc252)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021e43b839) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdd5b3364)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c434831) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5b036)) (.fork (leaf 0x1aa2644a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf95eb25a)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x121812)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718a3)) (.fork (leaf 0xda1ac3284d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x20220438861) (leaf 0x14585a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe6dc6250)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c4778ed)) (.fork (leaf 0xee1cc33837) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdb5af24a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x10716f) (leaf 0x126645274))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x20238460881)) (.fork (leaf 0x11518f) (leaf 0x149862))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf55e3258)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da394668ad)) (.fork (leaf 0xea1cc32855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x123896)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea39462865)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4561234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xeddd4254)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x116a2b)) (.fork (leaf 0x1d61bc35863) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10317b) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe0dba24c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61d439853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc4d82302)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfc5f13e0)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ca1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d632c5586b)) (.fork (leaf 0xf61cc29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e22c456831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2022043e879) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1288a0)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1101ef)) (.fork (leaf 0xf21dc39837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd95ab248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba56d236)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023fc778bf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x1ce1dc33827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xda19416825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21d439835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x138840))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb255d2b8)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15226444809) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12a824)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61b43582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144681286))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc357f23c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x73066)) (.fork (leaf 0x1ae2644b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfb5ef25c)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xba1540e815)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xce595242)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d239c728e3)) (.fork (leaf 0x1762d459893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe7dc838e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd219c32863)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c4748b1)) (.fork (leaf 0x10a177) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b1360)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c436869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x1a224447889) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf75e725a)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf21d432835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd5da4246)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c718a7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb6565234)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12b826)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61bc3584b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe2dbe37a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc6d8623e)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11620c05803)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xea19431845) (leaf 0x12f8ae)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3646b8c7)) (.fork (leaf 0xda1a432845) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc29833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc7d8830e)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622b454831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x108153) (leaf 0xe3dc024e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1722d41c835)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x124818)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c638a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb7d68236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x110a1f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10415f) (leaf 0xf0dda256)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1ce1bc34867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c629451883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x122814)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239471865)) (.fork (leaf 0xe21b42682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac738e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18624c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe95cb252)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021e43b859) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021c434851) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5702e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf8dea25a)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ca19422825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe618c29833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1b435865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043c841) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5388)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1161ef)) (.fork (leaf 0xfe1dc39837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12589a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee39c53867)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xbcd722e2)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023e460881)) (.fork (leaf 0x11018f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b23544c859)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1d439835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x123816)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da39462865)) (.fork (leaf 0xe21bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11a804)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x11e23445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xed5d3254)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe05b9370)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61d439863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc4581300)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfbdf03de)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ca1a432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1e61ec39863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622b448831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2022043f879) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x128820)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xda19426845)) (.fork (leaf 0x1131a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xf21dc39867) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd8daa248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3bc73867)) (.fork (leaf 0xde19c2782f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb9d6c236)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12c828)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f23646b899)) (.fork (leaf 0x1ce1dc33847) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21d439855) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1da3a472865)) (.fork (leaf 0x1da1b43284d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19224444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xeb5cf252)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61b43584b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec5588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e638c59873)) (.fork (leaf 0x1021e42c839) (leaf 0x143856))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdf5b724c)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1d439853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfadee25c)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x12622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x20238440861)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4768d1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b124a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021c437831) (leaf 0x13b846))) (.fork (.fork (leaf 0x10c147) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7)) (.fork (leaf 0x16224447889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12d8aa)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10e1ed)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd55a3246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239c718c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x139842))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5d64234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xeedd63aa)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d83d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe2dbe24e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf61dc39833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc658523e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 10 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3646b897)) (.fork (leaf 0xea1a432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1322240c809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d638c658ab)) (.fork (leaf 0x1e61dc39833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x120810)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822c456831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021fc3b85f) (leaf 0x148689510))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe45c124e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x20230440841)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ea1d432855) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd7da8248)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb8d6a236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10f18d) (leaf 0x148860))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ce1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd0d9a244)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1b43282d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb0d5a2b2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea5cd252)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239434865)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021e434859) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12689c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11e80c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12e82c)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea0d419815) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x121892)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d639c71863)) (.fork (leaf 0xda1ac3282d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac668cb)) (.fork (leaf 0x16e2d459893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x20220438841) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x108a0f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5)) (.fork (leaf 0x12223c46889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf5de4258)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1141d9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xea1cc32835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd45a1246)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca31452865)) (.fork (leaf 0xe21bc3382f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb4d62234)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee5d5254)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61bc3584b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x104a07) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12789e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1e61d439833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11f80e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xfcdf225c)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ca1b432825) (leaf 0x130830))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61ec39853) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b43584d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2022043c871) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe5dc4250)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde19c27847)) (.fork (leaf 0x1722a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1121ef)) (.fork (leaf 0xf21dc33837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd9dac248)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de39c63867)) (.fork (leaf 0xfe1bc2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbbd702de)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf3de0258)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce19c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1d439865) (leaf 0x140850))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd259d338)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239462865)) (.fork (leaf 0xe21bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12a8a4)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdfdb824c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23a473869)) (.fork (leaf 0xf61d439853) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc357f2fc)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x79072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfb5ef3dc)) (leaf 0x1ea3746a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xea1541a815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xced96242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3ac728e3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x129822)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d21e434865) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e43b875) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb224a)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c436851) (leaf 0x128649276))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4e01c)) (.fork (leaf 0x16224446889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf7de825a)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d42a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd5da4346)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12b8a6)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec35863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822c4568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021fc3d877) (leaf 0x144858))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xe35bf24e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de3ac718ab)) (.fork (leaf 0xee1cc31853) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758723e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12620c09803)) (.fork (leaf 0x110197) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e744a187c28a7f26944f7453d90b6218c4fd452b8aae26dc4f244ff903613fa284c853109a27ea270c4e10ff613fe40f834889ef0bdc18f44f393ca1554051824889d7046c08e833e89d3290c35f44e593ca094c51b824e89c7028c4d489e489c327ac3fb83030ff5137e1be837b063d0efe1df884489bb0d641af833e89b73a3474e438b8716331a26cc38b198913561c58cc289a70e2c66044d1871632fa07cc0f917ad133e07c8bd4898b03e45e944c181f22f4225ac0f9179d05ce0b98bc8896305cc5e344a782e62f12251c1731785127e0b98bc086ff0dfc5d5449b86fe2ea2248c37f174d11fe1bf8ba488fb0dfc5d1447387ee2d32238c3f7169511a61fb8b4888cf0fdc5a34453871a2caa1e5c3cb163511361e58b18879b0f3458643f9879a2c2a1c3cafd07f20e1c577442f87f22baa215c9d90eb1108e4ee85ce881f27642e142d793b60b5a16ac9db05a90b4e4ed82d2814f276c053440190822a6442243fb8ee2235a1e7c861107d0f264ef804501c50f0e1a685e70bc50e2e65d800119790e160e889e282eb276c0b881748707023c0424381913a227c19b41af835e19ea025c32900960cc21bfcb9f069e2e820b9cbbd177e05c64f1817102e6279432289ec85272eb45178bae81f32f2c1a98bcc81e303c45bb400b80162e1c5bb829300160f441fb8b8701f22cf45a68b5f00162e245b38b7085272d445138b5281f32ddc5998a231669002e1fd80f907ee2d3c1e88b41079e2cc41e58b2105260e041c1838507160dfc0058e9b1d322ac2005c00b157d0dfe1bf8acc87170f0c56b438587162b921c1c38515e90e061c08b0485270f2458940f987ee0f441c683cb079a2d8c5b28b5116a62d3459e8b3f16662cb458d8b0d01f20e1c1c18aed15de2ba456e829315b503e657e80f915ed0fee5b38b7487f30fe456c834b15b50fe61c18adc87ef2d0c1a88b4487a30e341e78b2e871b0f441fb838d070e0e0c57f8b0115f22bb45778ae915ba0a3456d43f7879a2c3a1e8c3cb16390f3e1e783cd07922c421e7c3cb163d0f36583800316110f2e58a834d162d0f261c0838d16050e061c2838115e50e161c5838515c50e2e1e1838b15a90f0e1e183c91d323a5c55743c980162af21e1c37f15950e361c0838715e10e061c2838115c10e161c5838515a50e2e1c5838d1d2e3a54556438d80162aea1c5c37f15910e1e1c0838315bd0e061c2838115a10e161c283871d2a3a4c555438780162ae21c2c37f158d0e0e1c08acf07060e147488e8f154d0e160058ab487070dfc561438187020e0c7498e9115510e0e0058ab687032b141bfc9db1581002e4eb8ab280130024537800a86d30024536800a86cf0024535800a86cb0024534800a86ab002452d800a800f0024523800a800b0014505800686a70014504800686a300145038006800700145028006800300045018002869f00045008002869b00044ff8002869700044fe8002869327744ec89f6867f276c4eb89f4866f27644ee89f2863f275c4ed89f08637002c4ea80088633002c4e98008862f271c0054315937a002a189c9bb00150c464ad800a86172564005430992aa002a183c87b00150c163bf800686071df400342ef8ef2001a176c777000d0bae3a1800285d31d0400142e78e7e000a172c73700150b8e32c800685c3195c00342df8caa001a16ec653000d0ac63288006855b193c00342ab8c9a001a154c62300050a9e3028006854b180c00342a38bbe001a14fc5dd000d0a762ed80068537176400342998bae001a14ac5b700050a4e2da8002851b16cc0014283800e16c40024247800e16bc0024243800e16b40024241800e16ac002423f800e16a4002423b800e169c00242378006169400042298006168c000422580061684000421d8006167c00041fb8006167400041f98006166c00041f38012166400541cd8012165c00541cb8012164c00541c98012164400541c78ad200220e1c567001106ee2b28008835b158c00441a98ac200220d0c55f0011062e27280088313138c004418787a200220c2c3cf0011060e1e6800883030f2c004417f879200220bec2ef000905ee176800482f30bac002414585d200120a1c2e7000905061728004827f0b8c002413d85c2001209dc2df000904e616e800482330ab4000410b85560002084c2a90001041e1538000820b0a94000410385460002080c29d001103fe14d800881fb0a6400440fb8316001206fc1890009035e0c38004819f061400240c18306001205fc181000902f60bf8004817705f400240b982f6001205bc179000902d60a180008167050400040b1827e0002057c13d0001020e09d8000810304e4000407f8182001203ec0bf000901ee05e800480f302ec00240778172001203ac0b7000901c605a800480df02cc002406d815e0012035c083000101a6040800080cf01f4000406580f60002031c0770001018603a800080bf01c4002405d80de001202bc06d0009012e0358004806301a4002402f80ca0012016c063000900ae0308004805300bc000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x277a1e6c46913be2d9c5b583cd16a203245a948779afe18746c041b38366278217ec2fd05fe0c7a43ac9ef134e1aac3ab4567859e0b342b389ec90e71dc42b3486b93c6066c0b4838490cf278c0b181eb03a5218e41f8a95108916561f0831e805f017c01785948fa31f4457d45398a72398242fc5391cbd11a62348b808f371e6c59341d583aa2cda42cc04100be0caa370c25b04b20cfc15e86e1066108d61188a310469211e71d89451c7920e60ac80fb046520c669783611a6120be62f86eb18c120b66bf88211b011bb662f86ed18c120a61948141065520966508291193d204e6368c6f18be31846298a4518951f4e69787d31a611b5636a89e49017277c0718a2501c1202642a885105e60ca2403c6110e0d201638c870890071e8c41f44bf929212fc4f647ff82de10e23fec331141e0cb23fdc08301020e123fbc2c113d51fd64f28251049210e403786b68fdf249c3ae41d983b2278a3f1c29113c6132c02c838488e305ac4f1445392fe25ec4fd44358582151420b43f7903a20644fd43d1857a110c20d438d93be03ac50780e686ff0b0429a84168527130c0c9848a85230a444f1417382ba195a07cc3a9104227aa078c6690cd60cda077c3dd092a105a065c43513d9002e14987e301f205cc1e58bbb06fe11c4229800b071a0f441fb8b9b17162e745a88b6701de2d445c58b230196277a077cb2b167e03c45a88b8b01de2cca078cb4d16762d2c5b08b7101e22e0a229c45316b62d9c5b7447196ce11c45b88b8500162e723f1c66d17c90a4e5fc8bf70fc62f9c1498be88fc70f2c5db84b1099e126e3368be28797126c3f18469170a0f2c2388b728fc72e642348b7f16ee2e5c5c68a29171511a61e58b6716dd0f361c38b5687970e1c2298b5c870f11a43f187ef07960f343e883868fdf1e6c59447e383aa2ce23e8caf700b62be23e7ccad000e32ba3e2cce9000a33aa3d9ccf70f4633e23d7cdbb10ce36e22d5ce31095638ca29cc5ab1cba14e472d45ab8b5627ba3cece7d06d239fa239ce8500123a1a238c45316c211cc0ea83d11679114e238879d0f36114a3cec1d516751e6e59189df01362c92336cbd913ce19b45ed479199b61dcc66e477f84b608c43bec09313bd092612489e48ef70cdc3c9883e8ef3278c0f1804d0ac9075659980a5166907464f181d1017207523bbc3490eeb0d4419f476b925624423b2c93f124224523aec91715362442369c171014a1b4c124475b8ffa27aa3acc37906de0cfa3abc96d13dd094e12989e48ea701b4037822e8ea301fc03c822e8a4314844f7474393de2694448896c8e83222444583368ceb19d44f046658cca279a370c25704b2097419f836b0dc227e239fc1fd03fe0c7a39ac3310096107c20b817b0e691cf62758739807e039239bc981110225d239ac0cf067d09ee390827b13c11cc609d833e8e5b123c24c89f88e231c6438e89df13c2010c07246fd8ee2205237dc9e102aa077c0dc46f589d60cfc01f80ec8dc3123c1b683308dbf1e543cd833680b7016c4f146bb892e0f7c20b46b78886111419f43f387ea0fcc18f46b193d61d5c42889810d491abe26e832a8d4b1fdc4f546a384b20942344c249049e02ec342c25b067d19fe04c80e28ccf09fc384465f9c1e23b47084659906220cc1a44657845e286c11946558a8e0b1445a84188b2f055c2cb4653888a055c20e4651887628d421a464f822e0d2400284ea8c9b184c41f46498d121a144fd46458d0e1a344fd463793ce197435987088c4b26944d489ed0b022792311c789066d18863c488408b57396c72e85ab130e27aa30fc9e70e521aac386461d905e20a41a4461b8f16227448846198eda27b2305ca3303ad181644a8893066d180e60a8c2a8c03317c12f8c608bdf27b432185ee8bff205453a880e8bfb1ffc4f5458f87ba163a2fdc81514ee204a2f9c9e303b628d42b245ef93da269c2a785e191b62a3c46f45df8cba177631886268bb739141b28e468bb30f7429245d79c1e384447988f50691175614481168b9f288408845cd9aa2359a2e2cdc706aa37222ddce670b75170e52c85228b7b1b7c4f244d787ba147216cc4d705b116962d28e708b77169473745b38b6627aa2dcc8e711ca27ea2dbc8dd13d916d64d0872d139d0b764f0867505ba19ca2d4c9a50b5105de26b81768b670e64526839a8b63278c26185648b5b0d942d645af9c1e111c70845ad891a10fc25784e68b57396c2a38e5c8b531dc440645a7905627ea2d2ce6b06ce39b22d1c6b50d660cda2d0c54f12d90a9e15383488b3f1ac435783368b3b1e0c2c6459b90c2204a0edc1db13c50b5616a877513d916663b387c28b2f106c526841c8b1f27bc100858e8b2b05bc25e81dc8b271f1454987c28b23279c331870e89c313844f5458f8a6e148a2c6c8611091162e35589ee8adb0d9c2b640a5814a17ec4f2451f8a3e27ba053c9e50bf6029a2c3c2f505e20c7a2c2c3490a861d843e54583882e107c0678443067d16064f1816f097a0e1227bc2f909ed0bbe40682ef102115fe0b784308af727bc3518579930a25ba2bbc9e502c6094a2bac67f0d0a13fa2b9c34f0c5e197c313456b8eda20322b4c813152220422b3c9a5101915960ea89e28ac725fc49b89c88ac31f1c54787ca8abf26144c483948a9f226444d83368a871f443e783488a83) (ReplayFast.packedGroup 6 0x1e6e709879a935737a470249a19bd237fa269cddb1b5e134a4a8cd851b3124ee6ad8d74926f356c6b749299a6a3522226c44d1a3d245e6848d1e8f9f342469247b38f9e1eca48acc6518f5241e6328c8092031a4462748ff9872313a47bcc3918a919b63368c2a88fb11f460348ed97da301a473c47d180120965f68c008f8b1f1449b8d868f8b1e444948d708f231e4448b8d5c8f23134448a8d4a89a3128c4128d36894711343e28d20889b1e4422684a309a233423c8c7911a1511363ce844d120e324a3cec777120231f23bbc75f11fe319a3afc69111ee3142348c69111da30ea348c66d11ce30b2336c4b50cda305a25ac47d096a300a1c1c34d0026137c1c1447d893e11f45f7464b93ce064c0cf880513c100ce007800d069601542c38032878321c41e045ef86f21f543eb836f0eed177e11281fb0bdd176e1a7888f0d66177a2e9c9510ebd16ae4a8864a87f3270c2e943c793821a4214bc9c1127502b614b80ac81570f1c0554387870e2dec1fc879d1725127e1c3849f0bb62df229cc5ab0a7125362d5894c929325244a6499d9c1a38824ccce0b1c41263e7068e1e931b382c70f498b9bc637da4c4cde31be9261e6d284d892ff35ec6c9497d9afa36424b9cd7b1b2125c66a88d6892df34ac6a0496d9a5a35024afcd2b1a8525766968d4292b7131468a438b990e0e2a4accc890715255e62e8c7092ab316c638495398ba31ca267cc331889002e0058c228963002c610438789620e1c5ac44b196aa2db2239ce7508e5126e73a8e7887970f2c605442f87963022005c3cb001630321e6c42f17e10f2e4a9849b099e12c41e683cb1771254e2178bf4929f10bc5f944739cee11ca2d2ce690b4914e672c8538929b395c29c485f9caa217a4a5ce5310bd16ae71785aa929338b42d547d19c561f424a2ce290fa11e6e713879a8f5f38943cd44d99b6e136226acdb509a917166d985c50f5e37022e2c5c51b9d24de6b689299ab2245e6a389159a66209668e87c58f22341a262ccd70989130666a84c0894f334c25347b3999e128a3c8c4d10f661f14666879119bd1f163e28cec8f671ecc67d438b99360e2a23fcc9708fd119e64a84668f9f324422644d1920e13443e78c8f104a328a3e7c7cf1961241e63c890198c623fe62688f7986e23b661488e7982619b65ff84b588fa2faa24fcb9107f111f63ce866d096a127c5d88b8f08f919b63368bdc8f3b2de42edcb5516d1075657481d489b72b9c0ea447389b611cc3ce8e8288e711cc74544db89b6176c3ce8e808bb711cc74445ab8bb6390c2d58e388bb7176c72647d18fa239042d58e368fa3176c725479b8f3638fc2d58e348f37176c72444d989b21ebc6e244d98b8a374a26ac4d50f5e370a26ac5c51ba1134e26987af1b7d134e2e28dcc898b1314269879119cd134e3e28cf4898b1ecc68144c1898213143c88ce4898b1f1467944c18f663402253c4a709821e4467144c18f8a33c2253c7b319fd128e25184a70f223382253c7c519dd128e3d98cfc87170e2c25188251955128e3e78cb888ff136423f8825195111fe3e78cb688cf13542338825194d119e3e78cb4889b134c2268825194911363e78cb2885f10bc26283cd176a129a217c66d17c10fe61fc84c1094611fc5d943f98cda2f7a0eac46703aa1e6c22683f9085e1f42398c04513bd0abe6d58da9055e36a41da8daa855f21544f540e580020cc40258731055d038e4ef804301ca038c1938a190eb1193e2fc80a50be2193a472c5370a9225c22abc5550aae1bf44f646898d1227920a3c34f033605a40a3474580021e4c3b487448bc70d342f285e28bd30d342f485e2810b0d34046808491c3260c4c489850fee107a46fc34d018a028c04245d993de14d42ec45dd869e17722cbc4450b2d1cde39b89ee8d4727940b186a291bb000415b83d9055d002600489ce91b726944f689a9135615fc4f245b5801216d217dc2fb079d1cbe148872e8e77184c34e83c2836f015c0168116836b27840da8a2b036d173e2e781148e171c2c4f340c386a2030a291c52313dd146e28d89ee8a4b14944f74431886227b236ec6dd13c91b6636c89e48db71b6c4f246d78dae2792003c0070e7519ee33d89e0872b0e544f548d980021d1246bc36512bd235646c89ec91a723844f648d191b627b21b3c367137d233e46b89ec919b237c4f6457d86d215f2465c0e713bd1c3638689e68e131c244f3460786a2181a3fcc7f913d5232600082ae87a70d3c0a34393872627aa1cbc39713d50e661cc89ea873b0e744f5435586aa0f4a1cdc39b13d5196e1a9865a918f0d3404240e181c2277a075c0eb13bd230e07189de918303944ef40e981d2277a45fc34b0065075e0eb89e2917b10cc4f6443b887627b221cc43913d910de21b89ec831b0d4c0c644e786ca139a0e9c1d313c522ee0da89e080e7000c03941b18362278245bc1b713c106e60dc89e08c8f05c44ee86468c4f0d3c313424d849a2792127c24f13c9092e12589e48543001c150425184a2279233bc67713c119c633889e08cf319e44f046738ce62782458c369139122a600489ce913325b44f7470f8e1e279a43ec97513dd21ee4b889ee90f325bc4f7451d8a3a27ba2c4c34d0bc5124638589e688d31c1c4f3444f80121622224c449089e27e21e6c491079a2e545c68b8b0246))) (q (q (ReplayFast.packedGroup 6 0x5860b0819707a52c764d289769637346469c8d3b0fa6341448b4b1993de29cc43d4b17918601d4460455f8582157a58ac2c1092a0ca2589c1b3017e22ea060c22d018208c2588c2bb06612c3e08f812113f12c360be833e9617278431d89270ce52c263cb8a4689af27bc29a84d6960f125421a4ac79bf626344a485a51c0e386c4a2894b0b762b1a582c07b00ea08aa2d0c9ef134e1682111c2230442105a24fc573093d294e1938a53065d2c0e29d8394948f21a4308883e930f0ed4438884881fb040407e85648f370d4c1a4478185861e0446c43cd908e2ff44f189e117d22a9c1e68c0518310abe157898689a7291c15784d289b7136c3cd47af89b61eba2e2c2af0b89253e423894e8f6729643d944a794b2129a3bbc84703aa1ddc64044c194b213024adca5912b510be423842e9603211c1e6447d83aa211c23e43cb908e0f2a3c8c1d514b2211c3c88d6e8947211c52c81d5094511360ea884714b21132480c84703aa24023afc84703aa1d7a268c1d5108e29642688d4891cf075442388e68f3b211c0ea879c95ff0754423877718f519b642381d50cd912d642381d50969127e42381d5093d0e1e42381d5070d1a4642381d50d223152267c00b099d252626d89488a73136c29c494d89b625323e8c4db0fa1251626d89449317291c4c54989948e262226ac2af09a913661578da709b12bf65238dde95f7291c6f04af993be047401e80ea82db05b41e94af7867e1adc15f841895eb06cc01881b895e70cfc35b82bd08312bc64f68aef82de094237cc60118d91bde37c86f706912bb60748a0d119529f63b48a7c95d712f40b583849477074c51d81da93a32784021827913a12ba669785ef1a612b9e01c8a0895cb317c1398c6095c71aac2c842d185a22052570c35f007e0cba56fc9eb013215141c94add93de1aac4d4889895b71aac4f247078be2203a30fc9e70d56279c30f872914fe1c1a56cc1d5108e2ff43364ad795a60caa56ac27911852b4e1ad835d13f12b46430884a959f1e3c4288840959b277c4608a1b01d12b2e4ef8043076619fa562c16f03b12a4e2a28a929567136c7048ab3133a25344a28a838b4a252c2dd8ac68f0f1b5c54186d48f031e043c38336896302644ef400b908e12c45658bfb15922b140054acb885e002a564caa717cd291e6ea83f11bad211e5d6815d175d136e42389ed148e278a0eac1d50e62136a563ce7b08e52b161e683ca897712ec21844cd899a12f44894ac3875e0edc4fc4ac1899a12f448c4573971a048c5c54055866e18143218572806f015401b4303910e25da176c30305da205201bc037117d012601a8049117d2afe25e848a91c71dc44714abd85722aee16688c8957305f41d6833e891b15542934305891a27e2004c9a300110a964068305102a0a941a44ab793522ad62fc880c9567386c70e85af1bf2380a3a3c74711b12a4e04c8a929563380c70b4aaf981e07d46084aad98be1bbc6304aab97fa20921c3cb67070d2aa66868d228d07303c3418c10954f303c0f38c10949f27b40658a4f08712a6e4f086350d0619e254ccded1c052a5e049826904692a5661a8c3c9527056c1164a8f8a6e149a378cc5f0de2318232ccd7f0cb23602156c6db055a1b52004c94700112a2e496891094fb1d2446c4a7b899a278a3e4c0a101851f1e3e38a8d0f9129d602681d294e726942ac89ec948711045214a6f902a0a944064a6b8c7a18a63148626826b1b8c535412f971a2e2c0978135067d29b6313833694d71ba44fd4a699aee3632043c087118d299e6c68da094b717dc19b4a5999920b0c66542cf859e2322182c761102a0c143e64a29945213fc4084a2994ee17c451442a38ce60a8c33c4a55924224ac4fd4a518ee2250c3e64a4d81f20cfa523ce3b099a38f2521c43f13f128d63b3874b11122362519c6e7069112de25b89ec945f30f462948018bd6200225bc43f096e10e2514c4ff06921d8440a4a278a761472511c497052512fe25f84c30f85247649f891d12311d3e3a78744943312740218328849f0934519824e9153251c45449f78a6a27da508c9e11052273c45d4a0f88d229fc38648a193c212740ad88a1033206ca450c9e1093a056c15b81b3032e0c7a2f0c5e113d9225e330865d066d0f6e1ed83d9063d0fc645089ef07e2225c4f64a0b82d60f4a504c32b14960cba2eec65d0bb9281e4418885066d28163a588d894071c6433187129403220c2ca45478a8e14d443d40578062015c07449ff863e1cfc0a349fd91d223ac1a4460b93c6182c2b249f78a8e21e24fac663124e246a2cac74d0e890f7e1ef85948cff277c13c867e8e4f27b44d389e485170a1414589f88e171c9c38b870a93e727ac29d8091072927c639489e493d3082c104831e93bb277c13c808d1185276e01d89ca93b30ae446449d7852211a24eac16907a5274e1f783ed063d27464f084a902b606c60d88a390365273e0ef81e3067d273604c839493970b0425483288ca319444f649c993c201040f188b68fdf198c3f749c793c209e40a781b2938b00e40ce88be938718242c449c1813227aa447c88d111e0cda4dfc88d137b1d9c46c47238f4220fa1dac855076a27aa2b1c85510a2277c24e804306550bae17382eb119d0da642b83690e46158a4ddc9df01d6287446049b982da10c24d6c0951195) (ReplayFast.packedGroup 6 0x27944f68a9d134d1c7638c871d13c2065c4dc49318e3624c44584b5992d627045ac8615143a168c52349c190a227045924b598c4221043c785a296af2604419474f8e9e11e42d14b5594920e625a7c9ed097a10c25a6c9ed097a10e25a3c6150c260cda59fc9eb057e1792512c10d144a043a59cc0a51019282e0cd8a0a964b0ed442883988d5f279c30a86ae82db054c0b64a2193c6020404189e713da12f421c8431019e04fc19f8a21141e0a4459287fa9443053c4f0416d82da066c4f1416d82da142c2888a21112227b2599c86110192cbe3558b29935225da523c7930ece236250ec615069e184c19b89df058617943a681530f011b863c98a468bcb27ac1ce8a1d072d02c634f86ab01610d9612b825d076a21442848365092a27e43708371166d05b60b689610a1614440a984870bc920ce4f583b301320e622f2c3d3144205c42f0416d8a22142c0b6850b0a22279c0a985e482db054c243816c8d5f08740fc8b2913cd05b60b689768bcb1aac4f2814713c511e60fc877a805714442858153005611e40cd89e288f30f4c51089ed02e2278c39388910bc1013e02785ce81631dbc4f2402b805611e435780b112d6144428584f112c6054c2f2819b13c5179659789e707a628844f68a9d092a27ac20b841d02860b0c05e88f511e60cfc001834910661fe42f5809b0bca277c11688970ccd2cbe4f0819707a6278c238815f13da2a7424b84170286272419f40b1967211e401589eb13ce13c42858511165e02040588a2113da2cfc429884d1666279c35589e502d2278a599ca0f1666278a59fc4790801026e04d89de9373278424e89b8967327840cb89df008612744e34b37941200fc3704b338102051c39389e512ee1c94395898112f227ec24a88ef08392cbe285851102a60f4c0cd89e296531c6444b870896431a7c4c2897694fb2ccc4f149a78d56269c4bb4a2188e20f4a4dcc04303651abe1148479069e1dea2afc2f30d5d11e6278802b13d6279c30a834f0c260cdc23c854f0abd1e0616180ee8edf052c12c86568abf28043a282c302a603ba23cc50b0a2227b423c816b13c511e60a983d30336278a0c2c03f1599053625989ec8197000c1a4402b869e279c2b7857109e2142c2878b21092a00ac23c84770196185430989df066e05344f386150c2606120a6c3b313721da44df8792819700ac23b8479092a2c844f384f10a1613f4288850f019600ac23b814d007e277a0a6c9df07662c54431886081972cbc4ef83b30ede157c065814d166e052c1e940cb867e2ce40a1813d02fa107c59480ca8edf1dbc19f81791622218c430476985821cd2259c76d11b106161a783370f12278c25984bd13da1da42a78a2114fa1e0420f8395082e05f40e181850102033c4fc833f03de278c026828703b52cd64c18976829b05341bf4b2f869e1ad43bdc3cf10c20b163cc877a80571254590856f0ae213c428584fd0a22143c01584830589185e30b8b2716890b16015815313ce0f4c0b682c50d5627940a389e2858b1e8c17d8171069e279c30a8613066e278c0b589ed0a9e1db458e88d9058a2342510c88d140922b63b68b3e849b27941288a2104990b1645682c5082d20164f181d7142607623b7c14b07a602ec1174619829e0e4613c822c805700ac4f0876f100a27843c689e7165e0e440a182c3079e0d3c30b86150c26277c5768337070213ac46c814f02c21862597c9e70d3e2cbc4f04805829e08b413c89de8edf00ac4f082c113be02e61d98a188057279c05c89df0ede00ac38c8153168500ae4f380b90c2a0d3c309833713be184430b86630e1e0a4401589e70172185430988050336278a402c9e70cc61c3c1c0880501022cdc1bf480587a6052c4028983163a2cd2402c8050522278c0268384900b201419f402b8056223c5a383b316921e7c46c402b93be054c117822d082e107407f8391028603ec19f84eb10c203a40158111022e06040528a4313da26942b5476f8c2a0d3c309833712d61aac4f2876f169a1e2450288d905862d2a5a6c615069e184c19b86ab13ca1dbc4ef83b3137218541a78613066e1e7c46c4b4b82a6105a4dcc2c316921cd23b7c76d0ede26e44f64b4985861d341ca4a058f1228125a3c76d0ede27b42388430968b277c01f83b301d12cfe3b78430900b050c0be841e8e430ecc58a40b993ce198c05c869f100902e65a289e70e42277c11680c10172020c5a38179167e0ecc5884b47867e2d244f18adb03b12d164f1819b168e054c1e94723907e1c8c5a24b4980be00c459f832b07220cb25a3c08113ce198c38486ab13ca051c4f14b458f3e168a57ac92d123502e6058808113ce2d0c38c871d15ea06e405c8b38968709fc1164b418e42038401f89de95b7279c148828915b6283a37ec8610df92cfe4318860967b00fc19f4b3b876a21441ca40578c2e015a59cc081067e050c0be8b37083103ae30b8b2701d51c9e040814702d61c9a59bc0811306279c34f816d12ee22044f6816b13c52cd64f1829113da11c457581d9086200b409e833e96670134598c28907092cbe0cb8151082e260c5978977032e05b2597c3d3110227b40b589e282db26a44d2816c965b2204595c9a512ed2ca64408b1c964f04744ef416d93da05b44f24b25805a0762591c7190e3a22ea590c09913bd2c7e0a5815f07a5)) (q (ReplayFast.packedGroup 6 0x167e00089a90bd2167c4bb889f168e279a2f4cbc3019213d41bd89eb1302258c4c280010a3225942f48bcb13c20414085811913ce2d1c5e8827f15c62efc0ae841714752efe31386c7177d2f463cb858d14760ed45e788510e692f3e4ef811b16e111661dc8458978b2f143134bcd8c86189a5e5c1050232056c25484168bd32f2c4f386630bd227825e5cbcb0c26279a5e5c0f113cd2f2630980f097832f044f645e98d5603c42fb815b0bd208b413c89de978f1e5c2c6460f8c1e2bea5e2c1710c86278c4f684cb08612f0e3cb83ce9783132c2bf4bbf90c21e5c5c387db10911ba637486d8977b323413f8c8a87970f2c5fe8c048197383c0658e10977729ec4a189ec94db223c53640ff845a03fc1174bb9947e08aa1cdc139027a0e6a5dbc17d028a0e6a5dac851076a2c940a1839497670b244644bb193c21c645854baf892a0adc1944bad8ee60b343e1457f93da15542bf4a2793de137c5134037833200da5d5c9df0766010c405460d81620e0a2c7c58f13dd1826304860d066d2dce0f281e113f101ee03a807b16e6030a540c9191502243a5d4cd771c0e36345c88b5a974f1d2446c4823905a36222d3c8230b4d2bee432883e948b317c1378c60943f27ac1cd8a1f0739255e394846892a7255c4a98c5f18c2315c6258a4518912b5e304860d0701262e064870893131cb456b47f58fea27b226cc4d91315129e26c898888cf119c253442f885e30721e5c3cb183d262e57d898a898b2bec6f944c1898229642628d16974b130468949b78982344226acda309a906be39881ae8ab326dc2ac89e484ff09fc4ef46a18d42198c38c87089577005455d4b5784522d5a3e4c0210f912de64ef811d016203a24cac22913290fee1fd89ec963327ac2a289cc8f031d343c045958a921652578c555163105860a481608e4f02cc3934aeb935227944d28a7315e12b8e57189e6806f031c01b4abd83362baa1ecc3d9157928d63c58a349477125425484ab13c2198c3ae49c38d3a179c4e1470b8e16279a4e2c2f913891ffe4f685550ffd0e0e0068382902708dc5bc43ed87da204a3cdc7d50eb21f5c3cd40cb88c6032a505c3eb1415283e51d89e2801321b40044433941e279a09dc9ed027605ec2194ba38d3618bc32e862688570b0c21548ed929e23b24d6c9ad13bd044e050811296f70d3c18f46978d2e2dea3c3c78713c92e863d0879f066d2e7e4d2887c973b129425089f89737261443d4b99935221ea5cbc3e907d60c7a5cac69f10f12e4e4d489a509ca27b25c8cda109a915ee4f7889f0af50b9e19b82e710292e3e4ef803901d12aee4e98aba9713276418f4b87935220425c2c6330c4d2e0e44889ee932b08743b68b56916326544584b8187021a625bfc419083e057425586728d33261434c8b2896fb2de419b43e387c60f9418f4b7b8bce1bca5bcc22503f61a5402a40c98192277a59bc11314260452157c2af1311197e32f89ec86ef2cdc1bb89f896c32d8441689ea96eb21944224a158226285408b4b7380da01bc1184b7193be024c1c64b6f90fe250c4fa4afd9b12171657e8d9d0b89093e010801913ca1a14050824e96db303c3228c1096d7093c4f2407b80f201fc118407580ea01ec1184b6596ca21825b4c6a90d4e0cda171c2e306912d8e010801f00322d8a5b2c83f0f2d2d8e34287c8906702942fc883296c335fc1d68d8096bf008400f812f13bd2d76430886293232644458427b93ce09ec5acc49115121c22533cd7714ce13521bbcd2f06ee34c25abc7410e9a236259bcd3106e634ba52bcd2f14ae34c24a8c95109a52cae3418ae8963b26c44f64aed8f3e03c2311c78f0c452b3e6f28dec955b18543098604953b19a444a890e8a831dc42a041238246277a524c9ed088a059c52743fb92860fea510caed13bd2876521812d02661ada4e4c179067d26e61168077046523ce4f28c49105e314c634449f93be2d9c24f48f1807a078c0de48af870221663cf88d88f9313ac3e4468584b21a12419c0c304b627923f1c431027e10e2379c5f70b1111c623887e28ddb317c63086ed0de627ea409c37b056a0bc455d473780720ca2224c11f0242112427544938c221cda182c4930609200e63788131892314a310c851159e188419b473790ca218a37bc9a50e6d15b655686f10691157e62f86f718c10b16162883e865b0cb4524832a855b11b42328564854f0ab436d82a7101d142e2a78b2a88f320842b64447892a157a0b6c495166d02c606280c7063d00ae0a9850f0a22142c27885710ade279c015816d13be11e40588a1d0c260d3c30a8337092a107422389ed0a9e291a065c44708c227b419f88f3019511661d889f8816312544f388330d3e1aac0588b5913ca054c077841d0cae0af422c845f04ae0cfc4fc803f07620dc40998355065621c44014833892a054c077841d06fe0af4223846313d60cfc4f688ef11e2278c4f3819b028e27244f28a0f0e4a1cac28484008b2b26144194479910e143c27e850b09e2279c015816d13be26e42ca8479069e18543098a1d066e291a23cc8af13ce0d3c23c8a470b4628823a7c82910b1165654e8b57069e279c2ca834f0c2a184c50e8b5c8b2b11e458e874f0b4616542f24b5d8e8a0cda42cc859067d2d6e57d8df09373143c278802b13be05b44f385110a16278c5ab81471416) (ReplayFast.packedGroup 6 0x217c48a4a618d2a32aa20dc41b14c2105252ccd2f1a621f5c52c4cc197d2278458dc9e317fa2a9c6604a579916295c58d4cd99a46332209bcb8d026e2e2a66bcc6f0c0231a266ac0c908d1334e428878d108104c60988a1c99a32c3c5664c83990611fa667c3d70d6e3202666c05f1391306660c8c2e953f244c54f890e99970d645884cc99a72322a663c09309b933164288b470801330e1b5810a998320943014cbf840a081c18f4cbd90e22122372ca3f0495196e6578e108c73190447586390dca196a515c22f145608c2494c603187d217e30188fe8f5f1ebc2ddc85f0b751e6e48b879b125132ee6878d22997334e46458d5e86c734bc1b18d30800b31ec002856c98df30fc62488f318a631ba65bcd7315f931fe63f8466811302244634a83928a2a0a65ac53702b612a41f184168f3b1e743d94cb387e221fc658c4a909a132be2308463067d32b65a38bc291770ed429942178426085c20b427784ee22ea655c643170932a602980c713892d2e4488af58cc62bd24eac287022118ae315863f1521171e10489d487f30fe42e348f593da190447a88d4806700e4019453390c21e5c42443b984fa0ee429949c38a6e2d2a2fac5f51385113622688311251329e44889a5164114b62968522994b245c49447498e9212ca651c2950c0932864ef87fd071a05ec2754b9593de26145ca4c9f8f1a246a132cc5f04ca318264ec9e70cc61a7c3844c9b81420cfa64cc15307a52bd63c28af489cb1394052880c8e0f207c3834c9793ce198c3844c4784061c224decc4713d91b7e36f874d111226f264ac74d1379324e49287851235324612b8252991f1d344df4c8d94e6155443e4c7b98be09bc630414f829e0f4a623c9b107f530ce1a88348977b242443c4b51806a31ea563c44d1251233e4f688cf066d29663ea834892971dc443785f913622032423c94b0b751f164f785290a9a148a37cc5290a5e27e2269c5491302105a0eacd4516a21be45de84d314b2075442387c51b31200e4018ac69567200c5594ad98df22d4456c49299a8a24a23bbcb510df21dda4b8cd4512e117366a285cc88fb2d4423e47919a8a2d4437c8bbd0f2111365a886f9089924065a886f912011d7e5a886f90ebd239e5a888e68f3b2d4437c879c95ff2d4437c8afe8cdb2d4437c866c896b2d4425a438796a20e1a301c6f90c051a4637c8b510d21133e37c84ce80171be40058c33188d169640185a48b77200c2dd4c8b9a8a3532618c6f9186130be37c8c2e991335146a74c878a9214dc43c4c8182b614dc21048cf8c0a190c46748dd91ba0c7a63ec77111a531ee02388be8a4b27bc2928a410a3928ce3728a3298f305441e944d182b614dc20b44a38df235145a884a3125230942684a83900625345414c7387e2224455f89ec98e31804624423381ae08ca637cc6b186a23fa633c9270cc62442632c981013227aa53dca7b097a243a631c7971085317637c8b5111ce180c564866c920f241c23341b393c2010c0d94c5b80b60e120d9c9e102a212a40d94bed82a62fb262ac17d18a303ec19f4c4f8e521a4c501405d80fa01744e44c2789520c9a612cd1914ad200e40189ed1cc626cc73248039cc6156473246eb98b2200a139c2910e190996375826513c909be139826f067d27560a889d48df330941018c268d5b27946258c570df1080e4f386ad04062792518c41f1462106a020c04106be0cb2626cb5b1c0d1e663c98799066d1cde1d9873698530ecc6144c45858203ba61dc9150f6530e63bf8c37867e00fc2234c2d858214d420f4c2b85820cc2614c03f0665308e4ef809507662882610cb5116ee15cc25a4c1f91b20cda60ec153028d2d4e3428252893f127c5a8cb5101922d4a5efcc3f18a62f7a60bc9b71a4d3056306831e98271a6c34e833684d313741348ad2952319a431348cd8b6e2a444664c0d857a0f44518841e98170cfc15f85829813277c08e89ba980f34bc3ac8d309807119c6348c7e8f3734bc3cd8d309803035c19f4bff82a2105a5fdc39500f20e72233cbbd08cd1ece5de87b288ff2ef423f4959977a25621c5cbbd0715128e5de84a2889b2ef422644d1977a13425fcc53507ae107a2bec3df092a122a298c5310af926ee4ef803d13752fde432883e97eb190c0b88b4f13c515e62bc89ee97e7222c5c24bf182b2111420e4a9598da200c4178a9497df222c3f741a18352068420e4bed8a8a08b25f5c4ab114a0fc420b4be5876a21025f1c9b10bee20325f0cc0f0d1630423ebcd2f0fae34c25efc60118d10b8e15182e30cf114ce299857c97bb21443c188488197383c70888f5019529c64c08b2c8cf719ec538867897b71c5c38f89fa97b30ed44288a1897af07ec0fc86150ef52f56002834880eb01d45b84bd381b6037419444e18bd613825e8c0ef092a2f2e067841e97932d1c4314b638b462cb2536c09316c512ee25d89ec8c1f046c04980e08b3f26a443084010ef617dc30786f2823327b40b78b4e8217097412b89f8820b0dec4f581050212042c08c80010b3e279c3cb83cf13be29b42c68851076a2d1c4f1889f13ca141427a8519177e246c2558329008627844fa824f0e692efe5dd89430afd29b65e489e692cb028450a460f8fba20422f6c7a10c1d17a60b88a6c8bc717b42f1416793ca09640b3824c8b3f2f0c2cf861513cd)))) (q (q (ReplayFast.packedGroup 6 0x29440887db178d1a660ac865701f610720a6c2f313be09a426189e5051205342dac28900b2271417984c3057a15f427580a314290d960cd820502d63262153c4eb067e2cdc00180a5054e206c4074141827205041ab417f8236259207ac9df04d2037456d82f3098632a40bf86ab04f61c2438c8537057a15f41168207018a056403a80f482ff32a417984c313ca08040bf824f0a0a33d42be417f857a130c13482f315b6053407a8ca905e6130c062857c829b27941008ca904b215dc051857c81eb0164275833f022200fc1df83b51599037613482c30a1e14441b280c913be16d467c8ca9056e292c15e80dd01120c7c1a78153168e282c44e879f0299037606489df19521aac28884f109fa143c2b7857100560c7c046808501ba0a4407a898881bb03244ef8ca9063e0214052808d1352016406e80c913be32a418f8085014a1854309861f00b2153c34c806101b60444438887281bb27b438584eb186e04441c6886102fe09d406e880c93131c3c457c27f071903765218cc281b709d4179812109d6037406d81591312117420e470b93da05942228a4e8c3f1aac4478d068bdb096455245b593be144427e850f13ca093c67a802b19520adc18f448d89fe100e31f862886cb1444278850f06ca1aac13d87090e32277c15b82bd19520184201802a86cb144427e850f13ca093c01589df19ea0d92201c153137101864ef80b1063e021403080c109d60e321b2c2b719520c7a134c66306ca13d428285190a1e184417984c30c3e2794201836509ea141428c826888071ffc249886513be21140a284c308061c8c246848a84d3184430f826913bd12361da89e513ae199c325848c86cb184416184c30cc60d9427e84f10a22121c30f89e513be09a44f687ff178205bc0a28773115e17b42d189d704a216d41c2436585e6130c1b245b580a21a12134c663057a27943088cd315f6329c2f682690f3e168c1da89d70cce12363518c3886cb184433185371496122c0ce857d0e16187c10389e5151e12342a98a7313da2bec653886504d222444ef89030e460ee404685b512ee199c4bc8365046915f615b857d18d3066c18f4aa582b2195a53cc69f0e321f5a4afc87b154a21e2089c11b02251f5e3848a790e1d15b668c896f12be34bc69887d71a4e1f544db856d0d8331a423f4633932e18cc3608bf287f30fe42114d2d81e2201a610c9df16ce3082695cd3d12e1349661d882f190934863e98d048cb308ec32c449b8ada000c63d4473893611ca68fc78d12252a364088a8d101d34762758116897f016c25f4d1b8a9e269a53bc2030d3e146a46fcba51a4d14c610588de85030a042984801903e20022deca770b79345e309874096c72f5c5b14d1590c22f5c326888f192a0cda689cb13067d344630a8613168e281c3a684b29a1703245e74d098d2628cc35f4c7d93da269463e4d0793022ca2479c8f318fd1c1e54687068c0f17ac2f886069a07298c28e4d019112325267fc387104933f669e8c2e92af255c6af4cfb8a760264118452d8a9614b2316c88b0d4e18b431e8a908abf332464587d7122e157c61d4cf990c22f72175c9ed13621a5c175833699af30d461e88f719ad33a66bc8d8c99871dcc3284c89933e0d9a642cc350ebe30ec63887b2935f082c27948a9935e22a2516c11b023e0474516418383060f021b8c0a1144909a643286111089042e08583711985099e134826715a52e9e05086888dbf19a436f80f089e7279414484f28d831b0435f4a8393520c0a4cec4c51c0e16bc70d899d1505183600980150c1925663c48ba6915f087411488ae8c57225434d862a89832564260438b871613024adc95912b516961c5895a8937169424d4971991225c2618cc891ac930be6448d62885f10bc61843cb879630c223fcc8508fd306e60d8c2e96ff21745bf4b5799d227ba304c60913cd039e13f80e684ef09dc4f34b4b92862d2a55dc21d16ad29860088aba8f93007c3e4472787aa064c24b8abe8b8f0f942e343eb910a2982019c0c7006509ce0648272835f05740d7416187d6058205ac0b50e4d2af655e89e298df1a9c44286430bb90b4e3b982d285af1dcc16b45d78bae31ba62ac07f18a933de01e811d03c601340394ad190a22b424eacb0f13aa27e2027c11d009d08b6103808d045933d604688de99e714dc28e4aff9b1a35ac6bb42c7858e23224dec4eb02211cce4f686431379022604e80888e5f1ccc39748cd93da233446989b30da5063e0c8818f063d1ece57f87b299e32654078465b8cb6383a677c797121d087e4f28201043e0942676c24900de0942675c8710b9d2f7e63489068baf175c5ef4cc399861a123bbcd6b1ae5119e3bb846699d314d426f852499cf21845284ce58c0623da506c8510f1a212245bc287054106e60dc8a0d116d0f361e68c2e991734ec64547118e221c3a671c2910e1d33864f783811729337e1f883d7172928b60908a2c99b3184c5d04a2d87ae1be42c149579a1a33622ebc5d718d124565bb838682532e340948b8a91d313743fe485d883e28b420c4775909a217442446098c12255a2ebc82f1895118e48a87b288c3383c70885d708c611843ba476393da23a43b188d28b8f063c2e34cdd8512043266dc461083d201e3cb8a9e84ef1ca440341e183c209da655c4c51c0d108e02d8422922b) (q (ReplayFast.packedGroup 6 0xadc07380c50162335406d847105d5039e073806313ca21c44f789a90d56226416a889d113e0b6a073c06313de27944d486ab10f6260407381410a9222641f8889113da292c15e8059098603d45f8870f09d609fc0c68b7106ae1dcc15342eb8e8627b216dcb47107d039e03189ef13ca26a4355887b1302152444c83f1057a292c15b8c730336036c16a8743113a227c4f68b4717e21c244ef80b1011a2f9427580e6828327bc4f289a90d5621ec30888650bf22e1c3ed82d510950436671810c81eb050414880f504d211b45f842d592122b72138c2890b0109b63098696839f1dcc5e041c583261de40e8856509d60cfc0d5811700da0e320d0c799079d057e432861110c504564f68dfb0b5e2ac206ec8650c221f5c41f869b1741036e0ce8c68815b02f406f880480c70bcc03180c91785018e584806301b633e415b89df195232fc26183dd1496198c15e856f0ae214dc02c80dd0586045406d82b71612277c6548cbf09860f745258663057a018c2b7857100b213e429580ad0026023467a8089010a02940e2830d061e350426e815f101605640d089e50a560af413d8d331a9620f42b541c586ae218466841158a3e073c04680671aa6043408a8291024204742758159038a277c186830f02be230c034870f0d26195a0e2c35710c214cc3cb83b50389073e15b89df195232fc1ee831f015a30741b28b1d13c906ee0b8838482bf0c3465340ad856e277c6548cbf057a0f7402c84c3063e066c60e8c9902a606ec081853707ba0164261836519320b540b8815f05b603d427580ad05222cdc05280a70f0e1d4a0ddc15f06ae13ac0c640db856e277c43880db019202c441f834f0f3e32b206dc3dd01ba2c240318663037614dc15b89df195232fc28f82bd00b209b41ee80dd00c6198c0dd8537056e277c6548cbf0a3e21c406d80a500ce0c7c1b289ed13622bba06dc79707ba2c2429b80630ae215bc15b89df1952130c5258663037633e41dd8871057a0b0c4c3883f0c2a184c06d83dd069e0d945a389ed112612ca06dc31f011a036c0e282710c2618540e7843b087a1dc461c8aad02e210743a28c1f02ba2da4548427193da1dc45568733183d09b64f28d53183a019c18f41eb8c4e17740ae841c839f10fc2208d5a838b20fc3098615109221342b785710a6e0f743b985fb103a20840f587730c2618540e28c39084e2ab420e8c1f02ba073a0e2c9df0e1613ac61b838d142a030c13a82711486356c52781c50b5907ae4f689b1155a307c25986a7119e24f44a0850917b61c9438741cf8d4e190c54841c18e321c3a06dc2bd1496277c2b785710a6e0f741878d41031a202c61c80da837721c415e82b713be15bc2b8853707ba13ec27c852b0376032405883bf10c620fc1a7819b183a0d9464c8153076a27940b8815f186e240c3d0827b05d626e20ddc87107ba0b0c0dd834f183a0d944f289ed0ee22f8c5d0883f155a35220ddc3dd056e277c15e8ca9163e05b41dd887109860c7c668808d011202141c680a504ea20343b887b913da261c5218d3b186d0636186830f159905b618e8321159901a6138826d067d018e26183dd1496122c0ce857d01ba14dc103851d00ce01a429182bd161201644ef83b9031a277c1dc84c307ba292c24580dd0a6e06742be82070a3a148c295806700d2018c1a68663057a288c58482c310e20ef46ac816d07760ef402c854b1ab60d742d681c103d634720b6c9ed0376213442983b502da14dc1ee8d5913be0ee429182bd14960c3c5448ca7159a202c5d080db1a6620fa0b6c77106562054398816d039e240c3cf87a1119d073e4f6883f0c2a2ab460f84b3103a27b45b48643179a233c02a862902ba23e44a08b430c9105b64f282890b6a05b42bb41bb93da130c525887107760ef44ef848b033a15f428e806700d20d3402c83bf10921854481879f0ee2233c4f287c5051216d44338d5a831b289408a828f050e073c0e0812109d605640c689d515a6115c273418d835206ec0c646498c9213fa544c9df057a292c186830f194e2b3440587c51512036a6acc8511ab1356e58789f9050e28526acc78d109114b61f3852c9aa727945b585d5023a1a126a8c9e505122a3a6a7c9891a9b2b2460c4d4b81922d1c6378d409a93184c5a38ba111b10dc619a837109b92596133896515a52c7e07b84eb19860c7c0cd8205163d351e5ed8d458e4a1c3a6a1c9df09d62b34398803f0ce60cfc04980e69a8327b44ef856f14ca15c4186830f194e2b342a584eb02ca11445a64d3b82ca10da69cc165169934de0b281ed141d34d66378336951331bc4f246498c9219d236bc6d70db22a244f24d338a9a152c4f28c3913d933463b98103101a0c7c0528cc3840e0212653c9df061e0d746684c3998de344203dc09300f52dbe13a896495df1dc44064aab8f2e2dba3bfc3b50efe17b461b4aa5954a0cfa461c27f118520ce40685ff104220ca547c9e50aaa05bc12449f193ca155457749bd8e32304c3844499840608044f884328527127414943b989320ee24c4c8ed1556306a4b2c1e9054103761ee866301b909a60e889bc829b21443118cbc81eb05044de40dd84d2016426180dd01ea032430a861313be0bcc4e2814d0d5626a430f853714960af42be8207011a0e045c08b290d3213ac1c6827f0e1e0a440888a1510e2) (ReplayFast.packedGroup 6 0x3422134c61104d21c6464b42698c2210cc39489e500a214dc24c815f0f0e198c33341c580b2338c08840eb8cc6014426182690e32262c38787d70e121abc148861313be01640e284c304d21c6402c870f01d606ec38486130d5e1d0417341c5892a1ff4493874106b2071417142e78c2617743dd8b4681d7102c13489df0e321c24309870f0d5e1f5c4c5856f0ae2265c31d83dd00a206740c9846d05ce229445388a3111e281c15186730cf21cc440488b119f2123c3fe832906b60ecc2fe84ff0a6e104c34080ea85df1b641778a3285cf33e4028840b08da09a44ef87fd06b6123c0c9819d0e321f5c38782910d5e1c244c5856f0ae2265c1ee8537117e104c1718933125e22ac45980eb09c2184c395872518de30e42d689b107ee0b9a270c9e502fe17e2075c19b033a27b4075872b0e4a0fdc2dc805909be15f428f81ad09c215e22dcc5fd0ff2142435e8c8889c321c44ea42e3932e18ec38c82a30ce619e4398880906520ecc171874d0eaa2d1c5d182ab09c20d22171c997117220042fe881b05c5102e02882690c760f744938719144619cc3988495101214ca134c2691112222c5a38bc284d3249c205856f0ae21f1402c853700a2130c41e8269107a102c2b785710f8a016429b83dd00a2130c13f871f0e2e277c433849519521ff411a82010a1a32fc20989e511920b3c53084330e560cd44f68291070a26c45128171014a23442dc880c84d3262c38787090522184c4ef81bb0bba2d1c3dd879f092a32a43fe841306b201a413481c502e607444c38d42917f26044bb84fd00b20f74261846d13be2cbc53888db19f2279438587fd05120dc23ddc8510c46281442487ba83770a440dd45b990b616e2433cd5910c120f6243840a882708042868cbf13ca00045308b4718de27b211ac7fd00d2195c11a8159198d102e29b83dd0986102c43383dd098609fc4ef88bf130225dc295853707ba130c41e8527020a036c1168b2f14e2103420948bf892a122a433c8bf092a122a205c3dd0986230c43383dd00a2130c0ce870913be102c67c848f092a1ff428189ed1555230e24a848a917f26044bb852b0e1e20f41488527020a036c2718b2f14e22a3c4f6483d84022cbc4f2450386b60ee429b83dd0a4614b441e85510c49102e1008cbf13ca00045a385dd18de05c44f6840b059a140c218486787ba130c43389df04fe01440ce8cf9091e12543fe88bf00a2277c24a87fd07ba32fc461850315561c2c26e8d0b1785230e4648338917f20f44f68aaa90cf1254245484b818e22fa41ec53707ba148c1ad83b90a5a154458789f9152e0a1c4b284dc8f8b1f5c4ef827f0a6e0144308849904ee057c4f287878bda12543fe835f06b201ea391c9df0b6a289237bc9e5051203245a389df0002123c3fe817f01b60d6c26e80a302c609242a68d5a8d2f1844627468793de21e443e820315d519262758acc8c53138c124462584ea27e2092c5cd12e5043e4f282890402093c050854d021e04944fc460984061c22247c48f06ba1ff21dcc56f077117e64f2828904020d741af835909ba1a14351854d0aa62b4c5878b6e8b6b21c441f45ad907a30e2034c35906be01a2279ccbf144d03ae4f683e71952130c4f282010afe0a240b784f305960b344f889ff0d0a086c110803f01d515f629d80990766137c1cf45798a56152c40880a51ab513ee11482250d521822273c1930543273c0ee4285806e0c7a133c68317c20d220dfc7190c7619e204fc9e50402027c5b585530a9a27e41458275050a04ac0df82a080d301a413344718e4a0fda205c9ef14c2102a22bc28910d5109e343880486470c8c192880a88271ffc4f2440b997e33ca0e7cabb132a073a203c64317450146179805087ff27bc34f857887fb27bc34f898512bd01ee342807b067d0f864d2875686af07f460e431d8126030a16ac31f0e7e30720a2ca43086d01463318050827326a4312828913c904ce4f786ab173103d64f6816f1699014602889de81cf07b419f4063828a04e2028c0e700c627bc07a89a5061e0af415b813307e20f841fe83ff10fa1d5c10185ed0cae1a1402882d5195202c4275831d063d04ce03180f501ce0adc15e89ef134a0c3c0998c1d06ae018c07a861110ca0b421abc059051232a4058831f0146175408e84eb0d0a17b42bb86ab11c90c7605185d485ab1dc44d285ff0fb618445ba42d193de1c8c3a1413384061d0a07ac9ed07aa018c4f780f50d3e26145ca886102661854309838082672ef441f40f58986039c16a80f519520a2402c806313de27b40b782b70e7e3074058831f0146175427582590bda2bac12985490d5621ea07ac0630c22219441f841314960af44f683d500c627bc3088865108a0ed441f813301ce05bc07a89ed07aa05bc205898106ae2d341018af081eb101c4f683d502de130c2a487db17e230dc049825b063a03d45a6855905a1101e20389ed13de242464644078e16293c61b84070126096c18e441393de1a7c4c28bbc863b102418e822b0406199a208cbd7111d0c762048445080e0c721abc411082617b418ec65704b630da142c285192104ce4308a0c825b04b4099833e827304e445e430f93de1a7c5cd430d8ee6236a175c3f710210b6e37b89ee85ab051409c80f4854f033c11540f593da05bc21b40e793be018c4f789e50d56))) (q (q (ReplayFast.packedGroup 6 0x277c5bb8573190908ce0aa8233037909a66fd899d13d9094e4298990839f127c4a78c05183220943018cd7186a1d7c2338c71120d0146179805080ab155428f405180aa01440e783f11729073e02a805107fa01544f780510e32073c64e42358d6e0b2c21d41cf93be03244f6805100aa27bc26181cf13ca05bc1878a7311b61c2c3f182cd046a01544f7805115ae2e5211ac05909d6175405180db0271073e02a89ef00a22614099405180a21e5c1e7414182b2111420c4051828201544f780510192184c30a89df039e0fc41ea8a5f13da21d44f2828902fe027c4d282030b4621f43b6854912b217b447441cf93be185430980c9028201544f78051092a08d4144817f19f21ff41af835909ba1a140ac84d30d0e153c44781cf13d908d602a89e50c2a27bc309838115b903464f7898101a1073e35b8a30838f0e0457a41418cc6184402a886502820f5416889ec8283184402a886505a2015402889ed02be12544ef87fd06b20d7c0a086850c2227bc4328845101200e457d84c3038e275c35986b50ef5071e0e38773059a2adc39f8aeb09c9071e46d86e117ae1ee42ff85a30fb621ea087c78315a103ae0ad839081a3223c43c409f93de153c1f0405580aa277a034c6b30c41015602a83dd00a2130c04f80d100d21a4c34d869d13ca33e424784950ffa122c5d085710ade2f0c144805901922d1c0bf81cf09ba1264270406981a2027c02a820307ba0144261853700d2279414483570bda33e424a8ca90ffa122c075835906be137427c8ba680d3034429b809f00aa080c1ee805109861a9c3548cf9092a32a41dc86630ffa122c5d0835f0ae208d4034827517a609ec32b8ad301922d1c0ac81530002137418f840b00ce13e459b81c7066a107c61c843a81ab054c32b40d18c222d9205ec153063d027e02a80d10d361a740d080bd00aa034434989e505121a6c04f8cf900a212543fe835906be080c0648b4702fe000419f80db02c6019c12c825281a302f40288cf9092a1ff402a82030a6e043c14487870bda13740bf80d101aa0ca2087c9e5090e027c02a86a70cca014467c80bd0a6e0ee40878b59168e000406d806701921aa435584950ffa0d641af835b091e080c1ee85030a462e844f68c3914621a640d4850d051e356a087c6a90d4e1bfc0d040bd99f2014424a81930cca01543088865107e21144048731017a1a6c34e8ba0817b12543fe835906be080c29b80bd0d4e13ec5d040bd93ca1dfc342827f02e623f4339409f99f2014424a866500aa080c1ee80bd19f2014402a8665013e1a7438c80dc817b02f4349869b021e14bc07e86f70d3a1a6c0d0410f817a1a4c4f2869d0d361a7c24a820307ba147c28e85530ade1bdc0d040fd8d2627942b8855314ed03ae4f2828900b20ee42fc801f01d502f602c84950ffa066c0ce820307ba02f429b83b904fe03f41dc853706b20d7c10183dd0d561a9c5ac851d168e15c4000806908262a9207ec9e50bf20a242f680eb88160dc4464409f8c2212543fe835906be0d6c247820307ba14dc1dc80bd04fe286c13d8bd30922279414886850bda137404f886501b60b3c2b38833014a14ac34440bd877214dc24a820307ba08d43c3857113ca1aac28e405593be043c38c80550192325a02ac66308aa02f4087871904d2016407583dd00a2130c67c84950ffa122c1ac835b06be15c42b784ef0d5e1c243878bd1083e184c14884eb067e16b450a817f01fa00044f28a4300aa27b222ac53701d609a467c8051092a1ff41ac8665021e1c64387829107ba2f44077841f09d6137450a806d044e32820f4c45508b62c3a05ec10f0e3202f40648c96817b33e402884950ffa0d7c1ac84c307ba198c247810f0e3209a402c80eb0a5233e402884950ffa0d641ee8663091e043c38c826900b203ac38782910b720d6c1af8359092a01641ee84c3077a0cd446480db0a1a2f4437c81e9017a074a2dcc11109d614dc5e84529891615c42b7870f0522126427085ad09d6232419a81c489330d6c02c85290df2356c58780fd09ba16e40f48499083503f603680fd071916b6654805909861384077850d0ff60c7a05ec0bd016e106a286c4eb067e027450a44e18b72106405f8499816e077222ecbcb082d0d8608f812109d6056420b841908ba0c12087c26901d60f740288537021e33e424a8bd10cc61ff426e811b16ca032424c410f821e16b429b80eb07ba0144261887107760ef41b088711ab10d8624a8bd101de0ee4518866309161ff40ae84f90a1a13741af8335046a2d94127827515a6290c0e389ed014a2ab44d88bc50ad62d1a087c5ad04d214dc02c80eb07ba01442618cf9091e12545e883b9195228c4331848b13861ff42b8835909ba0d6c1b084eb0816298446482cf13da0cd424c810f19aa262c27082910e561c9438f8a250aca0294406880f10b620741fb8a550c8a24f447788d68817102c18f45b981be02f40ee4567802223241678567101a14ac270851f0402279218ec3a7073d071e22e81c70386116c275831d067d16b629b826901d60f7402886650b5a33e424a8bd114621ff40bd84dd09d612640648bc28b5b16b44388d588b5b014424a87fd067915e62a78bcc89c314ac4d489b10a3e27b45308cbe89332f3c13f81c48827066c0ce80db081732fc058808885cf2a6c2b242e38c6a) (ReplayFast.packedGroup 6 0xe540a185b90d5626a42fe80b10bba0d343068087014a0cfc408880d00061d9c30e8337112e29aa2dcc9df09d60ecc04c850f0a2227942dc8cf501622e3c18f45fd9352279c5eb8861069e00ac1d685fb10221d9c52d45dd93be13ac1d980b1171e0c7a2dcc4fd0a2200ac040807f049916b6001861c88cb277c04c82330a1e13c41cb440d89fa29940be813d0752194437e436d816e02fc507423384660db2202c03f0d090dd64f386ab13ca143c27e851119ea0c7c015808104b609321b6c9e7081a2f5c2d14233881a277c1b6806906ea09fc4ef802713c20db4034850f13ce10140588465069a023c298889713ca08cc2cf446580d20c7c258810686eb009c4f0843309fa14444f38709112e0dd44f1834d005632a418f440d8ece1e4c46c87ed0b19101601389e106da10cc27e851113ce00ac04a83750e121c645f64375912e278c20087f30fe216244bb86cd049d0db601389e113ce03243098b47112e08ce3138171069e277c034850f09fa14445328233013233d4306868913ca02945fa877308c908ce18f823304fe086c387824d13c62f3406d805313da12f40dd423393be0264083c9df076600e4405406986da009c4f08233056a0004278851113ce15bc2b8806906da009c4f08233000213c427e851113ce299430a80c90c262d1c2d189df112e1c3c13f871909620304083840d130225dc4d289ed0b720b24275838c820f030400085a3112e189c0b882b513c6041c32189e505121b4c3b889a508c9041e1ba8b4f080a041c67c8ca080d30bdc219869f0d6a1aac034889713ca124424a827f096208c44ef80750ff911964bb87e7101d0dd620f846508710db653285710ade279c28884fd09e2143c119836d05220ad41ba8a650ae215bc4f3851109fa13c4287823306da277c14882b5002e000400a8b470e021c0c313897702e21b244f28249014233e44d289e3169a0ecc27b8495081a1cd21bac9e305ee10041da8851092a277c2fe897706ea103459489a501ea27921bac769012a0e7c03f8aea86db0ad43f88981080203240ac82f713be005c00888c906da04f42be436d93be02642758cf9076612541c6857d185a1da4198827503860e8c0c489f884670ad428784f113be0ecc4e6407584b201d20ccc9e3067e273c05d880480eb096c085836d06ea0cfa013c5ad13be01d401384f10a2200ac049861880eb02c403a89df00861e8c27b864513b901d603a819313c501d64ef85ad016217744ef8043093a0664288802709e209e41198075067e20a41da8bc68333009c4ef82790b5a143c27885110032007401580610162066417c8b508bbb1e3437c89df0a1e13c433f86ff004e277c04c82790a2213c467d850f00fe17745da859c8dff0264592859c8cff1444278802713be09e404c80c119f6143c42089c1176a01fc33f46f993d621442ce46f793c6273c19f816510091b860b7828904a91a0602d87c282731854309854f0e8a0cda013c02713ce16b428784f109fa14445328bd70d02032430981388d7b277c0ef89cf09d6139604a8a208273277c4f1819313ce1a7c24e8043195204e428589850fed04e64f684bd06ae27ac27289e313da12f40c9869f0052223c683813913ca284c0b78a8f0142134a272c653057a139418f8087067e273c3bc804d16460a4409c870f12162c82340c8610f2e20fa33fc4eb0b5a00ac19f80b1137519e61d78a428c430284124428585fa0a12043c09d010d17e624b8bfe8053260c4478976804f19e43d189e7004e27ac2d684f10bf20d3c68a80288bf3277c3d184f7016217e41da858c8bf3277c02189dc8053054407740278cf21e8c4ef85ad0a1e13c44f38a650bf219e44ef85ad0c42009c01489df076619fa2fcc0430766294c34080950bf20e7a340c02b09ee0d3404783950d0214c435d468193be0ecc42e80ef17a205ec0a884eb01621a0427b46bb93ca1aa65eb861e89c7138c3064681811e288233cc9df0d0219e405c469193ce1004309834f0f321632344c4e3118d1a064f589df17b22f1a33cc9df0a1e13c467c83b301320e52310c50f09e233e41d9839517f61882322c3b50b1918d65fd87348c43023c2ffc02b063d098e4c18b2c84c31f24130826313f117e603e83cf019228822d6c5ad13d617e404c89de8bfb1ad4359877a8bf316b44f5850f09e217e415a89ea8bf30e541d989de8bc32c942ce45dd8192277c13c80c115f20cfa2d6c2b70b59175e0648ad513bd16e632889e28b5b005c00a89df09ee2f64299456782b61aea02ac05513dd154e42287df1029115e4f184c300b2115a297c27f0e322eac4f0452b954624421cbc9eb16aa0e5a281c9eb00fe2d542814529929e278c5fe8c051a9d147661e86ad18b22a52286c8610f2e1dc43e1450380fe01dc1cb44fb93c2125c0ad89cf032606e2277c2c1073d13960b58c7889c327844ef8043162e28420e7c49f129e301460c8c3f0d22175c0e741e183c22782269c9e303b21f8c4e74499924e2442247cc4b0f65119e0518cdc837306e44f0445b811a03aa1efcb770ae6239a16ac3df05a911561f38b4e8123003426f8091118d104e6078c1113c62abc07343fd8d5622621f0c9ef134a22621c8c1f50ce90dc64b089630bc1049e35b8a43009a0a1c093811086af277c04c827917550c3e200884905a31e4c5a342cf96ce)) (q (ReplayFast.packedGroup 6 0x1e427884fd0a2215c402380c902022f441b08739067d011e07b803513d6299401389e113be286c28782f7119204f400a8079195213f42888adb008e02d44ef82f7019a2eba05ac0b50d461cf419f41f3811a0c7a080c001168e005465480b50bb627940b88289049221840f940f7806a27ac532802713c2277c654850f09fa144407b8adb02020b7c17b82b7119204f41568ca9016a093a156c2ad016a1a8a16fc0f7006a27ac4ef8ca901fe13f4288831f069e00ac03f80710b3e2daa156c2f7004e278401a89eb08020ed40238adb13be0cfc154c03f009a012c529805f055902d600b8861016909be00089e70d3e1c643578985086618dc19b85e70e7609ac0ae863b046109ae05284e90d7e1b0c5b54231856e03ba080c0c5020103fe4f38a6513be143c28886ab06ea279467a89fe81ef279c01a89eb13be32a428784fd0a221854064810101ee1aac2d1824f000217fa07bc5110a1e00d44f58a65004e27844f380c90202277c65484f109fa15c407b89631302261407f80c90202184c4ef8ca90002005c17b82b7112e2d1c46480ef027a05741b08627071a05c410d824d179a27b4430823081ff0c7c01581530ea103de288850f006a27ac53289e701920404309861513be32a427e856f0ae209ac4f386130c22032430a89df1952046c043807f00e20e3459b8b6b10e2060468d80f701fe0c7a135c02b0a1627b44308231863e07cc07f8d5083e70294439882113da20442cd84bd0619062e15b88c88203231c34480a51042177207fc2b7016903de4f684bd033605ac5a688050386062c08089f8816b0c7c27b88c90ee620842fd40358a1e13c44f3856f0ae2299407f80350c2a0324309854f13be223c4f683b3013208cc30b82c1092a13bc20f8c0b00fa0e8c4d68275148500d64ef809901ee07cc01589df076632a407f89670a1e13c45328035069a0c7c27b82b511920e543b988610aa500d60f9802b006a277c1d980ff09e213f453280b503e6277c1d980ff12ce25ac01389e109e214444f386610d5e1c2413f80c1101600fc206833e816b153c44789ed04660b0424a80b518160bdc01f8b7883e7277c1d9850f09e208c44ef8095195203fc4b3850f09fa144453284010fbe03dc03f807116d618342fe82fb10c20c7c0f9881484630b045fd41f38ee6276207bc3b30a1e13c427740b5892a1da4198804b110205e41cf4035806a218c43040358a2200d44ef84e301920e0c05280b510e220343b980f7011e143c27884fd0ade15c453283b30ee2178446589ed0ca2060413a8a4282e709d41358230824f03e40b982df0b5a09ba05ac9e7006a143c4ef808f0a2203241c180a509c6021c30884f109fa15bc2b88a6510c216744068811164a1dcc3b883a513da049c328403593ce00d401589df02360e5c30a80c90c22184c0f9815313ce00ac00f819b002e14445328a0b07a627b405a854f164211920f9c34f0c4600ac0f9850f09e21444154439790c62182154c1530ea61d4459b8b25197907ce04a89de80d321842d4403593ce00d4034878310c22f5c3268380806b00d4430414d8132277a01ac15d029a143c27884fd13ce15bc2b88a6510c6185406486110c26277c1cb80ff12ce0aa42a78b470c4600041748849063e014c0f9809913da2c945da8035073e01f40388b36873f27b419f86b71a710e5e4f386130c2a223c07f414d90e22f744f580ff113e279c4388863168e22744f3887110c6184c0a680ff13d5097659c811683e70a1c08f8b39022d050e43085988243362c2e240ff804e278403484f102ba311431d851101fe277c1cb817281ff279c28884f1004e2784034815d188a18ec318850f0ade15c45328503045e03fc090850313ce13c401389e100d2057462286310a1e050c3098b4713be1e641d98b49137d050e01389e109e201a40ae8c450c62167c20083b5004e278428884f100d2057462289e315b6140c318850f03e60e5401582b513be32a418f834d0ef504864f2825b00ea00ac12c825b04ba277c0a1861d0a620ecc1cf84f7024200044648cc5027a101452945038132277a235c6f30ef5011e4288400806b277c18f8035008e2de433c841c808f00d4023846d08d6212a034c9df0a2217a404c80691352278c12bc9e505122baa034c5e912d213c40348c450a1e095c12d85031a0e279212bc51113be17a4271850f0ade15c4532802b09ee26a44f2825704b2097403a812100220ad4464857d027a1a1424a8c288c3b277c15a82bb01620cfc2758b44824313dc4ef83b301620c7c5c78039024213ac39682bb066517a64ef83b309e201a4622802713c2143c27e851113ce2994177865701320e5c4bb8981072a140c15a802b13c632a418f8bd710c20d3430680a5101a1dcc3b88767169e225c2f4439793be026428784f113ce1ad435986ab0f32279412c825b005634540a142ef8d3e2cd20a1c9df07660e5415a814283e7311404b8503072e08bc0388983172625da0e6c2910d8a279412f8aea839727944f181cd03e6072c14389d5141e21c40b882ee8bbb218440841438a620e641ca831f02860cfc01a8b78866b0cd403945b9851205fa232c9df012a008428784f109fa14441d9839900e201fc4f18b6b0bfa1772119c2c117a101a60ac823300d2009c4f0850f09e214444f389df013211944308bd70766) (ReplayFast.packedGroup 6 0x10364f38663137910164de89e687a726c455a43a5904613521d1c35310ed0e6e5398af1154222621cbc1d9005a30021c8c9e7112e26f21c1c9ed087628dc21b43758d1619d203bc07700da092a1b6c07f00e2092a1b0c2bf10b90cc66c08b61149905e64f582bb162205e450f432d93d60b0458c430d812a1adc5184131856a0e52095ca1d026204ac35b42fb976e0e6c21b42df85662eca16dc1e307210b2624e832c8217042c4f6425580fe01c412a42ad91220362016c1d9005a0e12154c61110d220fa143c943155a33ba137c491150a11a2127c52b122508d60dd82239472074a110c171070907ce0648aca83d7221c63341d596a627920e6c9ef02662a8456e41cb930221e20e1c08f0a6106de43089a50ee229ba0c5c495185505ce7278269098a0b6c5678ab282170b2c5e04101812e28aa07fc663151503de3bb8d8e81b3250c3cb8a80816b198c4f04093822e0444052887113522032043c36d0456035c05d8a0e810b07442b281b7067d01e63a584b28007000c4f140758f2225440ea882d1aad01864f68235067d011e4f28685067e195c05b824c806b0cfc15e85828057268426d402993be00fc08e88c08007000c5e1402790c217ea001ca6513be32a428784fd0a220324001808700521dcc0134029804e1dc44f68b4f02d601e2013c02913ce00d44f580c913be000c08d85110a1e021c03086130c2a011c65484f110c2187c2fd87dd061e0d3c18f80930461000e4f380610d56184c06486150052026c01a89eb14ca009c4f089df1952143c27884fd0a2215bc2b8802b00ea000c14880850ee621844d485fb101a1f943ee80a51a360c3c46389ed0cba0c7c164870f073e09fc05a408594ca15c42b7851109fa13c4287803513d600a4030802b00ea000c143829113ce1aac30980c90c2a026c4ef8ca9010a277c01389e109fa279c2b7857114ca1dc43b389ed0ca2225c50e88af0e1d02d608e838c8007279c35586110192026c4ef80b50ee61dc44d489ed169e1944221817102ca1adc2758003007e013407481170762029452186d903de072c0b940b58c26032430a89df1952021430986110192185404d8ca910c226a440a880d0fca029468d88c713da0c7c164839f023a013408b40859352218404d8815101a1f943ee80a51a36163446389ed0f46237203cc31f09ee062a03ac9e70c2600a404d8a65004e27844ef8ca90a1e14c418f84f700020adc44b88c90ee6279c03086ab0c26032430a8029013600d44f58a6509e233e443089a90c3e20345e886cf092a1c3c20f827f194101864f38029013600d44f58a65004e27844ef8ca90a1e13c427e85110ade15c44f2853100c20c7c000808500f227944f389e113be14c46548b47069e0c7c05a8cf900e902d64ef89e50a6213dc654831f13ce18440648495056e107c4648bd10ee604fc275838d13ca0a24127821b067e095c0268ceb04b901e61188cf900e901864f2828909fa144401581690c4100a602389e7006a27ac532802713c2277c28784f109fa14442b7857100c2000417b808500f200d44f589810d62009c4f080610002279c53289df09fa14442b7857100ea00a41128589014a167c6a88b6313d900a6532802713c2279c01a89eb0ae215bc28884fd13be018427886b100ea10041da843315b602d44c0800113ce1a7c38c86af04de18ec35f86130052225c0e6870e816b000444b866717ae260417b8001111e0cdc4bb85db02e21b244d289e50d4627b45a782c902060aa403d40798462125415b8159083e23243b9813f06c22f0c06486110c26225c05a8001168e184c0648615056e23243b9815902ba024c2bc89ed19f20adc20f88c9027e0cfc4ef87fd031203941d8805f01b2107c4ef8a1b04ea01e44fc845f0bbd03661c68223116e290a05ac9e5049e0a2419f804d0b9e21c45ee825d0ffa095c0c4810a8127277c0498d0b0436030c052886113522032042c6b50d662d1c3bd407593020bdc00086150c262d1c44785db12ee05c44d28b4f0206341c4f2825700ea12543fe4061806a27ac03089e713be32a407f850f09fa1444042831f069e00ac12786911a2a20ec2354085869a33d435d406194ca277c654850f09e214442b78571092a021453289df1952143c03080b513ce00d44f589df00c20b0c65480ff0a1e13f4288840b049e0d3c09c859e816b27b41b2840a810b2f440778153063e02c4043808d010a0294430807910e627b203cc41f13be160c2248441087e00fc566838d07621892030c2c3092a279c01a89eb14ca009c4f089df195203fc023850f09e213f4288856f0ae200ac18f806100f202d41a682bd0586277c4b185950fb61d1434c8401112e0cfc5a38003091902d61a68cf513ca2f5c68d40798ff2258437e406193be02c415e82c3073e00fc08e807913ce27ac4ef82bd073e047401f800313da32a418f834d01620b0c24a80b512c616543ed8a4700c2100444b8cf5159a09d45a389e50762290c27f863d03d502d64ef811d01621a941da8acc80f31d6c1da8acc808f277c65480f700f200ac0f982b714ca143c17b80f700f2279c01a89eb004e27844ef84f109fa14442b785711436011c1da83b101b21004080823117a21254110841f038633e43fe8189199a22dc4fc404781ee279c01a89eb14ca009c4f089df1436143c17b88c9027a))))) (q (q (q (ReplayFast.packedGroup 6 0x15ae398831e84bb278c15689d082230444438825c87cb0f944e144e98a921dfa247cd25091d049e1608736801b218400689eb134a0d3430a879710921bf409387d90a161acc09c439980b2119a093c6fd0fb62122006c861001a004c26f80c9024e0294661412783860d344d2856b01e2279435587971122023c006801309be00545a389a70a6a15a432184e90fce1b6435c8849076a32fc093839888b700540068cbf08b522ce284853d1091186604c8618916303ec32b45bb8eb20c9a015c02b0b7522be1d68392914f2efc4f1486993c607d445343ef8cc60fba111c9e3099605bc434828900b2088a453c9e3051229d2452c9e10576127468948a3808a010c339481d903a27ba441c9df016213ac04a8b8e9103165465647498e921f0a43ecaa713c521de52b8cc88a4f14ec290800307ce149a263ccc91916309448b444f877a131c2274817902e27aa43acc3b000b117c5f08004865b27ac1d9832c90e727ac40b8cbe90d3278c02c84cb0429219e4f682cd17811b3600a82b7196919de48a89888b131b3433b44bf930616220edc9e303b612fc0ec457980b216c210ec1930046007c00d84bd0ded053e1fa814e83f3278410e81f9126a16fc2bc485d93c627944f684bd027d20f628889a509c520ce5c68123171520a6160849507aa11742c184dd18511bbe49e891f1235097e377825f13c920965dd84bd153d208e1118384903b0f9c163481b857a0cfa40bc3b30e6118a628889a90c5120264bc89fa90031474641459b93ca27b41f3813e8a431484532851e897302942cd447193ca13543958470826b04d43d488a8895f12bc25c89f883bf077c4f1450187e2144428084da8ff31db460f43a387460cc209fc9e313da1ffc2bf813f00dd1bce14686f28fef1dc459942ef91020bba3fac4a90cc627821c1c9ed0596110c1c147e5930e28823ebc9eb06fa27ca3e4c53707ae148a3e2c95d12da309469347bb893e209210ac9e302de2cc20d8c215042206c218bc317060e0c4c4fd47b985ee23221f0c88107c11ece2a285ec8f570be439b47a98e5604d23c8c6130c2a0b4433642d593d60b5458c4787867a0caa3bfc9a512ed1d8e60686848ec32d1c1e7475b93da234455188d48eab315c63647538e82126239ec3f3052519e65f0867882ef0ad450c417582ee05d2345c925193d0e5e39e89ec83bf058c0ef868a80df27940b7802d13e22a3c03783968e9b27940b78a8f0492144444c4749853e1f3239ec64113da23ac43f88d08e73278c0b584cb07090b1e4f7855509c50ace15982c68dab0d6436a473193d6026429d81308e5b27bc35983e08e3f016c5dd83848cfb18ec33e46319202180448343eb8cd20faa110c221170915de31889ee84b309642bb45bd8f2e16f238bc861107d1c363d587a90ce51c1e24a8abe8e07152429a88788e030ecc02189ca89171254261848a8b3f153c2cf46ff93de224423246f993ca05bc3fa42a98f2e0aa2224c4490896114458746f383f207ec3cc88610f850dfe0ae837e8083127417980408de30afc66d46e587c227b22afccc90abe34c236ec49f19811b5615d832e8d9b29fc33846bb876a0c3a2b3c2b70acd1ac64f1819d00a609c2352c4390a2222622cbc59706c2008427246a3819220fa219c43313c11a661eb8a430839181e51984ff0c0e0d2234ac8930e911a462f8881f102d1a2e4f181d9142e076a344c663049d19fe449879f1231070634981c08cf31a0c61984128cdb0cdc3b38c1e8ccf1d044fa4631910e18c232ec9df0236308a322c9ed12861d8a1cbc39702ca0cfa31ec861141918de27f8761004d18ce28889a909c518c64c188788c4b1d04649408b8116027446343618b2e0d82099c5490a6a04ca311c93f128e04d22a3c5110a8d188624e84f70a5900f60f1804d023a00f4017807282af077c0ab81bc8c3f127402188288c1b0afc07cc0f9072517fe4f7853507ae01522fec9ed0aaa0f5c52445e98956125412745e193da250c63e45df80a20a4c4f045dd95d620322e1c43f15d116a62d481fb03f21dea2dec8911286243a2d6c6e5049116a630a89e68b3f26942328a871131157e664855f0faa34ba16ac2b905a916662f8881f13521c1c5c345958f2a34022c4c9ef1a0614822bec83f109203241da84e486c30cfc35b836081a705c40b786d4819b033406983948af3278444b86728acb14444d8858f13c9156e02889e083bb0a2402c81dc873715541cd44e593be13ac272833e8ab3278c25e8ac48aa70be44ed453184f22a4a0dcc9e102ae077c0dc452d83262afa295c9df01622f3a0a0cbf11496050228dc7090e1a278c1488059070a19940ca89e08a2315644d989ec8a1f180437889e480d30294034442f885e303c1e58b0117d22f9c51e8c108a0727b44f289b50ab513f62558938881f277c022840e89e31a54319439b873627ba0e7c66d039d13a60fd857884e309c44f1445588aa27b2048c207012101e6441807887df29e44f343b78a5a27ba1b2c3ef06c90a4e179829285030edc14044e393de170c28d426f84de279a26dc97513dd070e1be81c289ab27942de86dc898b2d644f3448d8fae279a235c1ff19e900de17f803686630cc46bf4465973e27ba22fc01d0032104a21fc023003e104a219c043138d06c60d889e0809712540254131826227aa1fec3fd13dd) (q (ReplayFast.packedGroup 6 0x28c41eb8e4f117e03fc6828c071a1a34ac691897319921c1c6bb8d8d094e200c5ad8d95172103de34281d5014a1772006c9e30d661ad45d087050c2a0e044ef861101921aac4f280590b72058c0118331001a126445f400d93c6277c4e8861113c6016435589e505121acc35a8ba10e0a18541c089110956243c5dd8b470002277c06480ff0aa60d6415e82f5001a2f9c411804302d20c9c18f898708cd003635986b5174218541c080ff0e0a277c6ca8de50d56184448789e31ad60d8c34f8c3516ee16941e584e9099e174c63a8c83098227943008c4b16ce12c44138c3d18a6300c36e8d051a1a1b646958973055e008c5dd85730cda30ec3e788770efe35dc6c68b911172003437f8d05091e1b3433184991c9e18445bb8b670ae60e1c3368c3d1876314c6018d0d0db21f3c3af88770efe03dc6ca8de51c4620b44be82af02e6357c45b853282e735e46c68b9102e617146c48d6b1ae503de6ca8de513d6355c04c86171abe35ac1988d791ae603dc4b98d891722129c2e28e23055a09a20b1c6ab13ca278c144890f17761a7c1018685067e095c0b181d3017e10ac32b48bf93a2277a45cc9ed1c4637942d7838316b60f5c7278802916f35543f88d56916b028c02c84eb018a175236dc61115f5154e1ac85528daf1b6c0dd86d69137057431d853518891d8e12d86b70ec521f61ea8a30893f127c60d8bfd0f75194e32980349047208c4f1483790c20a9241ac66313a2278a2e0c66317610dd62e083749057339460186ad105318043e2482798322b241c344bb90be2b2433643e9939e0cfc0f68306859b0fa416684ba900327944f48d50837f06fc4f047e786ce20ac41383488a4f155410085268f93218441f47c59892217a3dac4bd09cd107620e8a4b08311ec64f382ef0d5611a23d2cc2d08ba2c323cac9e5189618043c5cc530d811a964f6816f0ffe1a921c3c38718362ff467f47898caa24a443e8be68c1b133c3064221910a088237cc6f913d911f62d2847c8f0334fc617477f9a7e30c23afcd3f12e11c1e69e8c308dbb2e943e246d9974a34a2366c9b70f891ae64db8d2888ff31ac23f46ad98d631fa217c42f18810f2e1e58c408d2b0f2c621400b8796002a33dcad911ed19b656c88fe8cab2b6461f449f893e23b22fac49f129d0e1e1c388ec81bb17d406e463185e620a209fc13f13c901be03789e2839f073c318463f833e1c3a2cfc59f13dd18de1ea8706838307044f345798f3219b2176c89305d9065e2bc89e2829f065c0a743e187c227ba2fcc7c913dd072e0e589ee84b309644f24589932624c2294c2830c6d0c3e18789e687df0fbc4f3421d843a278a290c52113dd12ce00886cc891b1e2c34a43cd8f6e1ed4339438b96ce0e2c24f852918ea127c4a783cb0bf21a4c1e687190cc612321c5cc75093e253c1e5852909660e2c641863f0b1101e63c480788bf312cc2fc4643939e182a31fcbfd13c62ddc2b98c5c8927279c4f1848f1a0a127c294863f17fa124c5bb857316ce317231fcbfd085e12cc2c484c118ea320a1e6cbfd085e0f342598c750716320c36e858887a30f444e7460d92a618322fcc38b0bf2320a306c8010715180e496878d122117e662186ac8bc315ec44e8b468ba72794625860112a916961c3894e8b13310c61f86ea8a170f9c29644e993ca312c3008754891f123c58083cb09d2123c58083cb0016142c61a8c4112a6256c28e849f131113a64f28c4b09d218044ad8c6d18ae310c24f89888ab72794624882f0ea9142e2ad89e10a1615cc2478b0107961a5c5bb8387131212cc621895b0dd630fc5b38ad88ab7123c58083cb093e26242598c4312b61bac58d8c3e8aa70af43fe450b891e2c041e58c770b4a12cc24f8988891f123c4f144e998962794005860112a912ce0058c4312a5123e2478be717d22a9c24f894f0796002c2948c4312a6256c28e86ad0dd630d461f860317fa1a5c5b383de89632ddc2b9847c891f127c4a783cb001631dc2d289530a52310a076c4eb01d9122e2c489e08857152429b84da827704ec031832688071d7c2474389814a1444546430f8e323272183c67b13c10246009809085df00344ef42ed8f2a12ca170c6b7195e178211ac9e3052205c411a42d18c262d1c5d084b284bb1e943d88848836f08042f641398bf20a12023c2f301b6122a006c9a505c2218437e8139061e0ed420180c9001a269437e82e10272218418783b50fb227ac18382ed036e184c5eb825d008e1a7c177850b12f60b441c48835106e174c5a5842a88071f641618b1885a31f644f5853505860f743068393075a08cc19f84eb1689011e28c8505134a1bf4170813910c20c3c3ec89eb0a6a0ed4161861317ae153c12e83dd0192026456f860d075a0b4400d8159008e195c4d380fb0ca90b4619f84eb168900364f0825d05c20f743b8800d134a184c30a88610dfa2d1c16881390a9e000416189430806080c34f85310a6e056c3c089ea880713a428588b50fc217e44f5831f050a0ecc2a987cd0f4e1672170c25d001a269406489e30d6607ec112850b0dfa21841a787970b1a0ed43ed84f70d6607ec112850b113613a41a7877105c2250c1528059080627ac08282b909620e52201c9c5063d0dc6511855a854b1d2415242e18d6619a431f889b07ba000c201862713c20b8424b852d06e1) (ReplayFast.packedGroup 6 0x10c0038aab095206c20c8c2bb09c9048e2568280800f001c1ab89ea800f015c4ef800713da27940b78289125e290402d89e50f2e0a244f6816f0f9208d410088c880670644019400780ae277c0918299053a103c0218007093a06c2003c123053a0a6c003829484a71c6c4918252852b1e5c3e48294824727b402d812284c71904471411993c21c6431d89270cc60a8c24040578232172c08c829d0532015c20789e080af277c02b83910232098c1fd83c713ca0a2414f805b0f2e218467386a307f2177c1cc817f130e0d8a1fdc39104c61e5c50088dd168e2f0a1e3c3eb0b92280413683368723046414e829913da0f1c1fd89df0086046414e89ed0532103c1c88ca9093a064c3cb850b05ee0f3c45d80c911950fee4f28d510142098c052873b02de0a24497855500b608d21e3c40f13c10e4608c829d0536001c131826d052b17243cb85950dbe1d04696875d123a1ef44a3892307ee009a135c6930e3218ec38786c30d7d0466131899700ae046413185db04d6176c13185f084d72794144887f0f2e250c500877110c209ac4f282890d3a1cec30985e3014a27f4303426b8b8209ac14a8d11182618ac1fd8bf284d71e5c1e7411993c21c6431d866315562c2c4f6828d078e184434b89e50aaa09ac3a087ef02320e42135c7190d3a179c39d826b14050fee27f83fa8c0f354446645f187d628045a3826d0341176e131805b13da176c4f6826300b6048a2edc9e51aa20a242aa816f014a0284497873b046b27b43cb85950dbe34b4412893082471e5c349852904da165443086df0a6632b43518825076a222c5c2862d046a181c09187108b832bb46784481878e19ca207c9270cf9098e207826313c22aaa23ac4a90f0d103e1ab89ea87f332a439e43638326120423a861f0c85098e131829906c60d5c4f5426380ae098c1fc835713d50fe64f087190cc62c2c1e3c28d07f2103a131c9ed13d6015c4ef83c713c21e5c13143c793d61c043d186da84c71a5c4f28555110e098c63343638b822782131c3ef1039015e02b89ed10fe250c499868a842b279434985f10dce1b5a07ac9b10bee1fda02bccf900ae1e3449283c713ca155402d89eb110e319c4888ac113c2065410a4057878e277c31989e5103a1e0c34f83e7097a27940b7855500b616341e7826306c61d841da80f50fc635441268289014203ec19f87b513c202642ed80570da518ce67c89ea878f0f1c67c40078e2a1c943718006878f24e44f087190c7607e42e289df13d624e41e345c58f06198c3e4870a880f101c2e243c787ce18cc25e88610f06278431d871903f224d4338869300b623dc33186970f9206fc47f84230c4a174449f87bd078e1c3c1488725157a1a3c49e829105ce193c406493d833a289a49cc35713d51f2630987c88cfb1c64331867c926721843348a351791221e1f8888709c5043e5a3810e85c708fc14182e29263139c1f387e2925f016c5dd8822854333b41504929898e357a413cc05104d1b4e02d8171141d15a60e1828487f715a42ab86d2856327b43b8894311a60ac41fd491f8caa2b2449444678b8e119c18f49178d3e098a137c66304dd245649487949213314c45c468f86a607b434749079aae33f2481ccc90efd24064a18605123523fe06487088e1724943a08910834f121c2c0403180be00c419340618e1601820d1c1a7034617ca47bc983150523be160853517f522fe4f583b3011e0e52216c8df117d058e6868162885310a4216838491db27ac160839d0316012c5fd89c891d324a467248e58d8e1b244064833987a1e2a338c29d053219c20b1c6d902c51f5649f89211225157e6828b7717ce2784664855f1a5e34c4419890106de1f5433c41738db205ca46ec9431539235e55e84f6847b08f4290439d93d60b0429a839c91ab064c2d8439593d60b0429a839491a3032464b48cf8142046c08b48cb93c2277c4e389dd063d04663cb8a01157627b43b983e70231232612a8a6c8b8719b461d8d05194a170c25147f5892a12ac3fa8910918f1adc43e48c389fe12e2231c9e51896180423148bf906233f245cc601180521be61a882a900715442a589f88dcb0fc41ea86e48f9f0264581478193c2125c0dc450d928614323bdc021003e006413f871900f6277a3a5cb5f08251c1633489108d731e8c438883e8bbb156c61a851c8ba7343435c45c5866e1db450244d1866e03c45e644bf801e27a40a343d390de0f4a258cd0f0f9d08de02989e8845308a411b89e705de1dea24cc49709a110ae4f688bd14c610da0e6c16f02d6279426f81cc854f03ec15343db8a9212fa1b1c74b137d0d664f28c9b03a9067e0cf89e284d334ac07b875e84af0c7c1ed81530869040612d8100847319e442f41739b1a35dc0b1ccfd0f0203de6128d22801b1c1406486ab13ca1ad435982031742184430a8b470702277c4878bbb13c60a24006811d009a173c2ea8871130e02943b38acd0bba00c411c81d2801b080c35586b30e0a278c4f28289168e16f4430876713da05bc07b86b30d6a18541c0800d0f220b0c38285bd13da31d4355869f186a18445bb85a5079613a464189e50c02312c4ef8b670962278c4138c3d18a6300c68c88df099e174c26086dd174235ac48884ab1c46008c010833102c61acc35a8ba10e0a18541c08499117d058e6f2865b05c2))) (q (q (ReplayFast.packedGroup 6 0x417b809104da225c5d88533008a0ed45d7409185ee27844f582b50cc627ac1d98bb108de079a045c14913ca278404586630d26278435781c104da21844f0863b0e32249c3a08595195a0a8c5d1862d0d9228a2045c013029227944f0808b0cc60d3c4f583b30d2627843578719098a184c5d8848508de1d0402281dd0651022e4f0866319520c7c4f584df011e02c4009814913ca27841d9871902c203144f684bd03821314148861717621214237804502f2015c0488acd011603cc1c241e7808a0ca20eec2c30af1004e0b0814913ca278431d8719018a27b425e8663124e06fc15180130f2e1f24349866310c22f0c12984ad0b2a32b430a8bf30c5a199c0b8893f128e109c4fd899f1451004e4f5801307660dec3984013818a27b40a489e513d607744f0866300260ecc349871911fe2ec465485db0132089c1e441dd93d61a4c47b83e7195213ca0b0c48713c21c64332863b02c2249c45182110432202c1da853282c327840a4819b1952058400a8001124e15ac4f087190cca18ec15181bf13ca1a4c4cb85291a1217ac1a482ab17e632b20b0c19b1952036c0ee814913ca27840b081710e321a4c3328c9717e616545a341dd93d6137c45f416181b60d340cd80b1029227944f087190d2618fc33280c513da0f9c65484bd02c227944f089ed07ce079c1a688610d2618ec38c89ed0ee610940ee89eb132e077c35f80270fba14ca0f3c1e70861058621b84390ee614440b0886113ca27844cb880d102a09ac3ee853282c327ac26f83db02c2289a0f3c551011a0ee422489e10c761c6449388a301d20ed429941df8d861b1440641dd8d26137c27183db02c310445944149818a27b425e83e70aaa05bc3f187ff03ba218406289e10e32052434981610c7d0526062814883bb076c100828913da15540b7825514d9076e53e80ad067d058636886cf13da0f9c25e857f0ee620320a4c9ed07ce12f42aa816f0fc61ffc10089e10cca0a242aa816f097a093467680fb124e0cfc43481be81bb27b430886a107de207413784870522166a062c14905e605840c98043093a03144f283eb01ba05dc4f5826d0c0d03760a48161018a27940ed80dd00860bcc1d98b1481bb03744f541db8292058406289e507d6076c34988ff0086064c17983b30daa1c3c35e8291032d076e4f5826d0c0d05de38c827f076614bc04a8a1081bb09b42e040c58292016448b89ef02c2064c2618289018a15c42b781dd13d60374334890d03b61704688869d0786029439140dd81ba2a1411081e71785037648b89ef0292058465481df01ba115c0bb89ea83bf0a2402c849d0086064c17988d503be2f0c06485b90e9e22ea0f3ccd91a21077614480591952010c17984c3076602e436a82c902ee0ad41ae835b02d207742738b73012a0eac13040c58552245c4f7816102920fe40628293073216e402c8363130e1e5a0edc61110ca243441f41618292278402889eb0c761c6417989270cc6228c3904149922e27bc4308aab13c2010c2b189eb029221fc0ed879702c226c410e8943090a294416485ef11d6098a0b0cca90f2e0ecc02181930ee221844f281c302ee08240b089e50aaa05bc1448ced04e2189402d8a530eb21f2a0edc91713de0f9c24e88610a5a001c2a041498ac627ac55589e103261dc4430891713de18cc32189b10c82052443087990bee20320a4c21513c232a402181930ee20a240e1817702d208240ed80170292079c31c84850ce2294210ac94310fe11ec28683970c8a1d2402d8215069119c62f782c88c87158c4f58aab13c2245c4f789e5195205dc0b4864113ca0a244f0819308f6316c28646418ee22184003879712861f0a319c56313d62aac4f0891713de0d3c4428ca902ee1ccc4f24563940232b455589e1032621843198781090a1e5c52885330c5617bc2b14633800e1432312c4bd056a0aec06d806e8c0f1e6468881a08be334646918b6706ae157a2f3c3ad0aad15ae4f583b309be15aa2e1c6830b851786482890d0bc1178e3d2839c8bc31f0c3b380f080131cac00445bf93ca3124417878a897f1f1c3e58773114d073616087aa811705940b581cd067e022c18f41e9857e07a420f428b83260a2c5b9855887eb0fd425f40e7866e225c2df82db01ce19d22efcb950bc20c3a2edccbf14160c7a2e5cb6707bd15a635785688b9315cc5bb83df097508e611c8c3a8ad31e0c64b86130b11077626181930ad205a40ee417783860ecc27b8177063d0a562fa8c05052a239c48f89088b13198c496890082930c7c1f98149028d0a363418be1051903de38380f70efd103e29b840f00690d86254865d06c115de38c8c970d5e345c3f7450b9a32237c14d40e38f5a038a256c7970ee912066878d2310ed104e29b8140881f14dc5f843fb9a422b1a141c7151a89097e630825f18bd08fe0118021180d08ee11d823f14b1091e123828314b10f1e00c801b180d0e461488ae2853b042446d429b99fa34840b14007800e0a664f7869f0aed0a566a6849e851b2f54209405793d6081426f8872800f015c003820113c90a0610180c9192d08d63c682348233015c1008118846b198c64b86130e1504664f28007800e278434b81190f2e198c5d8828d00ae080c3e486250f7a278433187190e1e325c4308a3511ca2fcc5a341b190ae1622003c05713be) (ReplayFast.packedGroup 6 0x111435b84eb007e2b32141c28315c204741a281c4850727b41eb80610d6e160c2a5855116fe12842528045161e07141a2833d065d03761c38ac901b909ce038828f142904464f5881514de0444081828304e50a4e081828f85221c3a141c9eb012a0eb42d9427380b61f2c2a18353067e0ea459f426b93320904131c5af1bf108d66f6823484c334644b78d210d9908661108d73055e08644c68b91041631342398e1b128a07da129c9a11c3109065ad898e846b2d6c70442279af2363a110cd7712fd08666bb8d8e842b133c4aa400b8016254a108c4cf12a5082e727894883f3393c4a641f79c9e211a0f6ce511291079e728894c83cb394442341e38022220a09dc17f027507863fc833683bb181426841d98d260a0a0e0c8ef13d506fe38c82e283630f7437241ab8f9e27aa0c8c37513c105e62d689e482ef0b344f64161829219ea0a7c205029d05461208528829b10b42854149893e195209fc9ef0d3e04fc4d48898827f27ac16089ef0d3e1c0c44c813f1476144435b830d06da0e4a09fc9ef0d3e21e451d88e08277044c46788710d01048e4f582c10e0628ec5fd8582823311ac16a4103823a013408840f392862a0465187c2811b023437a40e38a6e0b0404c8435185a1174277822702fa2f3c37a406193da132c03040dd88fa3062062c7850a8612fa05cc5cd12f9026e2b0871f0f9900f60c982890079023e38c8c9681171844064817e80271544147844e800f004c0038cf906ae27aa03cc72713d614d424b83e7195201bc160830119ee1adc21081510c42137c45f400793c21c6431d80130cc61e340fc80070e161a743098c96800f278400987190c7607e43318307000e198c14c878d126a1c6467c8aab0f9202e44f589ed0cce1a6c5f984cd128e1c3c1558aab0d960b9432380dd0b561cba003c9e10e3218ec00986630f1a07e40d889e50d26001c02c80c50986022c43f83eb00f226c420386ef168e17dc431864b0e26216c3d486d6811727844f287190cc61a4c387800713da132c4f089e500b21c64331869311fe004c49a863b05460c1c3c681b105221c943958d37011e278438c866313ca001c02c8291053227b4585804501220f9c02889eb157a121c34988f70766022a047c5b105ce06ec346864f0136023a062c7190d2608d2047c9fb0a7a213c424400793c2279438c86630d261c3c4f0866313ca1a4c00987190c7607e43c687c901722fcc0b8862d069e0a642e28aab13da0f9c25e866719f227ac430893505460c1c14880c513ca2784331869300261c6431d81f90f1a1f2405c8bf30d8e1b24392829102e218b41a78cf9053224d415185c50362199c4a3830706162aac4f683e7097a27ac430819d090e122426f80070b0a0d442d3880f0ee6115421585510a96038c0f681f703e207d419f8ac305f60b7c04780da81c7283c02686b6818b0e140ec802d0e3e014c0fb81f10b0a137c1a883e90fc615442a58ac3029a0bea05cca35066d026e4f2899f0dd1024602c819d05fe212a020c9ed0d62115c0e18040811702644058211144d01de4f2816f135d004e009866313c219a4440835713d501064f689d310ce0c7a009c797013601044f28013053215540b78a9f17760a2403b80431046250c02687c9178618543a0875d095614cc1da813b0082279414482990aaa05bc0458091067d026e4f68013153e250a048c20102cd01de4f28289053215540b78a9f1776278438c892718ce06fc12783f11112222c43487ff0fc62d1c623824d19da3142020c0770cd22204020835713d501de3cb807700262a7c129826d17861dd42ca893f128e18543118cad0e821c144cb869305060fdc4fd899f11560d9a03bc04106ae27aa037c0950cba14bc47f404180262784349857680270a6465480c513da12f41f38013032601bc02c809b018a27b4009806f00ee1a4c05c821d00b20bcc24e8043032601041f68177012209cc39c80b0817327ac13686de813727940b785550512042c43389e90541022e4f2836d14d901de06289ed0026064c24e806f043a0bcc25e87970172026a037c0c5002621843cb808b0ae215bc037808b00261e5c3e4886101c6121448586690cd615e435d80f280df27b425e83e713ca05bc2aa87e30afe1dcc144849d032632a403782710ab2134c105820913d2016c0f2807706da13dc08187cb04c20dcc3fe40f385862862071c08b002603144f687970326127425e84850172087404d40b990c209fc29986a3076a1c64270409b8d26010c47f84c50e1e0a443bc809113d6165465684f10a66026c1da85d681230ecc0c880b8811703144f68013032612741f387970f92218465484bd0a5a0bdc08c85e10122004c06289ed03261a4c47b849d0f2e1f2402184bd000e022c0f0821d01c60d3c0b5880503ca078c079871d015e04fc13f849d00860f9c1d981230a5e138c04a88030dee22941b58326827f22044f540f390c223fc2628615168e1d0464a87670af222ec4f587cb058619742dd40e3818a27b41f38013093a14b417b80b119520c7c02188bb13b902464f2828913d204fa045c0c513da004c0c9849d19520f9c29682f70d26001c3cb87c910c212f438c86af192e23fc10e874101160d3c0b583370af2201429988bb0ece0b0c0d580e30f95022e021831f011a22ec2eb4013829227944f080130116)) (q (ReplayFast.packedGroup 6 0xf744f585350766125416085e280bf01bc4f589ef0a6a218402f8289018a0dec1d982c11952137c4f4816900f202540a285e7072501e6037800713d627bc29a8861018a0ecc02f81c306f6044465484df02d227a41ee8495185a08cc16080db051201e402087710ed21e8c04d875914a600fc657883f0f9218544a184850c0a20f4469411193d627bc037804100be03143c181c306f6036c144871903161f242c440c580be0a244f789eb038621840208771000e01bc1ee85350a4a0464062811b13d627bc29a806f00be1e0c144886100821dc40d382b90d46233c02989e90a4214441d98110834f27ac062809513de14d43c187c910c2010459d88430c2a162208cc3b3092a0b04119839d038218d43d287a309ee120c01f816914a61d6404d40c580de27bc02f800713d614d41ee85250f061f242b88289038601e44308041018a04620c5c34b03160c7c0ae83f483171e0c430877106961854330831f108205a42e3870d013504663c189ef0a6a0f7429287710e32198c286894308de1624496818308f6016c30a86f30406182c0e8826f0a420b6c0dd8511067e1bc43ad40c58f0627ac0ce848308da036c15c89d90bca117409e82d3067e13ac16c804d078a026408c8b3b075e210c1e080c90b9d017e03c886100821dc44f7800700de0f744f589e51362017c40685f7092a32a461684df069e1e644a188f50549017e4f7800700de0f744f58535018a017c4f286930306010202fc3b3092a0b04622839d117e070431a87a508ee13dc241804d007e0204529805f03ad0316430804113de001c03789eb0a6a135c3cb83b305822fec4f58535188a02bc06241838e3215a2062c3dd13d614d41d9849505820e7445f84f70f4a29441bc8c2880f301044f7800700de0f744f5853500f2070c144816f0aaa060c1bd83b301b6031465489e8818b062c06d816f051221843b8878310c6026c42487a710c21dc43588271063e016c1a780c50b25062e24a82c1046605140178034830727bc03c828913d601bc1ee80410a6a1494286805b034d00be01f802f14a505164f5809504aa0e4a03cc007008227bc03783dd13d61c644f28693136201e2089c1e508e50316462879080f321843b8880d014a14d4331879711a214344a18293107e016c41b8aad046e0d4c48d811b0956302a020c66313de01bc4f580790082001c4f6806f097a27bc1ee807902de15543f189eb0afe0a2429a8861018a0dec16b82d9078a044c03789ef13d601e40e180c506f6036c38c878310c20ecc4f684bd07ba1ffc222816f0aaa1f8c49686a3028a076a089cca913d20b1c2b8849507661e5c24286a303161da40c18112818b27bc4f58079038627b4003806f07ba14d42ff8209053227bc03c89ed00de27ac1ee85ff040614d438c8525131612f42aa816f096e1ffc3f1856f0ae22184220844502de0a2425e83dd0e3224b424385590b02076c02d8351028a03141d7828b15350a661d98495058213dc31a428f80b2046c4f5809513de14d438c88d1046e1e340e28071130e0b041c9407990c227ac19683b300f2025400f801913de2794003806f07ba14d43cb883f092a0b046548c2d0726137c55c834f054217ea03cc06f13de27ac196837b06fa036c4f684bd000e0f7429a83b3051e27ac160800713ca1a4c38c88d100de27bc4f5832d06f60df406d89ed097a0f7429a870f052201e4242846f0b06105c0268b510ff6137a03cc9ed0f062794349886100f22122147c49505823114654858309be00fc0408a5300be2012141cc7511e501e603789ef0e3227ac44d8079079901be037861110ca1c6441f87a10f3e304c64b406f8cc601bc0f742378cc62344147811683df1e5c4308287107d01be33189eb13de14d438c89ed065a0dec037816f0aaa0a241d982c10506025408d80a1072607bc08b823704a90a0e003828311fe1a6c34e8ba10d462182141c9eb05820ecc4f785350f2e09cc08e803f159909ce4f683d70d6e160c3ff84ab099907be06380c9098a20020a2c09506a2006427582890b72233c272811301d2016c438804505ba0312037c66313d627bc29a871913ca1a4c468806f028a01bc38c89e50d2623444f589ef0cc614d4496878d01fe07bc04a811b038a1f944388987107e03a402286730c5e2d1c17485fb075a0c841c941ef85320ed4299414587660b040f78095023605120f7c00713de27ac4f2869307660b0429a8282828b09cc1c9407380b227b4265835f007e2b8408e8073064e161c0e281ef094a05ac1de83bb0682051214cc66313ca001c38c869311a227ac4f789ed053214ca037c71913ca1a4c46889eb13de0cb429a879710c220fc1d982c100de025408d8393171e0eb426f8027069e0a82037c00713d60b044f783b30e32279434988d113da0f5c29a806f0956160c01f811d159901be037838b1a0a2ddc2d2857313d62d9c06e86950ab60ecc68c80070e32279434988d11ad637ec4f686631c4636546ab8bfd07be1e242df8261182e1734151803f023a2b32151c9ef07ae16bc4f585351aae37941b086b7083a057415183a312e60abc4c681ed08e607944a28e1b189a2e445348cfd0282301a150c767168d01be4f789eb076614cc33180070e32279434988d113da0f5c14c809500de046c07483cd064a0dfa14cc3d70a6a0b043db8b7f0886) (ReplayFast.packedGroup 6 0xe2c0258d6b0092312c3ca8261182e17344b982af131a01045348b91189a386c4a2853908e607943d7802d022a2c8453d8bfd1bda268c4cd87ff15fa2db42228d73039e301c4ab404b801233e41c58d05178618543cb87c91b2a00f46aa800713da337c2d78dfb16ee16945f383870d2a15cc5b381490dd63464711882d1bca27942df8b8104c2305c2e6804112fa0abc4c681ed08e607944a28e1b189a2e446b58a688093002443086630e32011e34981d90e1e1cac36786d105d5010667e8413180d00f6004800713da337c3cb88610d46278433187d50e3214d41d98bc3095a14cc42987f10fe60b0401e88610d2604d435f80990282057430b8af6807b2794144816f0aaa09cc10f8028806327bc34f87428013274400483ef00810026020869f00121d0c177830e805b1e5c3268380801327b400389eb00120b041d980410d3e1c6401681b1097a011c144816f00620bcc1c1851b0096022c3188547073d00c64f6804702de010434f8289005a12f40048ca9000e12540d889eb05820ecc024803d13ee105c02f800713d60b04020869f036212544fb845d07661224018804b027d017e02f89ed0006070c31b84f7015e217202fca7d027d011e020871913ca0e4400389ed13d60b04020869f005a06c424a89e50266107c221845d09d60ecc38c80470c62198c04a88ff072601c450a404793da00b44f2803d800e27ac00482c100821a7c0d884950266107c221845d09d6105c0ae89a919520ecc38c866311a20c3c02483fd0f2e000c0188637007a016c0268123061a137c074834f11462d1c47c8142807b235c08b8067117d00c64f5819b0912137c476402d98ea27b44f58009058201041d9869f0e32198c468859100920a44023816f005a132c0bf803107ae297444c8511117a28ec1a183390ff900c64f684cb0d4a0e0c222803d0d6d00b64f6816f0082001c34f89eb13ee198c16083b30f2e28ec53d802d1aae00242498d0516ee16942b98b6701ba1a545fe83df0f121bac64186cd0b9a27b400389eb1c4616bc6fd8de507ae2b746ca8c4b052a058c68685f11abe35ac10c402d883e00c4221802d03b604fc09185550a320512023c0410d3e198c00389eb009227dc38c859105220c3c4f682c1076627944d4872b0e4a2b7459483d710c21e5c3b28a3b14f62fe422e844309d6011c029804d0d6e048c186850509be0e4c1a7816b075a2d1c4568814808f1e5c4688117014a2a3418b858c807b22d403940318082198c3cb8a7b0012001c51d816f0d3e27ac4fb871911a20b041d98417083e020c0188053009a04fc26f81228063233c0e9803105c100263c1886100821a7c357800900de19342cf400980be010434f8009051227ac02381b113da019401e406f85de2d72032c9ed02de12f44f583b309ea070c08285050a321ffc06d806505820512032c9ed097a05bc3f181da80bf01045a5805f008200244f5804713da00f62ce884f0f06218441f86a30766001c34f81b106d21c64331892d0b22012457a889913ee251c49f899b13f60b940328497007a165a032c8610e3219d4183825d0c5e1e4202fc0410f06218441f82ef008e27b4004852713d5012634f86af061e184c1c040098082167442789e50092198c00481d90c26185434f8381038e2ca449f845280931e0c1e740478082198c49686030c36227c5a3830e8083010443286110f2e20fa022c77107a501064f7800700de0f744f585350e32017c02c804700be01640328289008202840458a2510e2218a020c04900821a7434d820300f2001c4f5871913de01bc02f806503860f7429a852501fa14842b7854d0512016426189eb10d607440cb838505fa09144968a2507762dcc02280010566039a022c0b1008a0a242ea81e90109011e1d98495058231141198ca905e6332c476876909d60df41bd84df012a011c04080af072613e403f8071046e1a4c12640418082060a024c9ef13d601bc02f806505120164261804110d6137c430834b10c6184c3c68588808b0bf44f580b1063e02440248045067e0afc59f817d074e0e8420c830502ba07c42454079800e27ac4f7806f00be01940e1828907ba14d40ce819b033e036c26f8b5705fa000415c846d0566117403c806f033e1c640c9800713d627bc03281c301b60ae41ee8535033a066c5ab846d082e0574183845d00be137c17e82b309d627641448059098607d404d82030a4221a412285d5144a033419a409b833e23fc2ea8869048a08f203cc33f012a022c59d84050f1e2102032c86113ca019402f86930cc60a3a032c9e50d261c6403282910cc61c3a032c06500de010402f89ef13d60df41bd853501b627bc4f2800707ba065c43186130c2a26c434987190cc624b43c68813155a2df40ec870f10921bbc168876d0e56077c427885713f60b0c12e85fb06260c5409c82dd03221f9a032c9e50d261c6403282910cc61c3a032c04113ca01944d886930e3223443b8810280cb279403789ef008226c402f8059098627ac29a807900de121c032407983a20cfc59f83a90df901964f280410d26017c02c806f098627bc4f585350e32135c2ec80790036047404d89eb0336067c47f81c5142a0ef403280a701b60bf405582b907b215742f281ad0a05026e4f286930e3208dc03280a7070a10a405480b302e901e600389ef00de)))) (q (q (ReplayFast.packedGroup 6 0x21604289ee815703a405540f796d20772045c08b13dd03ce4d2856481d302bc3c440e789820982071cc830c1a098206ec8610f3220fa054c0a91721015629d820107ae015206dc2bd199d033668c80cc81a727bc44684da819b170c02f40c59a1e05ca059c793191d02be06e89e2807b21b401e40ab90de2a9c04040a793de029c44c40a9874629a2053caa110f501865bb845f00c1027e3bb822680f32b9403c409b986a2f9c624866d13ca278443a8c8480e7056c29b89b900e632c204ac57507ed02463f088d8811f0f54583408b8d6a2262004cc3513ca312c3008009187502162d1809e810712544634081986a2f9c24f8c3d13c2058425a8c0315ca30d44158c0300f3143c1464077840608043a140739036056441c841c80df22f452e843080db34646418c17053633f4601825f15d1019e360882908fd01962408d5e80c304a4201405f9a320fec25140538b5e197a024cafd02422d843cd8936800f001c4f3404796ee15cc0b0404183ee11ca018c8950e6500be5668b71167900b671189448013217c3a584ba800f0aa40238289005e00b400488610f2e1dc44a18bc30c7a14cc351813b155a215451d8049005a0024654802f17862ab443087970d46011c1448771128604ec003803107ba0144020850d0e92016c029862b174613fc46181710aae05e2029cbc3155a28ec29989430ee221841448031195a0b4400082c30fb227a42ab84b9151e09242ea8171164e16dc6578a30809327840c980430372111c673875919ee206c6134047801200b401789e513a201064d880510082204c673850d195a21843b88533053e0bb444987470d221fa43f581bf069100be4e8802d13da12f40048cdf00a221843cb86a317862f7429987c90c2a21546708ca900920a243ff85550afe11143b9802f0f2e14cc43085fb0fb61f740df84ff0e9224fc023402f80ee00bc3b984950cc61c6400082f7056e04246568baf01ca18bc45188f9027500be4f480db063e1be40a38409005d0126016800910c2001c4f68ca90f2e1f245e1861519c214cc42a86a30092010c29b836513ba159c18f4049805a002402887970f922f0c30a89e517022ddc2d2857316ce037434a855b1892218400389ed19be2f7465484950716338429988551a0a36543518d190b5e37ec4168de517ce052414185bf11be343413082691a4601241a78c751ad62ff44b9855f055e03dc4c68a691722313470d81e708e607943e881151bda2bf46b98d5f1aaa137c0714049805a0024028879713ca218401e853310a6198c656876703b217ec3ed87dd07ee06fc49f874909fd00f639588a8805b0aa4004802d003e008401e8059009216e40508289116a03240638a2519a616d41df86b90f3e1e8442a8c13081a2784254804306520cac15b833b063e063c0b481b304fe146a024c9e50d260124064808f13a10126016803d0092002408d863d0a6621542548043144201b459b83450f0d012601e800913c21c64016811b13ca1a4c4688663038a21c402c8237014a279438c86630f2e1f5429988530d261c3c0ec872b11660fdc4cf8810807b00b408d800910c21e5c351803d0a6621540218acc807b2784331803d050e2f0a01ec9e10cc61e5c3ea8009005a27b401e804901420a240b78555008e05e2024c009005a1e5c4f6863d1a0a34642b98b6716ee2f9c0a485a501ba1a5437585bf182e0e2c1308c4918a627943e483cf0c2a2e046ca80070b5e37ec1328e23105a379463a8c0317fa34341348d230abe03dc4be82af131a07b423981e5128a386c6268b911ad629a2023c53310a6198c38c8861008d00f62ef89ee806714d4277402d801200b41ff89ef113a15ec5a38bc2805b1e5c003802d0012012401e805300be00cc021805910c2237429986a3195a21540008467068a11d202fc00919f1014e28688610f2e1dc44a188dd19ce1d240298bc30a661f24656861501e6214c33f84230622174414b84fc807b01244f2800910c21e5c01e89d080a71234087404993a20122027c4a90ca50126004800713da337c01688610f2e1a8c02f82890b8e05bc2aa84b7009e017c3cb80090cc61f5429988530091013e03b853310aa013c02d804d00a61adc18f80610ffd013e02184a9009e208c0d2818f0992230415b8a2c80c319445dd8bac80bf218400487970d46198c38c800713da337c01689e50d26012c254853310aa017c00384a9034a00a4207405f809e0134207404f8952068c1e885f280970a44387402d90c200b43cb40418f421e7c1368b7c805b27840168663107e0a1a01ec83f0c26204c41f88490c2a2ab45a381e10eda1f642fd402d805a00244f68cdf007a2f042fe810b067e21843cb83470d46013a01ec9e10e3200b44f684cb13ca1a4c33188ff0012337c43087970faa00f41de83bb130e0cf41a3834519f212b42998a0910a600fc09a80610d6e152c21b817102ca1354238833f05220e242a98a15023e2e7201ec6630f2e1f54430871913ca1a4c47f89ed0996002466f8059038a043408e80a500c21adc288880d10221dcc3df8819086e244c0b880d312561ea4238402d93c2198c3cb802d050e0f3a016cb770b4a2f9c1c386950ae600245b381490dd61e5c43089e10cc61f5468c8e23105a001c6f289ed1bf616bc66f803d1aaa36545e18cf9095a14cc30a8d0510a6) (q (ReplayFast.packedGroup 6 0x1e5c41f402b805614cc4f38613076a2f5c4ef81b513ca0e0459787f1035a0b0458c402b93be15cc4f3861116ee2d9c0578c7513c6009461a85f5079606d42ee80e3189228bc299883b0c2603241da8d9501f227b41f38dfb10c235ac4f28d1913d63554354882d17ba16640a88de5024a34144e885370b5e0abc0cc8155082601b40ca8267131a09e45348ae517fa2f9c0408b910f3a017c0cd8c4d009200aa0d6c9df13c603e44f68ca906ca137a07cc9df036a27944f389a905de08a40d685a901ea269c3fb86fd066e02941a789e308020ed43ed80f913d632a465f8c14836b06d44f689e705de1e5c1e741d1800e277a0cdc93712a2066c1e38330836b278c4ef83e70f2e00942aa82010a6e21840b784bd13ce06dc424883f076a032417782890fc613ac56688c9007e0e7a0ccc179076a00a20cac3e7092a103a014cbcf0051059600f801b056e020a098cbc303ba032432440f9820a1cc2053c203040228fc0ff89ef07c227b44ef80a7097a0a2407c81650c2a223c068868713d6152463283b319521cfc5cb829d026103e63cb83ce81a7034c40a854901f1061615e836f0ff905de4f7854f08c9059e5cb87e282cb184c4f340d583fa03520aac11d0309030649d83a48123024440a402980520504060407b84061aac0b340198032007c010807a817726044d480ba81f727840da80430c1d03a64f584df102d037e4f684cb0705035e42887831091030624a8034817f218442440bb8d560c0a05bc13b02b2107205ac9ef13520ff2056c9ef0d6a2262043c9e50c02312c61a85a5079613a40fa40798a3a038a02cc9e713c6004e35589a9004a004c02c8bbb099627b444880b507f9016635580250a8a277c02c80ad0cc601e413f80e90722021c355816513da0bbc3a1408783a6037c06782ef01ae02fa03cc059004a02b433186ab0a8a277c04c80c100f2021c0e98291017602da05ac89113be0bbc05a8797121e246454084ab13c2065437d40d78a2e141c52740cf8c2618541c089a907f902de4ef8099020e198c4d483fd0f6232fc1f689ec810f02dc04340bb913a227c5a38468815b277c04c89e104f22eaa043c025017615141154025800e277a009c9df098601643558099010e14ec001801309860164011801f003603240e889e104f205540c981990455004e06b81d105de27b40b283e70026082c13f827d04ea009428380bf044d00964f683e702ca14ec2618177169a033c07d845108961124056865715862b340128cbe84170a9c1058a4e81af14ec04c84c3043e2782043c0990d5626a411080870a9221ea05fc0bf01ae195a113c805141e19940254087898601643558023003e13ec56d808683a31aac56d8087810e074433280e8844326a435586130c2a0e0444c421f8046007c00d827902aa064c0cc822a843331d45fe82ce816b09e405a80e8841713b428380c080f302fc03c420984fe09e42c889e083f3320c68c8c1700da33f459588e883eb0e1c419407981ae08aa033cc350d8201e403341b593c2064c0da41f18766279c08e86171682325a0f6c49f145e001c61a41bf979e020a0dac9e104f2010c24e8433162606fc0da41e99a8e279a0f3ca3b081d05c629b845a8277033c458402b953200aa09ccc4d027500ae0b88e17027200ac23941df93c209e402188a0829b05346128cfc827704ec54c81de83c704ec0efc17103bd05e64308848826735cc57e823504d624dc4a88133028605e423941df83ca11ca0d0c0c901620d3c0d041dd90aa2f1a093c3b3092a049a0edccbb106232e2054cc1713da16bc6fd8aa9015208ec0b940a9982e355c4f685af1bf6053405441bb824a33f40dd40a99552045c0c582af078e02a402041d980720cca003c00713c5075e092816303770abc5348b91008327b46fd85af0081062e67e81ba82e7240c08c81730315073e1438bc2824f14d43b4812707c5071e4308a2881b712a408e80db09d506fe27b874e8377046465c809f031506e6604857c836721843c18851109106b607a81a4834f20b467441a58b52153a0d1c10b14cd067e4b786cd047e091c33c891482f307940bc813e8323346446f8190833b08fc123819d047101266aa80651ae60122002cc03000a067a029c0531bc9067e47488b90f8a1ab20cec23f078e31ea0b9ca69013e20b40b9419b80ea24dc22f8be107462542024cd550091065e1f1858709be2e220c8cd19022204546908aa882eb346465d817483170abc5c8804083070ac415241699206047c08982af1aae2634416816882ff12c4494410f905a043a0bcce1704c6094a020cc4d04820102024c17904860122032cd1900c90106090802d008105e66aa89eb15fa1964024cd19009105d64818d21021503f607e8d210205044e4818cb90232027c08941739aae32e20b8ce17027d04666b5811882270abc5c8811282d329a40918b9102d211ca089cc4d048204ec016811282d3313401681e4801f007c00781e28293278c2d28826828b38740fc41439c3a079a09fce1d0fa104ee70d81e68273386c29c402d9c3600b209acdef1c0504ce6f689aa8253343c36c41239c4607b2090ce230415047e695822082331d7c11041178b9a088208acd2b12e504463af8972821f1d7c4be410d82921baa085c4c70efd040e2638d6081fb33246b040e984fe1c2202fc44d00bd) (ReplayFast.packedGroup 6 0x2d43fa80df13ca028c12b412993da1d0c4f3800d01a903fe5f38b01000e30d41e58b77070e14744ef85731b2a279c63a80d5001a320c3a186cd16ce02040eb40df81aa02d400689e505121d3206bc0bd13cd001609889e1000a008c4f340c593ce008e3c680bd01fd00165fe89e30f1a04c44f0892d17ce2c040038c35079604646f289df1aae36540aa89e70d1203fc4f68dfb07e22d9c2d7849f0f76147463a860d190604a401180df1ad627946248331145e001436e8125055e035c0fa8611189a15cc5bb8b9101360312094c13113c205543c6892d13ce1a244f680ff07e205a43318d1f0f822d7c5b0813117ce2c044f08007186a0f2c4f38b67093e147463a8c830c1a04643c6892d0d1227b42d78dfb1b2a2ff44f18de513be355c41f8d6b02be03245bb85b90102026c36e8129024a053407641698232104c19f40ed855e03b20aac9df13d6026408e8b4501922d72093c61101a9046609889e113ce1fbc5f78889168e1e5c38b41139aae27b46fd85af0225027e6ab817f0962027c08c8b91024d03b65d481f4817b03b405e8b4701a904c61ab89ea80cb01940994127894e07da080c2910e5227c2079cc751805035e3cb8861107d03563cb83ce80ff1e5c1e7407d8cc609e44f0407183a227ac29d886104021e5c12d809702021dec117815d00e215544f6894314a2277c06a807d15ea1c34556884280e3080412d807113d6074404b82010a76096c117815d0ef604044308797128629444ef80d500fa2bd43868aad108901c64f6805500e21b844f1407d93d60ecc0e085e903de073426f405b90c22f0c15488210192155c06b807100fa01fc079850d00b617544f140f3840227b437089e281af2f0c06487970a660ed443080d7029618544ef813102a90156430879710920ed441f80c90c2a277c53681690f2e21844ef8a6d109205ac3ef85570a76080402a886101ae341468c81d1186a1e5c5b385f507962c244ef857316ee02bc28e883f03e62f9c610804700ce305c10880e70132185c42487ed038618543e4837b071e05cc079820103ba020c23784850e821cdc5bd857881e727b455586fd024e121407941739ad6277c2b98b670f9236540e7875313da37ec6f283d7082616bc603800318ea02045544055837201540e789ec82d71e5c43089df013214ec42483b505820e4a0b4c9eb01ae052c0aa81cf1556250c3b88aad02620654288818282ab1f244f683d7006e199c5dd89e30d6e1ffa01bc9ed032a103c35b84ab006e244a098c86103a208043cb81cf14a217a429b81310bda12140c2833e827f073c33189d0826b1844248412393c2077c24c4053826a078c091805304a604fa0a2cd3513c9050e18d831903d103a6008801701d1048e0f28143028904860f28123024101b6058806c800705cc00181688227062c001811281b7046c06d40138026277a093c12713bd00260128008816f02dc4ef414b82aa277a055c0ab13c5003e010800e812332cc5c1405980b227ba032c1db00c902163b8853f0b52069404281770f2602420a3c0250296051c3b785490369034e4f582bb01a5053e1da820913d633e40218acd13ba0874275861f09ee053c0b589e2841309e404c8baa812b025409c41f7989a07d64c68123005a07960f2847283e3012c09c41eb97fa009461a842e800f001c4ef41e583ee000c0f24089811227ba03dc07b13dd033e06789ee8273000c09c41e7935227ba099c0030265078e00181e2834b06944f741438006050a02ac00300a9048e0018122801b00344f741dd800620720e9c62913dd06e60018520836b14044f741ad800617e2049c09313dd06ae15689ee80d301a44f7419b80060eda0cccc6513dd04c6001858e820b000c51340f98006148a076c89d13dd038e35a89ee81bb000c28f40bd913e27ba05dc6b313dd011658083cb09d214740228676812b32e4025408d841a084c191408b8bea13a41e58025186902264488003134a1bfc04587430e5a2e844d288610ee216a404885a280db0c7c205808c80bf0254546404b9ad620b465b402b816203b2001c9e70006277c0e8802b065a04144f5837d00960c7c1a587970a3214c44f081eb0cc60ecc1608adf0a2a026429b85bd079e1f244f68617005e0e040f3404b8006074429b802b13d6277c196851907660b0456f87970a2a14c44f081eb0132054c1f2841d0cae1fd462a896b03e100d60838bed063d00be010800f017a1d42015c9e71786184c001802b13da0f5c017844313c600d405d89e50ffe2eec36f8806806b00bc010801d13ce2f0c3098615070200ac4f683d703cd00be3cb89e70006278c4ef8bc30192184c30a8381006a274433184eb001a00ac4f68a810ed624441848947095a04c40ee803f005e0cfc13f82090096017c59487251011017e4f282010aaa05bc464403797761ffc4f14035805627b41eb89e703a214dc4ef81b7082602ec4f2402b8006224406c89df13a2278a009c11b023a00d2001c9df13c6000c4f3801313d600ac17983dd06e1004e009834f13c6279c0da89e5006e0d944f6403781ea0bbc06e4013804a017c4f081710056218402f89e1006e137c4f1827913ce06d44f28013050a0bf41f982b30f2e1a8c0dc405f836a27944f189e70056014404c801319520ecc02b80e909be06ac058831f01121872015c02b10c2))) (q (q (ReplayFast.packedGroup 6 0x34142478c350cc62f9c6f2800513da000c35b80d5017a013c00680cf190e2ddc6108b671896021c2b9816101e61b342e98c7508c612c4085810f0eba12ac20a82c11aaa24a40d384a7008203045fe84a2804700b4011800313d902363088bf680ff2f0c30986150e821fbc4f189d113bd01de08089e280b301dc02c89e10cc6000c4f68287178501de02d89ed13c6035405e800d019e1d5c4f28511014205bc12d82890495019e00280bd172a277c05e80b5190e019c4f240198402006202cc05913bd016e0028088805b0014246802d00b501ce4168afe80e3058c05c400f9ad6003a033c15b04f22ee4075405b93c603c43c6824f125a27444ef404f8c22035201bc82d017100b6002861319a5000e001853713be0f5c03b8037040608044f389e5106a09dc033807300ce277c016803f1786016c1da8532805b277c01b89e7106a080c10089e504ee15cc10280771bca000c00285af009e14ac02c8d0b07da334c6aa8d050059013e03389df006e07444f38835040608044f282770ae6081c1eb80770826379400185370b5e013c2078af3042602341c68d05018e00b40388d5480e7277c13c89e113be20d4101827f04ea09f41068281083a278c0e283bb077a290a033c9df006e279c41a82030402279413b8573040a081c1eb80770826379400185370b5e046c08e801309d6036c57982cb041a084c1918d05005a35540838196806f00dc0e883d700ee104c001853713be019c6aa809907660b041f68bed020e202c29580b109be00fc207833f071a037425284a1063a1544587406793be019c01f8bc3023a032456683b50a65019e0e889df00ce341401b857313ce01dc6f283d70b5e01cc154802d9b2a35ac002882d13be123c63a81d1186a2d9c2fa83cb17ce127c28e8c830d9a049415789e716ee02040b18a6917220904090802d189a278c6fd813e80cf00140d94037800a06cc4ef89e7106a0f5c03b800300ce277c3cb88610a660aa40e786a3076a052c01b85b913c5019e4ef8d05091e074461a827917ce2c041e589e10ae6279c41a8c7500ee37940018831000a20b46b58d950b5e2794624827b0c222d9c5bb8c21008e19b4040810d00ce174c36e800f055e1e5c299803d0faa12b40e788531bf61bb40fa8c3b189a12c40d140778f2e2f0c4f389df106a184c30a875313a2278a038c09907da32fc01a4003800a06cc4f389df0f2e000c4f189d117de319c4448cac800707441eb84131bca30d400282a916ee16941e589df0ae620d4682848f0f2e34646ca85af105a2f0c29981cf095a0ed44298b671bf602bc28e89e313a21f5401289e5189200f451786ed0ada1b0460b8d6b00e2046c60380f31552000a038cd051a32074461a89df055215cc5bb8b67015e28bc2d283cb0a3a1b042478d9500b6010c5f3866d01e601c463a8c3a80e31b342e98aa902160444076406b85820ecc04c853b07ca137c20587a50065018608e803f00fe016e0648acc80b309e46858bc280af27444ef40558c262f0a017c9df10c22f74017802513cd00be4f0827900861e5c0bc8855178603244ee80fa804b198c02d8054803f2e4465c898d03e1003e08a811f105a241a002c9df026227845f381191bca001468c800f003e2ff40f58025186a18046ca8797035600bc682848f1ad60f3c5b3849f0f7614744f38b09019e2ddc0238c4b033e15cc043866d17be02a2017c00f026203144f0401f93ce2794007858b03ce02f444c400f826227844f3866303de31d40988be7160227840038c350796003c5bb83870a3a320c002807913be15cc6ca89e70cc6346408c8de51aae27b46fd85af07ae00bc08c89ed07ae31d40988be7160227840038c350796003c5bb83870a3a320c002807913be15cc6ca879713ce198c4f585351a3237943e98bfd16ce308405588df022632ec04d806107660b0407482010386007c01b402f9a0a104c60b8b67184202ac0fc8aa9013e044c0ce8c0700e2312200fc02f15bd003e58489e6800b007c4f580050582277c1d980590fae01ac10280570b0e2b9c00784dc80d7279c584813113ce31d4002800713be34142478be7160230d41e58b770ae60e1c28e8c830d9a01ac00289df1a0a123c63a813117ce2c044f08007186a0f2c5bb83870a3a320c366857313ce198c00f811900b236544f582c107661f5c0748d6b15be151404c8de51aae2d9c0178035010209ec0b18617022e0cc432d82af14d22e441208121005a31346fd81ee80d727946258601145e300c2e9806b18762d9c336406b826227843318119000a36544188d051bca12c408981ee803f046402c89df13d60b04003854502b2279c03580051a0a01644ef89eb18ea04c44f08007148a2f9c5808c35079604642a281b718921d54641843f13ca07b460185d31aae058c24786cd13ce198c00d801f0cb636541968de50406144c13b8141043237e404f406b816e04ec1f8841b14750166003811913be27ac160854501ae01ac0ac805913ca1ecc03b89ed13ce111420a8a3a80d7035c098811913be00146b5832d1a0a123c4f582c1076637946ab80df040601ac44c81e713ca07f44f3858701aa2b84308833101fd037e06f812713cd037e098811913be00144f582c10766037c57083311ad637946ab89df1a0a123c07f40df8252278c17a82f102321e8c06b89eb13ce) (ReplayFast.packedGroup 6 0x2c1c0a982c1092a28c429b823313be0ecc04c8009001e004417c8039066605ec015400f93ce001c1ee8b0702a60b0424a8a310a6e08cc4ef83b30132002426f803302fa003c00a806c801f277c1d9809913ce001c1ee8b0702a6137c019800f058214dc1198495063e13dc3dc8773000e0f7400481d10a6e277c4108cf9004e039400c89e4801f277c19689df03a2003c04c800906f60df401a400f93be02640048205001e041c26f400f865a277a004c9df0012278c10689e7000e14dc1188ca9197d002e61a8903033a042a004c00901922f0a004c9df13ce001c24a83dd04f2278450d827504fa09fc29b800904620bdc15b80e902ba086c518800f01f2198c28881a919f21ff45e98189001600fc521855508b2061c4f28735065214cc01e80c3114606bc42980a51242017a005c9df13ce001c00482f7056e12541ee81d1001e03a40098cf917a62e2c6828d19105a005c00881051aaa14dc07c85111ad608c410d80b704f22f9c5808c350796002c4f08c75143637946ca89ed1bf200bc02286fd0fee2d9c5bb8c211906039c40f8821014a127c04081f9024a030c5548073055e301c065801e8027277c00480e913ce001c13c89e100a2278a007c9e7000e12541ee8009056e28c429b800f03721ee421289df01d200044f3800704f22784009805113c5004e4f68025195a00c44f2400f93be279c003849507ba07440048537046205740748001016e09e44f0827f021213e403e800f000e01444f1400f804a32b429989e503f608943538bf510aa03dc31389ed11f6228c0098acc801307444ef89e7000e0f7429b80b7092a286c021803713be279c13c89e1001200b4017400993be074401b8df913ce001c1ee8537016e003c2758008808727ac19683b3160e0b041be815307260c7c27b8039066601745c7402f93da001c4a589e5005e278a016c9e7000e01444f1400996ce277c2b981d104f231d45bb808117ce30846fc89ed13ce001c61a802d13c632a4021800902a2126c61d866d189200ba021c9df13ce33e46828de51b2a35ac4168c7503a230d413c8be716020f2c24f851d1906183436e8191055e346446f877110c2001c24a83dd143605d40398b91189a010c135806b009204e43cb89430e921182021cd19155237946ca83c7168a32946aa80fd026500b64ef827913ce001c4f0805113c5003e4ef8c7503a230d413c8be716020f2c5b3849f0a3a320c306857316ee020436e89e7000e2784007805113c5003e003849507ba0af4518817b13be003c67c87fc801f346446f8007092a008400e865b047e0f744ef8de51b2a0be40358d55001e142c67c82af00e634144c6802c806f277c4f38007007e00dc220853704fa125413a81c90d32086c2a583dd185a27ac23c887d058605740cd807d08f6010c13d86150c26014c21d8773004d010e4ef89e7000e00fc13e8537092a09d401b81c90d32110443e819b08f60b0c02389e4807f15c42a881ac806f07444ef89e7000e0f7429b80b7143609d413e8377006e0ec4021804f057a04b402b8b8f13be07444f3800707ba14dc05b82bd025a0ec40ae821b02a60c7c56689df13ce01f40038a1b04fe00fc451819511fa023404e80c303022cdc4f1405793be07444f3800707ba14dc05b82bd025a0b046aa807d076204dc24a8c3504f22f9c58083cb18ea37946ca841d0cae2d9c0c6816d159a127c682803f0a3a18340ca8c7b0ec631546418b6113ca31241aa86cd04f628bc3088c0316ee058c03883bb0cda01cc1578d6b1a3230ec5c88ca500c9013e4ef89e7006e0ec40038495143609f429b879707ca03bc43e821b02562e3c18f808d00c2065404e80c303022cdc4f1404393be0ec44f38007092a0f7450d853713d60cb458382c106fa054c1c9825709ee061c0ec403793be09d413e89e7000e14dc24a827913c212bc52186990cc6277c4f38007092a074443e83dd181a086c61689eb1aaa31d461a827917ce2c041e5804316ee0e1c28e8c830c1a14dc05b84eb18be04bc161815d0b5e37946ca8b6702da020468286dd02c600dc157804713ca312413d866d0c2a184c61d817f034e2e44120804f0c0a03dc3a240538c0a03dc3a2404f9b2a37ec0258138808f279c003821b02ba0f742aa8b650c2a184c023816f13c5011e126843d087203dc3b9860510b1010e4ef89e704f2278413f807713ce198c09a40419332014a016caa917220252011c01b00aa069200dc53f10c202b4042400d80de27b2003c00d000e01fc02c89df03a2000c0b889ed04f2056c4f189d1008612cc254818f02ae23c419f82bd01220362006cd95000e01fc6f2800513be016c06a80bd13da003430881d1016a2d9c0338b77186a2794625808b013215cc30082151aaa02bc51786c113c62ff411180570b92039c0118d6b17be341441681d6800f36545f389e1000e01fc01689ed00060354067804f16ee021c0118d0513ca18044ef8c3516ce011c2b98c4b0cda2f7c2e9848f0d9a001405e800d10f2016400d8c071bca35ac4168533116e06ea016c9e10cc60a1c5e1401b93c2006c02089e1000e01fc0ac801b00b614dc4ef81b713ca198c016827b045a03641f8889317d602dc15b82050c120c7c337834b01ea03da020c6890f2d00b64f0801b0cc60a1a00dc07f00b2006c4f0800702b2291421f89df0046)) (q (ReplayFast.packedGroup 5 0xcfc009c9df001a27ac04c8009000a002c30b88610589003600689ed0012002c0168003003500364ef8009001600340d089df001a00240038ca9000a002c0098009000a001c00e802f168e0352009c01102960ed43cc80be8023277c0b78289001e080c1ac81d50066028c01c831e801b00240028001168e0352004c9df000e002400880d5019218543098ca9001a07fc39f8b970026277c00380d519520044006873f0192026415a8617014e023c10681be802727ac0138165092a0adc2758013042e0e32009c20d041e105a006c9df002e00440b780d50512232400380c9097a00241ea80210c22184c30a80c9000e004c006839f0ee62c9c026802480430944342814b076a1e5c05f40178a2200d400a4011802227b2004c9df000e005c00384bd02de007401589df07361f8c00483f1076600a44f5401793da005c0158495057a008c56f81b102fa28c200bc9df076627ac01d400993be1f8c03183f1005200242a48017072605f409e88bc803b008400e82bd010500fe4f58097115d008e0018022807b000c29f403b8006022201cc003028d00de00180d2806b000c05e4033800601ea018c00303cd00be00180b313dd00b600181a48057000c1f040298006072a013c00301a100960018092803f000c2324019800601a200bc0030331005600188988027000c2d0401180061d0a007c0030b15002e00180e28013000c43c40058176000e4ef89e7001227ac04c800f0016278400289e300060ecc1ca84df06ca2aac4f6400f801200144f18ca913bd002e005803b001207444f58537001e0dec26f8cbf0c32277a007c009065a277a005c1d102b614dc00583b5001e1df44ef8279160a0382007c00f00160ed40048005092e0f744f582bf190205f456f89de801f0024002849702b6278c0c989cf037a09e44ef400b801227ac0f9886118c500264ef89e313a233e43cb89e7000e05e4430883f0d46185400889ed029e279c3cb800713c60144430883f0c2a00446fd87c91ad607ac0e88c3518ea2ff40078b77029201e428e8c83105a00242b98b670156064468c8d05155205e4429884d182e000c6ca8be70cc600942ca8cad0cce2794624809b16d218b44a3893f0016050c37680730a1203345c884d9133e040c0e3804b04762f846558075008100460018a0113c6001c028800300aa00940a2400f8552279a004c5cb13bd000e0e889df000627840b8800907ba048a004c00713cd000e4f1800912861e5c008877110c2003c4f589e700a2000c5e18025155a27944d881828023001c4f3400993da000e00183e7001e27ac00485370a662f0c42a80c90051003e4f3800707ba) (ReplayFast.packedGroup 2 0x279c4f1800113ca003c0188035002900064ef8009002e27b40b78007097a00344f583b3013232a414480050016080c3cc886100261d8400087670022007401b851102ce000c0e9401793be00344f583b301320a2400480050016003c1018799007a16a4016801f03c200642a482c304b20e4c37e803f0752))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008848000000040001000000000000020044020000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008848000000040001000000000000020044020000420000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008848000000040001000000000000020044020000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 77, 86, 90, 101, 156, 174, 207, 210, 215, 219, 235, 250] 0x400080008848000000040001000000000000020044020000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)
