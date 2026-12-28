import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac6d8cb)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe95cb252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xcdd94242)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11d88a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf8dea25a)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a626c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdcdb2362)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1cc2a853)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x10fe18268)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb5d64234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf0dda256)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4246)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b45288d) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10a60d418)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc658523e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x72064)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe35bf37c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17a2d4568a5)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x114e22442)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 10 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x202384688a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x148860))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xed5d3254)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11718d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd1d9c244)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda19416825)) (.fork (leaf 0x1762b45588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x132834)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc2d7e23c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfc5f13e0)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10e195) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe05b9370)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023fc4087f)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x111e1c436)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb9d6c236)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10615f) (leaf 0xf4de2258)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a228448889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd9dac248)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10d613266)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a4728a9)) (.fork (leaf 0x11e23445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1025fd260)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe65c5388)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1da394668c5)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x117e2826c)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21d439855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac728e3)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xeb5cf252)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x122814)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x105e04406)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023c460881)) (.fork (leaf 0x1c629c51883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0x16a25449815) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdf5b724c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee1cc33863)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x110e1a432)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb7d68236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x10f1fb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12c828)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd7da8248)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b44682d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1338b6)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c72869)) (.fork (leaf 0x19224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc7d8830e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1005f93f0)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14968b514))) (.fork (.fork (leaf 0x108159) (leaf 0x128820)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63ac5d8ab)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x1368bc)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x139842))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11a804)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x11519b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123896)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce38c53867)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc4581300)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x5a034)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12f8ae)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2644b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe25bd24e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2dc4f897)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x113e2043e)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbcd722e2)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12d8aa)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16625449883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdbdb035e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10e615266)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239464869)) (.fork (leaf 0x15623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xcbd9031e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1622a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1035ff260)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe75c738c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118e2a26c)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17627c4d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xea5cd252)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1f63b47586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xced96242)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105603262)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023f478881)) (.fork (leaf 0x1c629451883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12e82c)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12689c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20238440861)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x110619430)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb6d66234)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x10d1fb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf1ddc256)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16224447889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x124818)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2b45288d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x13224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc758723e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b452825) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xffdf825e)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe45c124e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b8a7)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x108a0f) (leaf 0x115623444)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10f19b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee5d5254)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd2d9e33a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043f871) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc357f2fc)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x4f01e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x111195) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12781e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be33c4f88f)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11361f26a)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdb5af24a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xba16c2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bd))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10de14266)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcad8e240)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x1161a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc638a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x11862926c)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb0d5a2b2)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f63bc758ab)) (.fork (leaf 0x11218d) (leaf 0x140850))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd0d9a244)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x106e06262)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x102a03) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e80c)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x85)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfbdf025c)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdfdb824c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e440879)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x11161b434)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea39471865)) (.fork (leaf 0x1021e43b875) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8d6a236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1161fb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a224446889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10ce12266)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1308b0)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe5dc4250)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17e2ec5b8b3)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4d62234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2844f81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12b8a6)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x109e0c416)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee39c53867)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x6604c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfedf625e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe37a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee35c5b897)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x114621440)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61cc3585b) (leaf 0x128649276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbdd742e6)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227c48821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf7de825a)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdc5b1360)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1a233c2884f)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x134838)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x121892)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x1d22a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e00260)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x129822)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac668cb)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13783e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xce595242)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1318b2)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1f61ec3985b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbf57723a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023fc78881)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf95eb25a)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdd5b324a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf61cc2d853)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x110619268)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6565234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf15db256)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd65a5348)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2c45688d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x10ae0e264)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xc6d8623e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x79072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xff5f73ec)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe3dc037e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11562326a)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 10 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb255d2b8)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10d19b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd259d338)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1328b4)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f23c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x4e01c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfcdf225c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10f195) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3345688d)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1358ba)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca38c52865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822844f899) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10c15f) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a22c448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12581a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10d613424)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a472869)) (.fork (leaf 0x13623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xca58d240)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x1101a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1025fd3f8)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe6dc6250)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x117e2844e)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac738e3)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a824)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de3ac7186b)) (.fork (leaf 0x10f18d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x122894)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x106605262)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc157b2f4)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x5)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfb5ef3dc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdf5b736c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023c440871)) (leaf 0x1131b1)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x11161b268)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea394718c5)) (.fork (leaf 0x106a0b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8569236)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16224446889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd85a9248)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10c611266)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc8589310)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x130830)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1288a0)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc5a8b3)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x116e2626c)) (leaf 0x3b83f0700dd1b43504e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 3 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb4561234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c4d81f) (leaf 0x149862))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d638c5586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd45a1246)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de39c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfe5f525e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe2dbe24e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1be35c4f897)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11462126a)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbd5732e4)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c22844f891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a625449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdc5b124a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xf61ac2d84b)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10e615428)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239454869)) (.fork (leaf 0x15626c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x121812)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x1722a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff3fc)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe7dc838e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1a233c668cb)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118e2a452)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c728e3)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xcf597242)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x154878))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x105e04262)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13c848))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc05792f0)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023e478881)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfadee25c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x143856))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdedb624c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc32863)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a268)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d239471865)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf25dd256)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429813) (leaf 0x124898)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2944682d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x133836)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728a9)) (.fork (leaf 0x15224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc758730c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf83ee)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288))) (.fork (.fork (leaf 0x105159) (leaf 0xe45c1380)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac568ab)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13683c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x11219b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d53a8)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x123816)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b264)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x20220430841) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12f82e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x114195) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12789e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3545a895)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x113e2026a)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbc5712e0)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14227c4c821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12d82a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13625449883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdbdb024a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10de14426)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23a472869)) (.fork (leaf 0x13623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xcb58f240)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x15229c52889) (leaf 0x152874))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x102dfe3fa)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722644a889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe75c7250)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c678c7)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x118629450)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 29 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc32855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb155b2b4)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023e4748b9)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f63bc7586b)) (.fork (leaf 0x11318d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd159b244)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x107607262)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e88c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf03de)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe05b924c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f44087d)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x10716d) (leaf 0x111e1c268)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021e43a869) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb956b236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf45e1258)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16228448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd95ab248)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10ce12422)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1922a444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x120890)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1518f2))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x101dfc260)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe65c5250)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x11762744c)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5563234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13e25c4781f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf05d9256)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x11018f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd55a3246)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b45588d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10a60d264)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11f88e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x6b056)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfedf63ea)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf24e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17e2ec4f89b)) (leaf 0x1171b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x114e2226a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844f821) (leaf 0x14c868))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf85e925a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16626c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdcdb224a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xba16c2a853)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1348b8)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1101e9)) (.fork (leaf 0x15a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xcd593242)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x19222424809)) (.fork (leaf 0x1622a452889) (leaf 0x153876))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e003fe)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac678cb)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1378be)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6822b4c5b90b7e13da2afc3c30aae163c2a7455392be1af43c741c7838e26940e0454d8f2e27e43ca454b82ce255a2a4c62d0a85151e32f866112dd151639689f70e61150e39e8737075d04fe21f8193027e06f228dc6f711b21ca228ac95d090a1cf4384450f88420fe2212c425120e256a27bc79f09ed13f63ef87d912dd13ee18582f909f30abc158839e89ef1e8c1d7424184820e7a27ac95b084202040cd44238842108c30a44f392b6258c1fc805d033513c606984ef81aa0e9a276c7570eb20e8a238c4710616254a209c4130bdd0a9e15382a3073d13a603a80a889af254c18a807b0151134e15682ab073d13461458291074d133e6d48db888d311a461244c188d2308a25fc469184112f62348c1e897711a460e43eb87d62cd225cc3eb166512de1f58b3089670fac59744b187d62cb2228c451164d12be2288b24895b114459144ab88a22c82254c451163d115622a8b08894f115458344a588aa2c12251c4551605128622a8b0088bf117c557449d88be2ab2248c45f1555123e22f8aa8887710ec548445788ae2a02246c45714fd116622c8a72885f1164538442b94c610ac2178a54891310ac528447b929a1a8223cc9510ae111de4a684ce88eb254424e4473929a1222043c94f010d00f64a5803c88e313344a9803b015111be29c853b12dd11b61df84c70ebe130a235c0cb12a911a660c80011835119e58585651619119630d861d0c3e18841d787510ea625ba231c16312ad118603a807082a7054c2da404192ba09bc020827688b713a44af445595fa0f0c57f445196362c74087c10f12ad10de5858993161910b659b8b39084f04ec4ab43eb96520f3c595400b9566002c22e845f15ca0fac5508aaf157e002c5738ac5159d0fae56b8ad5152e263454c400b88c2118c22f8ab108ba2a8c22d8a9508ae2a1c22a8427085a10dc22883eb001636dc6da8a168017002c51243eb87d628ca228c451147910de21b8a4a885b10b452d4427884e29aa22ac45514f1118e5598ac288c32b14569442b885628fc1dc8a40885710ac521445f954a0f34553445d8876116c549443b88ba117c21d842f085629945338a5f14a629545278a430236290222fc45914e9117622b8a8288b7116c22c845514ed116e22b8a8488b329b40018a6e88af29ec1df8a7c88ab109c21d8a68884f10b42138a58885b10dc2168a48886f114421b8a3a88a3114422a8db51b66285222ac00b144511461f58a308877109c2178a56884f10b42138a46885b10dc2168a38886f10dc21d8db31b62284a21dc00b144110de1f58a2e885f109c2158a44884f10b42138a36885b10b42178db11b5e2842217c00b143d10b61f58a2c8857109c51a842b085a36b46d58a0c885b002c50d442b87d628a2213c427085636bc6d68a0e8857002c50e442794560fae4a78a268017252c50c40098012274400543e98012273c00543e78012273400543d98012272c00543d1801227140054007801226ac0054005800a25fc00343cf800a25f400343cd800a25ec0034003800a25e40034001800225dc00143c3800225d400143bf800225cc00143b9800225c400143af92a225344b543a7929e252c4b443a3929a25444b3439f9296253c4b2439d80162524004439b8016251c00443958016251400443618016250c004435d9276002a1adc93700150d4e49a800a86a324cc00543399262002a19bc92f00150cd6488800a86672434005433191be002a197c80d00150c06405800a85df201c00542e78da6001a16ec6d1000d0b66366800685931b2c00342c38d8e001a160c6c5000d0ade3618006853f1a14001429d8d02000a14bc67d00050a5633b800a850f162400342858b0e001a141c585000d0a062c0800684f715fc003426d8afa001a12dc57b000d08ee2bc8006846b15dc00342338a96000a118c549000508be2a38002845b1514001422b8a86000a114c4fd000d089e27d8006843313e4003421789ee001a107c4f5000d0836279800683fb13c400341fb89de001a0fcc4ed000d07de25f800283eb12f400141f1896e000a0f6c4b3000d076e2588006834f12bc003415d895a001a0adc4ab000d0566254800682a3129c003414f894a001a0a5c4a3000d04c62508006825f11ec001412d88f2000a095c477000504762398002823711c40014119800e11bc0024117800e11b40024115800e11a40024113800e119c0024111800e1194002410b8006118c00040f58006117c00040f38006117400040f18006116c00040ef8006116400040ed8012115c00540eb866e0022074c335001102ee11a8004813f08cc002409d845e001204dc22d000902661148004812f089c002409583f60002049c1f9000102460fa8000811f0474002408d82360012045c1190009021608b800480ef044c002406f82220012036c0f3000101ae04e800480d3026c002406781320012032c0970009018e04a800480c3024c002405f8122001202ec06f0001016e036800080b301ac000405780ca0012024c0610009010602f800480530174002402780b20012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x11e20ffc00103fd12d600184b487a30f44409470d8e1a2572385c70b12b903de1e180f686770f4419d458b879e162a3c7c3bf00e102c60588952815302a44a940ab8156254a057c0af12a509be137895c8e130ee4015416982d2255a1f6c3d907d905960b289568a9f0f0c2a7419d833a256a0f9c00703e5067e0cf895a84eb09d44ae427184e22572382c70512b917be1f489388a9b1c244ae452d8f2a257a295c78f12bd002600489408a5317bc4ac40c9819225521fdc3fb12c5149e29589548a4b15344af44c3877e130a252c52512a912462968954890f149c4aa44538a5225521cbc00908a50e461c8839712d900ee01d848712b91166252849115e62bd45758ae9158a254c06d8ad515b62b245598458892312445628ac915661162430ccdb0d123372129c24d04a60e7a42ec17d02c90d261a4839e819b03344aa4853915227f445047c98f9229822eec5dd1af9213e2ee8d7a89231244570478d8f1a2a320b1c163153521364ac84cb10991c1e383895c909b256430f85f2908f32341498c8e908b2ef43118bbe9087256430e855d0bed11ee4ac895b0c3a17dc11a8616852f086c14b82b708f5210666d87a519b920fe5ff81e317f920f65e58bcd177a2efc5d889a7175120e6646873f191d183e307895a893702a44a94277821a0e0a139c95d04ee260c139405580aa126c4aa483791721bfa408c7310a8a0e04360895e8ee7150c3b983ae82d705ac4ab44c98992254c18480a8901f0bf44da82f6901b1e843ce896e8a1f143c4b1480b84220e2c1b444cd899a20264a980b1130602b2403c3db024e0eaa375c6eb0ce7120c38241e98b1e16541d141e383c607a44ad867312a9200e0e681be8ff707340df87f3832a064c1cf4327864a0c9c4aa875d89ce1492381c95d02b2076c381447d8b2e16641d1445d877211f222ac95d0dba22dc386445192b217dc4f185f28877156c2f7443792b615ac30e861287d71d7c3ae83a2801710dc3f983eb08a2115c58c845500162acc21d8abb158a2b32005cac508ba2b3c571800b15f51fce2168b42886f2d545a987f3086e2d123f9c457162a12bc25c84a7885a2d0222bc4a70fe61244571845708ba2b423f9caf909222b7c56a8ad715ee2bac4c78ae88923115c5628acc88b310ac55b4457885610ec55e442b89221fcc3fd845708b21f2421547fb8f1a2a3a3f9c16315391f263e4895514ba126c52f47c994ba015452f47c59816001c60647bd988e001462447b198aa1ec462a824718ad1ec64ae86e118ad17962f289551a0e0cac68445e59a0e179468447939aae0f2c6ac449d9b320fa46cd445f9b4200246d1445d88762b0422f816308ba2a8221dc49d0f261e3421d479382c62a7a3c6ca89151601ec4a9478792be30e43608c3a8337066c4ad477f8ac617ba0b3c95702ea01142a54163952e020c54c407792ae058c03b81668eef0ebc1e683a68ee71a4c386475192ba1c1c3868485056e0eba208c41108051d2630f861d0a851c06000823f0e011d1e3a4896e8e4f1ca439984970dea0ebc3a1896e8e3b131c2648953081e0c2410582cc8deb1d0437a471b91a622cc4534701841207fa37fc8a913fe228a37ec5f512b11bde2b185f48deb1d1c1d746d59172229a369c09f0d9d1b4636e88b7114d1b3e37886f705f11b364aa820d0452149a317c6330c5e160a2f6c5ed12b118ce31986370a851b2e150829b074d0ffe1ff89628d8f206c40e83a2813f1b74185895c8083257413b804106da0d9404f86c68d9313c401b80aa8d8f02341d346c58d7e1e62361c6ef0dea0e8a02ac05512ad1ac61a0836706b70e2c1c683a686030c0414a835b12dd1abe1d883bb12d91aae2f2895483f7255429481fb0a491aa645f88c3042a09ba1e5c3cb118225722bfc0fd0afd1a8e0f283f58246071a1f8c3f507e206f2350c385132e0dfa34fc0d1075e1a7600284f08b87170c2df896e8d371b8c1d146898f6a1ebc1d74685932a05a2341c86b10da25ba016c02d12a51a063c9895e8cff208440f83a28cfb2dc45c346798ff61f5a33bc4db0c2914be4ea852e8ceb1e644ed8792819f033c4aa429f867e0a7a329c79913ba1e5a14ec95f0d760a743cb416d92ae05b44cb854a8c9b160c383422b845e08aa2c4c95503ca0342140c95b0b120a0430b45598ab2153a325c1f9041e14aa323cd6707b235a231fc1df0b0918b61a284028c572554314c1eb01a1189e06889548c4b257c3fc854c819725544c580ca88b70bec4df82f68107020c22d89548c3332c4661460d9a220f4468945e99b0617a2303c95503ca032a2ffc34f07f117f64e084008bf718644ad45eb868a0fea2d1c5a31b1917a62d18d8a8bcb200c4af429f881e100a116c29f0459065e4ad819712b2187430c427b8b5e09ec2d6428185060a042d545e38d6a1e5a2f0c2d1135e0b4a2efcd3f071e35022eecd77082e35e22e5c95d0e0a27ec38145c98f6225ba2d1cd8707ce36222c4c235047616aa2c3c95f0fea1e5a2c2c18b037908ae11585ac82db05b44ab45838e721cec4b7458184520eba116c22d074515fe1b489af06d515f639589fb0e5115ee36e88a489d7248437388a48107020c4ad84eb12bd15e611e8237073d15de1d785430d6a1cc22b8c36506da02341c583a684830924120456f8f1e0b0c3ca41a1821a0dea080c95b0202) (ReplayFast.packedGroup 6 0x72c0ec81c692a304e421388a283af072c0eb81c2929f187427b494d8a52085c37e4937926e256a4a5c8d3115e22aa4a4c1a70b55251e2b58616928b236c0044943831621da4a0c8b1115524fe4a9803501ce02aa2c6c5910b1a0e8a49ec48308b90d661ac896284e309c44d682748d6f0ebc2a186b70e6524ee2b085f088ef24cc23b49398cb6164c32b47738ee6257249bc4db0c3e24d62fd89e50c29219e207896290cb219443383ae926701ec4a9468592ae1a142a543498b2622e44564347868e0d22498c20703fd24be01781250e110a7e14f89629257195c0c5866b12b524a60c8818f073d233e4ae8033119d249e10581fe820f041c07b491386ae0d541cf490982e205d41d348cf92ba08541e4826e90fb164c45f86fe90ef077c0e68123039120de2c9883690e700c409e870890db140426147e384aa095c1cf47b98d761a1a18bc3170fc62572256c95301622624055448f8f1a22645e487b708d22f6c24787b111862ed42568c6f0f8a23345e587b919321f2430c8bdf195a32f425184b318e2321464d8caf197e238466a88e719ce23a467a890b097a21fc69085a31a5612bc69b845f1a8a17a4306884e90d7254c070883f80f202b2402ccb719a11fb665b8cca8f93324c654448d891a31f23e2cc6918f91ee66348c82895b1f1425647b18f8a1ec23dbcbc317ad1e4e5e18bdc8f1b2e5c5d64787972e2eca258c4b1170d10b62168b628eef2d245b14747885a2d7238ecb4916b91b2625d887d19c112ee2558877199912ae2558873197112ae255886d195512ae255886b192912ae246883f18fd1236364848d095612ec61746c98f0e31aa246c6ad091a1f245f746ad8d4a1ee45ec46a58d4a1edc5e246a58c8e1e4c5d746478c8e1e345cc464789621d1c5c444b1895212c45b944a9885a12a45af4461877e004c2698460885b12842168b4a8543007400d86c912a500ae007800d0772013c2bc802a85370a843a2874b05361dda2b9c66107d21f9c46788f31271146640286ac89ab201428c44cf9212135224fc92b0ae51136495849e885f249c35243e5924e1fb201fc3e5007d06b622681ac885710ac56d842f0e3a2bc2250c42b0942133c56e45dd8c8e1772441c647110521fe43f8882922334f46a5490f9a76352a486cd3d1a91242e69d8d4891ef348c69848e99a4634ba473ccf9097d239666c8cec91c7335c67648e199b233aa46fccd719d523766588cc4919b322464f48cb9916327a462cc8b1941230e25b8c7488d32f8c23448c197ca11a244dcbbb179d22665dc8bce91232eec5e8488b971e2e8a005c00b16fd22260058b7c885722242158ab891132ad4565445f9b22117a25ccd8f08bd12be6c88d94894f363c6ca445788ae2d9a244c45716c9002e22b800b16d111662448b4c88af222425384b9095e116422b8b16911312245a8488589122d3a22fcd9308bd168e6c285a28bbb35d42ee48839ae61772427cd71109d191e6aa864690ff354c32344c19aa21302306cd4f098112fe68284be897b340c25e45e59a0218342f28d0a8c1b183468a487d999221de65a8873994e21b6648886b98f620fe3c38c66896f30dc25b44b3986a12ca256cc3309591ef661884ac8f6330b4255478789761ec43de8c2b0f0e30f23dec7bd18951ec63d88c5888d32fe423444a397ea128a247cbf3091d1ffe5f8848e8f8b2fb424644bb8f9212ec3e28beb107e30023e2c7c5181d1f265ea87b997821ede5d58793972a1e365c2874796de12c65ad84a9885a2d1a250caef085d10b638e842d096212a45878aed094110b62168b3a8e3b2b64267cab5158d058e5278162893b29340b1445f899e117c24e8d9e88bf117c6d344cf899e1c7424e8d9c8e3b117c6d246478c8e35943c98d5c8c8f191c6b644c18982358c3c98d5a8983191c6b544bf897e179468744bf8c1a346225ec4bd0bca343225ec60d1a2d12de25b84bd0f0e311225ec7bd18a512de3d88c60896712cc25b8787188512de3de8c5089671ec462f44ad895a12cc3c38c4089671ef462744ad8f623172255c4ab095a1e1c61f44ad8f7a3132255c7b118b511a623484ab107e3022255c7c5182d128e26084a3107e301a251c7c51829123e25f848f107e3012247c7c51825123625e848d107e300a246c7c51821122624484b708b22c4c2564489885a2cfa217c42f096612ac2518b10885f10b459e4163891e058c3c6848d085e12243e446ab8076254a34fc7ff12bd18de30d861f0c42187439386b7075e125c39686f50e8d18b627389550106137c34f457b917e15ea195c62d06561aaa316c7b905f917de157871c80e30efc04080708beb258c207862c8ab30f0c2ac457f871a15fa236c7f50ffe0bfa0cbc18b032d034628585d708d901264aa8049004e034227fc1bf133e070a043c9590bee275c2fa405d80ba020c043411f879e0e34081817101fa047a200c4cb079a18dc3db84fe87fb258c20089c307f9100e4b18403134a0ff2065c0cb019d192e32589548adf15bc4af43f987f2258a434c40312c5185e30b895a8c27184c4ad45f38be625622f8c5f112b1218e2fb89588c2b18544ad46118c22256a33dc0070cf51a1e000868690270f6447443e787ce244a36bc0050dad113e1f4844e815b02b44a94799879a13fa3cbc79712bd1e463c8895e8f2b1e644af4479821e))) (q (ReplayFast.packedGroup 6 0xc2417c802512c6062c4ad895912be133c4aa84e712ce241c14f4025917e15d44ee84e509ce024c4aa861d0aba079430b8567047600940e381d110c61bf42d9807b082e07a444a82cd0d7611e22bac9630316256c4ac895f12ce241c14f45198a860ebc35a87328a27257c4ee84df12f9123e18482f888f31a3c34344778d2a15321f7c9630316256c4ac895d12be0c2417c83ef117e11dc0e8897309ee024c3cb89670d6a241c1d78411109911de4ae83ef117e0c2417c89630316256c4ac895f08ee277427284e70126255430e855d03ca179a23bc9630316256c4ac895f12ce241c434840e87df258c0c5895b12b2257c2678955129e241c434840e83eb07d418582f912c6091411f87f307f6219a0fac1f512b1056e2d6815b0b650fa645988bd12dd0f960f488a28457258c3f9895f12b226a40418461073e04cc115430193c216ba0fac1f507f6219a117cd371a8908ae31f81bd12b60794273895483eb11dc117895f12c6062c4ad822b09ce25540fa847b136d07d60fa869f12f507d64af89630316256c27381f50a22144c1f2842f12c6062c4ae873d12be256c273895512ae133c24281950326262c45f870706360be43f1897b063e0ca428a81e513ba0a7c1f7841906020fa40e787eb038e0bbc21387950dfe0a5c418430192ba1cf44c588bf090a1c1c18d85150436255c001895f12c615d4180895d0e7a262c45f85150d760a5c0f486ff10610c06398879500aa053c17789ab00ee1fac21386610b5d08ae4b1818b12b606540c98477000625744af822b091e11da115c97b06121a7c17c82810fc61cf44ab822b06520c7c0f284850602258c0c5895b12be241c14f4301917e1454383852d0a56183c30a894505de1afc360810f0c42188c30d830107de106410d89ab08f20fa40e7896f038e234c4d9447992ae15d44ab81e50702023c1c9816b02ca25b40d880b903e50c064b1886906f6102420685748457257439e895712c6062c4ad80030226255424b872d0e62151424388d311b61b040ac81a70a7614e41f0822b12c6062c4ad8907053d08ae3078615021e18841c0851712de0c0445d854d04560734435835a845716ac115856308f2146414b49b7864a0bda4dac6bf11b21cca4d9c4270af526ae16682d500f2265e16f83a68aeb0f841e9857b0aea25b24c9cd5f07c235824bbc87f0c1a168c42784a70bd212e22bac42703b1146628c8574870f0e1c4b646a382a2076c243451792ba255424381590e0e22c423744cf839a1a8a247c95d0e7a262a23bc51712ae258c18482f90316256c4bd869f091e08bc4ae895f08ee258c0c5895b12f61a7c4af81cd0d4625542738967120e0a7a23bc8bf08ee258c0c5895b12be241c14f447792ce07d426f84e7012625542ae861d03ca185c2b3823b004a071c0e8897310c611dc26785108a2f0fec43344cf899e145a4b0c6bb0d1a206c34346a78c3e0eba2f3c1c70c2e159c11d8024893f160c4698812891f0c24140447b84a2092c3f9428185fa26e417c422f845e0fec433422f8502000c4ae895f1ade258c5598d1b19de32940c9819503162e444ad897b06121a7c67e82f913721f8c63c873d12ae2d64117808313ba139c272894512aa07944cb8485117e262c2a6847b1706119c2448b4508b22d845bd8b8d173e002c445895d0e7a262c6598485117e1534383816312b6139c56b89dd1b02139441c8d4d108a2e9c6318bd30d7e1aec3c48d3303d2337445286ff07c2234c38f8d5f12ee0e8c36382310aae349c30b85ad0b62177c10d862103a20c042e28c2717ce2b145758b6b09622dd44d9848e88f71cc402a814f0c4e034c4da840f04360d6c1668367014215944c981c6845f1a7c4ae873d0226257c4b189ab090a22fc2a6822f12b6241c14f422f8a56183c30a86bf021e08bc39e895708f6265c45f81e5090a158c4b0872d0bce0f840e3816b03a226ba117c2970d4e127c23c8231045e228a4dac8bf0ac61a340f485b093672e2c5cd8bb0935f17142d549518b5616c40e88427038d179e2b188bf084e25444bb85ad0d8e179c2614961829e1c7c2d5896103a2071a4c5c95d090a262a4d5c95d0e7a12144c5c8bf12671c1c4f7854c8c5b131c261447b92aa125c252428192f60c2417c862d13721a7c184895d12be258c0c5895b1316277427384e512aa024c1e7861d12ae185c0f289970ace08ec11a88bf004a071c0e8847b050224cc01d80af081e25cc166821309e1262e4b1818b12b61a7c4af8967120e0a7a316c3fb10cd009601284271315024e0c5895b09ce255426f8543075e15dc35a80550e6623644ab81e507c218b4081807702ca009404787f301260e024d4c95f12c60fe4212850f12cd16064af895509ce14b42b785810a4d26762048868932f0734351496792b6259c4cac61f0c29264e21385b0931f25742a183af0d2a11523c0c4cb0f01263611a808693171fcc2d8800109060e8a4c1c38707a60e0a4bfc61f09be18524bec95f09ee0ebc35a879492f70c2417e4979890a1c1c0f6c1ed0b5d25de240845c88df22ec2374975850e09b430b49738aba021c30e828312b616cc213863e92e3257445b896b8d3225a6382815d0e19253e4af895b09ce253a4b3c95b0ade185430e83ae900f0edc403496589c6130a4b0c139084e22924a7c95b12be14b44a7861483b3) (q (ReplayFast.packedGroup 6 0x254a524c95d042a0102523c6bd0d0d291621b83ae9487255c0b4898502d5290645f88ac8d8b1fd43624a3f862e1f74166406188d6018406449d998f2325c64c883918ca1f124b4c70d12d2259616e83ae8ba7140c4b2418d8ba606344ad40678152019c055445392aa114c4ec8490947b035c06c896c947702ec1d34a398ac622e42d645eb92c6103c2f544a1885612845088ad4946f14142c88a17893224f24c9c957020605c40b44977879e0eba37bc9930ded239e4c9897687130e2447345e587121792442c46711091ec634987b08f7b1a4c3de46a588ce058c3528bdc89671a4c25948c38d26230a244c467091111662338458885b058c233842c88af119c22b44ab82c61a4c23384ab199512360b184670d26123225dc1630d26119c25d474782c6119c3a346ad88ce058c35644b188ce058c25844a988ce058c25444a188ce058c250442b88ce058c215464788ce058c3238bb29117002c445487f932621fa2eec9930bb9220e4c988828983264c260460d9326183247bca1711ed23a650b88e8897b0e2425e44bf871233ec25f4a35942e347a519ca171a4128c60998137073d28be1d3835b04220d9a516c10d033d28ae41e8b91173518e631c8635075d28a61d48d4c944f25642e6861f08a12606057898101590a6e646829b191d28964ae8291006e09d2511c23f048a0e7a510c4df0d01287e18485e0838b077c0e243e19a7e0f846a041e183c2070a147c16308ce2d64258428d851a0a3c4b649518fea1f5a249c95112bd11fe249847f08b9211e4238c8118c631b250ac5a3109e17a450a4a1d8c2227ac30746d98db21b7c1d145d38ba625621f2c8bf07c9136e30f84db0c25286e36e88a6911322dc455487b8cb6256222dc69f0fea116a005c4671112286c5ab8a1910f6002a50dc489001528664bd8b44942f346c1ac8d1c88cf119c4ac49939326255a0b1c16312a50e261c48952942b365c22f487b88b2115a270c50309c2130a164c95d09061bac164870690f3074424e852880870b0416e8796805b010c016870887c321ec43c83ae83070f841eb88a48097060c025816c942704e409d88a294232bac06d8ae883e30c24181411d83e204741d14a0f8a06141c1d1455f874619fc2b6855e941b029405082cc92ff25fc4ad4a07920e21a24fdc3a303d2155c0ad49f9805e1c220d3c14f034e121a4fbc5570b5927ce08e811b094927c6293814b094926564ad84db132905861eb83aa82bf05840af83829277256430e893a93df256430e85610df9279610589e3844607fa4f0c0330e11101620384048d2b14d4299896e88ef25742a18477075d144e4ae85430a2514464ae8543075e1a5438644798a221c3203ec421080901ce03e8072844f0eb44b6403d83be00f20fec1fd044e121a106c52b08f21e5410683ae93b7139c29549d18bbe35124e7c20f03f2121a4e6cd351a85272e5b5818316d92716087861693832d6438e49b7878a26da4dfc9590c3e132c4d849b992b2197c30d8086936f105422749b39976333c67149b192b217c44f085f28cef256c2a187490ced10ae562842a893b158c4ac4163893a00ec0b149ab8076150c49945bd96d616f45b649a99a7e21ec6a0497b96d605e45b64675870e0db2292c95f09ee19d429286b909ba0eba33ac67512bd0dfe1bf89b1070507b624281ed1315259e2ae85bd0b6525463d184dd0a59253e5c98b9a928f1cf44c5492d83ca070228bc1e90a2d249630a825b0c1d248e1f0895690d70944125839e8313061c0c4839e8e5f01641cf472d8e5a27d43974867892e1cb23f5c55707451e260e681230381039e4ac861d01cd1bde69985df121634dc6a289768d27309c10d8c2887df0fbc4af468f86b60e021c4ccfd063633fa1c3c389070d179e3ca820d0a5515d634c88488aa3073c0e5896c8a2f15442a742e58c360b92289c3af0ee61a4c288c9d30e1513564ad861d128d11564ae869908a910be46d896e86a3074437b8958852b0a541a8896e87bb01ec05440e792b207442ae86fc81c32bac57480e101ce0e9a174c2e912a90d760f383dd072d0ce636386d085df0ebc27b86b50f350ba60f280c885cb18844b7429799a6339a039c0730f1d07d66738cf4804b00944b183fb081d00fe0f2803d827206f2012c963066a00941848280804b00fc4ab802512ba1cf44b1818b12b6256400181f512be00f44ae873d131500f64bd8309007a258c0c5895b120e0a7a01ec51303ca133c18f8485117e1454383821b0672145c443835d11a622344918925125a0f8421784d505de139c272840f10d20b3416a841900f20c040a785c50e621aec14b87890ac6056c0e881c70a2204dc22e83a30abe043c4088165017602e417284ad007a0ba229dc051125d089611281fe8a7305640988486866b0c2c17c8245047e1fca01fc69f12f500f601f803c86030c044a842ef92b614b430a82ef066a186c4b7451780061cb40a789510ac6159420782cd06ce01e41ad451392ba1cf44ad895f12aa125c273872d0a5a18541ae833512ba1cf44aa8497090e1cb428b85390a76234c115c33912dd0096012830905010096012830b05fa0be434f8245047e08ac4ab447992be1ad43ca82dd0e650fbe289809389ee14b2012c02507f6258c207402592ae009434f897a804b258c0c5895b12b225740fa895f07de) (ReplayFast.packedGroup 6 0x6a44ad410792ba1c0c0ed89fd0e1503ee07d810695cf2e040c68b829457256c5d48bb514552b964b1840f054a0fea571c963087a0a942f5493f92c624fc1fc4add86162b72379ca5d1a6d1bb637686f307451ede3db87b095c30854207836c85ff0bfc4dd82fc95bf0c9417d4add864a0bfa56dcab312aa2b5c50884a895b311042474a0592be1a0450287908d0f0e8c534868695a70acc17b44a1956612824e9cb9d1762274a568c6ab19092b3e20783450bd6268c43449c786120bf249fc9c707fd22a649f83a68baf17542eb83a28d9322a450088a68a9f165c2a7469392a6035456145e5991a1364647446781f60d92034c2cd00d20b520b1c5ff0bca119c34981630d9233ca3dec5ff0f791ec62ff87b0894717fc25148c18bfe2302234c5ff08d112362ff848c959b103c19f836c868f0d1c565c3b507551b3e36e895d054a0c1c3674ac983be06f2384c04d0e112b1e206844e807b10fc01e4ac392a600d42564ac192aa014c174494f903a2a3241ecbcb107a21144a74abf903a20da55ec95d0a861dcc242893290530f2c414835906c92aee31c89589573257c48184e513f12ade5b585c516d92ad64af86b50f3e194a558cc8d0e96323a4e9cbc917221e32142c15b050a16ca2dac5b513a616ca557c3650acb15944ac4aad892625f2555c005075d0f4640683d0811b02341b64aa98c4e020c3094aa7802e004427c4aa5924623640d04aa3827618fa43cc3df0341028e47a8878809f2554192804f0e12028c23548f992b623e431086128bff2fa43318be688af115c5ac8b608a6f10f4169c2a5091d08ce29b853d075d07de0fb8233074502ee35d84990745026604b809905a5027605d809d05a513a64a984e9073d087e10f81fe8bb317342ec895b12c61084152843d0bfd2a8632d8a38834310840d04a338a0214141d1417382ee05cc4b64a0392de188447685f293f3257c2958a030f211f4e3e980e505f1279e45589e7114103de3f98a8301ed0c36186895c91ff23fc00449f78d160fac34347a983c6077c30a45c98f521722360c6c112bd269e35f895e913723ac1f34891913622445de8bbf176a2ea44d38ba692e71bec45141e18316078247bc9f907721c241d1803b13ed23a64b9895887130e2447b44bf897e23da3ffc4bf11d11ef63ff87bc891312245bc445788ae2dea47bca3311ed28d65198d2c896f179466f8cf2896712cc34984b718ed241e2598c728d5712cc63845e58bca28d225eccf70979054e35581528853257c483842912b5198e3318958953f17642c9865b125529fe4a980d5015d174e3aa84c70ba529e612582a313c92996210896289b7136c4ad41d1839a074424e85ac92c30d044f24335934a0cd24a1c6e512c121ce220894290db175c263886c8493092443946eb8dd6257213bc42104ed118600684608abf042c2af49b7809a29e24bbc35514c91b2e3b185d289b31d14365874b12ed13162e884c509b2130a499c93312b90c4e18989b684e309c44ae4777910a1dda41fc1e30cd6071a15cc83f12a501ae035844112c50ad62e88a7e80d701ac4af82b9056a2a6250eca1d12b52a7637d86f907452a6e34c88b70e092a6634f87f505f92a5e1e283c112d92a560ca89629517155c29446538ca6257a543c69912b926f667a84bc93570d641fd42bf826e0af6028870880d701ac37882b5057201ac072896308820be2035c2bd05720afc171806900ca01ac15a83cd150e2a2c0c68a95135601ac03482b90dc126ae4de89e70b2625644ab896312a602b40e88335015e25cc4d5895c937b254c05681d1015e00ec4de833512c526f64ae88bf137a24ca54ac9a512c52a2e15a82bf12c62a2c22089c907f52a3e35580ae951b156c2a74a8b92c611041ff4a8792c6110454a895f0eaa2a2c29684e7150e257c3aa8a8b151a1fcc3ca8a8f0d8207fc4ab82f1019d2a564ad818b08420ffa549c9150bdf23cc2f74675889e19d2548c9b712da0e1c1e0836c951f06544894a8d930a255a545c95f15012a261b3836d0aca0f2c2d6407d831601f2543c3fb13920ffa542c55f07452a0e1a5834d073d091e4ac82470a5121e64ac86630ac6091c43c4a81920e100c19f8962930b26144aa4a7f898e299a4c2c04d0b110f8e19283028303255c02983e30a9606140c0896c8abf03d407885cf0abd033e4aa80cd130a033a53ec38911d129ee6328c6c94f304944fc498792aa03344c3862694ef338c53aca3519e21792539c95500a6181a142c285075d296e66d82e319b923be47785ee83eb334c0fa84bc937b09ec2a14765991a26f464746e98eca257a34dc6e90d3527ae4ab813914b52606286850b0cfd20862cb88211141146e35f851a820b0e34082837e8dc326044a9424793d617b2072c2470dc2257206fc38701be03941ad4a7192b62e9c4228bb1178d12864a98ac5094129be6a2860c94db256430e89b094d7256c4f889250b0129a63b087630745299e3b184e5098529961558207046e278a1c8c0d701b20e4427842278766089a41ecbcd107a2e9c5d84a638e120e7a530cbbd0c722efa52fc3b512b929765198d2a94b70f6c23148c78cba231c2f7437b87ae0dea52cc3d70705295e286850b074529561098a4e94a7020c2954a518fea14aa527c2d513120b3a526c66b0c1d011e02380ca949715741d7407b80f6)))) (q (q (ReplayFast.packedGroup 6 0xc2c0554935926a256a56dc953158a2b6a0d6c25703592e1664d8618970720e46324a87950e1c125c0c6990e1d2dfe63c88390f9120a603688288e871d043a14b7d86160be25bdc305063e0bf20ffc19503261fcc51181fe94e32e6c53844af89ce14b2027c24b009d117e257845e96f31b9c48f88a496ef14b44fa8680968f247c2848b4696eb020c0674b738fe62ca20d6c25516dd06ae0d681aa96e3092427d470b82621c2a5b7c7f3100519e628486788d6f150c35b84970a8912f667184bc96d3241c642419199ca12f2038c19100e12d9e0ea8ac684c3099c130849a8f031e8c3c049dd93ba17ea5b2c7f3039a07225b1c5cd0d4e021a3c3c78713a517e64f7893b0cc601ec24d44b98b9a1a9c2fc44a7894e12e25afca71162127ce4aa84e70ffa27cc5204b5d8996137c3cc4b5b90d607fa5abc9c907f52d5611c83e2966f206c40c4b29839a048c59b4b1d88561c7257bcc8515eb326c5444af3854a0c1c17c4ab189f2143a0e2c123038908ce4aa82330d4e125c24345db92b2175421d4555903a176c2aa85670a9d1f1658d8af715621f1453087b695e333546734a358e5a04c449949f7920200224f1c95b00660e7c27ac19109e92516480894483a7074c1c349118f461e5a348c5970d2211f227ac95b03d613d243bca351a6e177c6a2891110ed03de27c880e809f0abc4f1401784a2013a009c017002603da460c6e3021627da259c8c1096511a623484b29187230446145a388d2230a257c5a3095d129e2d184a68c332bc430c4a8d95e23302544caf1197d12262448af488af115c57a44a397c2128a53ccb7715e528de1e38a8892572ca44b148ad831a24aa40cc75711591d7e19e8127076e05822a4c75f163910ce1a68548861f10cc187415990322a32083c159020d054e2b2815286830d0453c41f78dbe28da097c12f03ed271e15289c696a71f744a8404792aa0354023486f90de0f9a5a8c2a506120a024c6c25b131929364ad84e71499087610e81fe80670914019443b887625620c7c18f0322288a316c4e50c592b7e0928121073d2b7611c830b15ba270c56f4033824a00ca5a7cd451ade21da5a6c91f0de222820cfc5cd0cad018e0cd8063033d2cd65e3879293a72cd44e947bd998e333a352c6a50f792d2e54183fa96931fd44da4a158d7e28525a3c7f9160d2d0e20784d313550bde220819308f613e417b4b419506268a33ec67d0f0d2bde64c8af6967f0f7449d8232967b254c01c81cd0155239e52e88e696770cfc4b14b35966a2f1a59cc80b074d26ce51189e0932326f464b84bf13661bda205c6a70c290f1e1b6899106cd0c3e1e3840b061d2cde0f281c8861f0c3c0ea844e81f7048407d48538cfe214a49bc93709aa0eba501ca0312b12cd64228ba896670014119454982421522598c1eb01912cbe4b1818b088224fa4d9caf7136629d2054c05901512cb648f86f1163d2cae51a8d3688eb015423a4b2995062b92546c5cf15192ace541870093b332346478ab1156512d60d384b48ecb2bdc3b289d8964f320458d40e381c6037a592c3cf074d2c8e5ef84a296432dd45794b1f914a28244504b1d898e138258dcc9715ed13862e884e09633229c4f488aa962f22dc40a87b113d2229a586c6dd161908be4728ce714fa26f41174b158cfa2e72589c67d0f19222652e8d6f11112c465ed87bc911334dc6a288778c1a21da3d8c81511111ab635687b0845f242c52e822f11b92c3e40a86d0961b205458688d913d22222586c8d90da12a362b68a8c849301341244a4194660e8c24c845c8c67164c52045618d3222dc2b04549831e03ea245c6330a911136226848a961715740434b0980da0d92015c03100552c1e3ee86e70fad23b647988ed12dd2c161d1886d89c621b22b0c56110911f263e287c896071a2c523411d8b5a04741234b018b9e17441d1426f92ba0c2c1374a158d862852567c963054a2b3a3bfc95911ea1dfa0d4cbbd03522efa57fc56502b52bf64aa87fd09ce149a520c6dd14812ab64af87fd155928864af87a314412bee0f181bc95f3256447a8563048d1ee624a83ae887723d421d46918d861a4440d87b8915b1a443dc4801916e1b74456400990020022573c3cd075d101620d8404891b12343e4484f909e257a559c745075d213e35f884e93fb258c203841910d11d0e30f861d05ca1d0c1d7484f92be1ff4273890313f117a642785e88e07101c205896c8def27f451a86f682c71c0c5738ab302c50a3e5738ab3051d239e4fe86f691bb27f447347c98e061f22352cab315ce1a9230cc70311b917fe3818618885b2acc21644ab8e062acc57385ff095512365598ae7091912ee3818ae7156617fc25d474795661d1a356cab315ce1ab2258cab315ce12c2254cab3095110ae559842a8cfb2b9c33e464795ce2acc323488b95ce222a005cae700162e3c5d245a393fa168a2f4c9fd0bd12bde3818cac95eb2b9c5c64af395ce2e2a578c703195d14be2978526955f1ff424b8518942b1ff424c87288c5f114450a45498c5e15242c149a392c621a44d183fa920b24144fc46a78c3a1a9a50ac5f3010e105c557403380661c2243bc9fd110628520c4c18910ed2bbe45c859311451e4e3c987bc95db19ac575c5cd12710d1e120834695d31d9463c49fd9afe10a46c0470399460aa465241a98c46) (q (ReplayFast.packedGroup 6 0x95c12a8bcf12c60a942a24997861220f22bfc57f132d2f3e2078962975b234c46d82e4973310a42fa4b8796e62db612b89b696d7105c434454592c61fcc1ff41578e7a151207ec17101fa055a433c73d10cd2d9e4ae87dd150d0b2e10982df05952d8e4a980ad015e00ec0e8410588420cfc0824b57946218fa4f5c3cb0e9e0ed214dc6490535237665d8cd511ca29f44858bf911b91f164aa81e303be2eb4252474596361f143a28c8c84f7198c0e6827a90cb043c4f5485f8a8621942b5885e966f093c4d345918b2224f2377c6ef166d0ffe4b18b5707fd274e19f8997874e0d6c4cb460f821e0434307458d8b1a16b24d3c2a517ad264e02a899282df07ac029816e93430edc2bf483d92a613c45ef83a68d4b049c0b0448989122dac22b8459168a26845b6447392a600ec23941d3871a074a323c69b17b50e5e11c8396896312c4352457d864a1a7c4d3857c8a2f11f44e940f581ea145a258c4b10c8d0046008883c826b04d45e74a0994122e625a9cb6312b1158647a856085ff1fd417f4a1581de285240bc81717dd25d6136897496071d545a94013970e254a007c00f00251d763ae895493bb0c645b3462d8eb218b22fec75716050fe64b185fd07f101c615680708c2f256c4ee861693bf277c4aa453b84a214ea4fbc67113ed013e1aa804e90db1d6443648c181e62302195c31106550b061608cda919f257418388ce95e710f41218af293e7007400c80fe8c93008c00f80fe83fb27cc1d141fb83f607f431e86490be525060f1866b03352346468894091cf349c4734c1591b22002609c35b04ed10960c6841707f51046212841093b7063421283f89333257c48189da8b970f3c43043858436172a15cc21b078d07561c289990701074e4a9838b09e20ae40ea81d298231f8c29b4807868a201a607c7ed17cd30362e285ae9587082c03442ff8d3e0bfa4cbc213078d0b0666e8a5b132d08ce10382cc81c7255c0f2816681bf187411940dd81be038c06e835a85732b0c15c835a856f0adc160854c80c32554192805300c1012606980b9017e02f405a80489817034c15c4c09861201d416645178ace145a101c203043d285646c8a14980f082c1b34b478eaa2d1a013c16b004e118a4c0c8d913022d323a7c74f114930165d5899b93360592601c95f1206137c4fc4c018e5a046c4994bff894a036c298407180ea01c2161c2c305ba1caa5fec22110f12fee4ad82e50b9a24d25fccd451a6e29744de87bd8f7a33a25dccbb912b102664a980ad013213c25fbccdd19b6197c3308bf2809301dc2a58049074d2fd622183fa97e71eac3d9896e97e310941fc4bef8d1a291a5e0cbc1074d0806100821e97db0e9c108857097d7254c01b80d501552fa64af87f50ca529fe360892694b30e9c1ad8a5885770aec53f4a5394a6189a5f3cce514e921ee01d80ae8a5301ec43d85288d8b1b144af4be58ff2154a5f1c95712120e9c0818a4280df01bc1d34be192a605c448484f117bf01e43704bb780ee0e9a515c0750dc1010603480409417256c3358a1c89d7110c275874f9416228a3a6c95d0db62af2232c74f0e9a11921fac1cd07e920f651882bc859f2e6c5158bb71079017e02f8065059d2f763fa86f10d7e1ca25edc3a3141e24f25ecc9530aa212b23f4c69f0ff20bf216bc21505ad0c363f4830c93a71b0c5204647894222145b08b21173a191c4e9895897af0c241f14bd59172228a40cc0830a591b6636c881897a3132c2f94b3192aa0204598417386520c7c0b94bcf873e1f8c3844bcd92aa2b5c50887469793318c5bf4bc78eaa257a188c31112a5272e4ac84c715f10dee1a7837a895f257c3fc84ae81ff2dac5b68957139603fa037c06f010a290a482c2c9075d23be4af86bf120921de69988768b3b1f7c477409392be249404943db849e0f6a2cdc59d0b361c123a7c2e50e9e11925e2c509033d2f0e4ae88c9150d0f6e1ed896297830d6c110838496a71b6c5a94bbf84f209ca1edc3db12a50236046836487b70f6c152843d12aa0c940f84a5f92ce152a1edcbbf087a0d141ed813914be257a5dfc53712a519364ae86dd0c992ef62b786a69757078c5d54425884a257a52fc75507562d1c52f419f8cd6067a5ddc50915d90e5e18584f907c507be0f783968b0327c42c04975850e27744ba4bb9898e1dfa5d9c65b0ac616ca142c2850973132c25c497992f225725d7c665101925ae4b5895c81f31e8407c4a2192be240c5104bad89ce256a582c55103910a0e4ac855d0b660a0c0434a8b8aba2d8a4efc49113be121a4f6c139088a0eaa07fc17f074d03e63ce84f7090a27b2009c0f901fe004a0d1c1a305190ad628582b4939b34cc2ef89cc8e7f1754545413d89da2c1209ac13d02690a264ae82890db61cfc23cc47912b92eae0878462975316ec40643a187420fb25c7c95b03d62e3a52cc10314b127b62e185ae8c23184430989ed12b52e9648f8a9d0fad2e8e29c81a70b612e6637586c6972f11fc1d14b9589c614aa5c9c05500a612925c7c95b084204340cd4a2d92b6108451649c18eee270453c475d8cd61d721bfc103071a0dfa09ac135073d1e1e5c88b9b0f0e25625c6cbc70945214e23e885295ef0d64450426984ca09a417c44758d562bda226c44d08e92e2e33184ac93e7255433589f2971311f45964b878072) (ReplayFast.packedGroup 6 0x255a3a0c9590b9a196c42645db8c7a176c519418f8842091427c818f088224fa2ebc9590dde175c1d1855b010d18c631c86310c761d044b74c3f8fea0832616c215081e302220fc41b083e0a32612c03704e130362428c0c97431edc07f8b1280ef255c02981e500ed28665908a1907291fc63f88b9f8fb61f5a488cb1314320a3a34dc909074e05fc2da44dd92be13744884575919215d216ec69b12b90b6616c82dd0a992e765808612951b257c3fe89f895131c7458947438e861a9a4d6c6990fba1c32465c95f0ec6232a1b5c36b135a0d9a51dcae1011a28ea36cc6d907450e561ca8a7916b22c724e7c4a1162a31645a2458d91161632216cc7f085926ee64e8a88920f32745464619993a1862462cc9b1519221648388c48f1b241c64346ab8d562312244c489173d002e244800a88af115c5cf477788ae2e8236dc45700150a3e147878c89430a3c5ce442b89421dda1cec4a111090e56215877683f7273c0fd4361872a0d841ce895d0b061b6c23c48cf919e2572494c92912c5149e293895e8ddb1bb461241ad937606b260fcc5d12bd07260ca81c8982b08e462b4bcb8ec22f2a605cc3f12a915be2b7895e969b30b44af4a159816254a463c8f1118d1f1608c8c1e8b23205460a423d83ca1f12008c23d0021042e078859081eb042c07a452f8a5e25523ccc4df0f311e4e4af87f916991b9648e87928bfb1b942fe497581e22852316c97512b5003e099800e8ba317443164abb82262aea642c08311951e7e3fc8a690fad1ace4af879f0d66194a40bc6e30ec2205a4a8c6db12a131ee641844116522dcc1578334989b164c45f874e96e3090c21e8b708b1b224462644698b1a2f4c63d8ba108d22c8c5c882ce989b31342344c83806204dc122870898ff10ac4424c7d92b62e9c4228bb49777247c5dd4211842209ca63dc00b1742224207ec3c901f931de4aa8ad7142210b2193c2fb064e257a63aca150d86236433f88a098e708e4127821d12b9239e12288e697932f244ae4c7198f232043b248e7861208fc01c84e88bc7349c4708a7d03ea239a18dc5e312bd02b64a9831b01592cc64aa8325166123562c1896f11aa1cca602c95703c6043c6024c6b89e2294a106cc2f041931a64ae8215054a0102529c46b0d3e294a633c44116a12cc64aa80531661318654b8272947f25742a68707043628fa315c0450c552a965528956850f09b414385fa98bf00ec01c85ac98bb139c3fc852a945728ac4a946578b9a196432b4c2f985e1ca23ccc4cb0c3e1e8c3cc4c5b92b2132c57c4c5992f6255a3b2c765163528d64ae873d1469122e48e89170915315e18583e2860312141804c5580f6131c119c315046521e61118878839311040e446d5902a1b524d4c9a910c1314e072824f048625742a189b512bd3146344895e8b1b115c25088848757090c21e83aa81df03cc07788c90906163222fc6630cb6070a224c4a70892117a55dc1191575313e49183d7163d233e1e4821508ce0c1c46782a70081266e4cd846295372a6c4ae4c4d859e2c8a29ac5350f312b265188ac898970c441404baf8106161a494c9290a1d29464ad86170cda2eba4a2c2e513a62512343c6bd0d0d172e2e582c08f0f1e1c66d48cb92be1afc52841d584420e2c0ea48c5918a232c5748c84989321ac4d34c4797220b3a38ec4a10e39311627387fd0a61310e20889ee81ef00cc07b42c392be1ad416187290ca60acc3694c418dba146261fc053064a032217bc32505ed0666214819896230a9414f4a7197a629c45884c3d96c22c8261dca2318730c2c17c44a394e2128a4e9c66d05c9008e0108023003a103c4e941c58316071261bc95317fe02b261ac33f00f92f2e3fa86bb0a552ed65da8bca90eb258c152840f06821512438c87110ea25ba619c6c717a92c9e63c8839164d30c64b1818b162d038e0718be28caf199432b46fb849e1bea573cab715cd1ec637387b082af125c0ab452792aa137429382290f210666087819914992e565ca8956985f0544399456f89ce1fe42b74c2d8ff22662615c95b0cd6139c4924ba992ae014c4ab8109172b0f7c2314b4d8ec62e5258bc96308420fe2558cab112c51bee07282390df5270602a892308c523f637388b70e9d05662cb81588f2723f433788d700111e1e5f98cdc896323645a6421d917e30aa014c02904e90816102821c83530a3c5c8878d094227043c389590f2612c40d48a61000a03fa39fc73f12b121de2b48ba88b0315ac2c046fb962e25721ccc6fb08b90e4e4ac865b17710e464de8a75097e21da12dc39107260e6451e4235846a096c37e474599022c6c3a28c8e86631ca41988730978725543fe875c95f710a449f469b89062f0a2c8c0ef0d361642505ca0b15f628725aec6a709ee2d741d745fd903e17f2615c6e717c91e6e26f87a30f350046018801097cb164c48f874e9157257c273890317c91be637c81e918561bec3a746f9903e1be44554c2b83d219fc3644ae78b7a2b9c07f4c29865228f2613c593084e2b244ab4a71831625645c88a70889f073c2274c2587461aec3434c2392be1ad44fc4b7796ee257a610c86100060b0260fc95f09ee1ad43aa8be8983b2f3c4ab4c1b92fe150a60cc42907f1305e353895897f311144b182a517bf258c3f985ea97b725fc28c48018d8e20025e7c4450ebe))) (q (q (ReplayFast.packedGroup 6 0x11344af802b100232840b8894f021e06dc09c89c0805706342858a670366132200eccab031600740548b5112a5007605488070056257448f8135025a256c00e8509102a1b9c33588b702b21ec465788d111ae257c273879f0fb62fea09ac7e1118d04b6096895501522cdc4a9412d80562574586801c82572e44356402b92a602a45a88c15015232ac4a989550056064c1cb40a99956062c05441298cb60e4c2eb40a9803a254c02a80a90252254c05482a5066a32aa094c95d161a049c36e8b0d06120a944ad88d9102a271c17c895f0d3e0e9435f8903136a30bc10b885e8153256c00e891f015200746558055182a255440a8cb1096204a414540a992ba1644096895f0de2056446c88150fea1afc4818b49052230bc42f8a570cf502763bb8c47094502663168560803b32ac0c58cab003a257c04c809d12a62d44152895b0cd6257436e89d5092e063419f840f053e281c0cc8059036e0ed204ec953003a0a9419a8caa8133254c00e895503ca048c4e382a500aa0cfc18789fd02e605b202ccc2b17b50076655801d0316256a00ec01d123e1424576401d995600740c5895a803b0d244ae86e7123e164c00e812b0a162f3c650401d8b2632ac48f81b3036e0d244ae86e7189e255400e895300aa266c0818109054a0c24349883d013a049c1a7816d0152053404c80590d490276655895512a60c242c9891f03661a4c0db834912ba1b9c62780551336040c41e895f000a043408781350692257445b891f0dfe0d6459688db11a61c44655818d003a195c0d986e702f20274650811b092a1c1c2a686a70fc21f6c415882f104625bc2f8858b11f607e41d74135837205b2054c953061202a409a87e3040505c61d186c70d1a1bb204ec95306120a94533807b099202664a986e101b2035c0bb8171029a2f8404c89dd01390d2648f8cab0692142454f434987d60d644aa86f112a60c5401c891f1956015401982a50e2e32ac02a812906911c5e62781b70366266c2568103021213c44738659840213a204ec809013a1a821f5c6f1123e32c4577434992aa0a2e0198953062a06540c987f30296244c5118207054d052e0db8be102d900761458cab029600744ad428b92ba1b9c45b8b6702361a643ee870d123e1c6438b828b103a206c52b83ea85172574373891f069104964bb828a80570494015414b996232dc0a5814f0cb2257c15a8cb48b3b247c32e88b50b392e0645b87dd170132de6558953007223d40c6830b0bf21f143a083ae91ff247447f444d8cb6158c45c859302b61132388c7110e322c7a65ac95f0eaa247c24a86f10dde1a443638b890dfe252c38f88db116a20345f4444d889a16b260acbbb12b511ce1528c14889b046c2268472994b3024511435786ae3292658c3d7069e0ef2657c12d12e50d7e572840f12560d7c6044bef92b6240c27282e51389085e4ad85cd09be187c10b467b94d22fba32cc6590cca186c33d4cad8ede2ad257cc9bf15f227bc3be877287f30d641fc4cab867e2b92654c91f14ae2c0a653c24f17ad0ef609383bc936726cc48943b580aa248c4cd43ab87ae0ed41d54ca5831e0be2612cc030a852ba65a285bd15d118d631a855d0bd901f619f807c87d70fac583460792aa0c9406d860697df13141d144d592b6240c26a4b31831a2b92371c2e50c2d0a46371876117dd015e4ae823905223092014c057005108d611a894d075d201e127843d100d1cbe598839e88cf2f2465e4307881e0a9410a8307159e091411f84670e5d016e4aa832500b621aa3a2c6b50d4d01f6152840f00f903261eb874480b7016c0644ca38dce1e7a5a0c963081e2d02650c8b70d8e228a543c243150d05261bf8bc0828305240a0816c993f2e441674c8f847e24c24c8ccc712be234c38c8787191e339c4c84c91992221820f7c41d065207ba64ec215081e01a264dc28b19330c5403a8ace908f2da44234c978b76204a14dcc6505351e36636878c96370a7c1b88ae086eb0dd43a2c37908c50a6e14d87450b7a2c4a14dcc6512ba32043a28b1b05362c4a09ec499027932560c784fa99270d144ae83b5048631a2648c5bb0f0d04c60a781310b55270e3f182f88f1b1e344e14c8d8aba16d246eccb311b922ce46988b31149208646c8820991719ac0314bdd842a103c16a4acf842a103c1664a8781ca2364450462b8cda1994476401d8316258a00dc01d00362554278862a937710f4567484795ea211c4dd4809883a10644b64293852609c2058c8d917b902b64a98809016202b401d8a868b2f165c4514ae3881e268a526ca4d031a2b8a39fc65b03ee1cfc1d14c898882315a02cc0590fc5321e50f895298d32574207830718d126664af87fd133130fe0f1866b037930163f981bc939330fc4af437d86fa27241c04b8d882e0ffa153c39f054e087a4e2c615180a184a30cca11085a28645c684a317622ca45a284a0877b0ef41d54175970a18a430c416792ae059c0ba81e3138a290a62ec95d074e1344612c30b18492ba658e8b1293872bd44dd862995d23202023c955064a011a040c9550102014c2788628851700441cf421192ba0a2c10841bf8cc6196c0df46119246255c0f5810d008a266a10bc615175618420fcc1f9042e1842215c42b14f22d6438e446d8d3e11b44e182fa98b3257c2738a8c98af07940de499b9336) (ReplayFast.packedGroup 6 0x35bc2c98aa1007622e42b1815b1a9a00ac4ad896312aa0a0c32d85cd0d9e164c45c8183054a0c24550803b1766158c0ad8c83036a05fc0778309082e2e342a281b3047e080402480aa81df14a437e80af0d3a1a9a015c95d18c611d407786ab0d8e06a42ff8c6d164e32ec1c8802b15c90e4666a88e50f7a33bc1c88cc7199e338c41685f910c113a634f87f5138d012602481f089ab180c61142e78ffa20742aa83af0d2e1ad442482e7048627fc395449b8b9a2d4c04386b50e861cc2141c95b0896257c4b1814d050610a448f83090cb6173415282fd0d3e1b3c45c85630b26056c550803b0c8a25fc57283350366257424d857700f6210a236c8610b7232421d9c95d18c613a21a1c2a5193230ea141c44b12c62c4204dc09b087a258a04dc09b069e258a04dc09b0829093e152830b166214a456742438ffa1cc2101c7f508d907ee0ad894d05060eba04dc09b087a258a093c95d0dbe15dc2a183b28137256c4af809b024e25540fd87f9029a061a093c24f134e258a04dc963024e30741a7895f12aa1ff44ad866b09ce026c2e6865b0ac6080c0728257048609544ae88c9029a121c30087f30bdd080e32d8593178a14da093c96309aa0d0c1a78b6d024e0a941eb8b7304060064071434389aa196c2b1895b12c60d3c1eb88b90b2616b42e6803b054a07c418481390e122f7c1018049015602bc0d9834289ab095412b8963054a2f7a25cc94d0aed111e4ad890309aa306a142c95b120613544bf8c528137247c223809b03f72d444b1409b850a257436e809b12be256c223814d178618f432789550ffa0a144ae83090cd6247c2e68963069e0a9435784b90a0210440fd8577111e219a346c1db0d191b664ae895b12aa139c3fe89950cee15dc346c539126514064aa895b178614043fe84e713be19ac2e689950cee15dc39885390a7a1aec52086e1078601d46084285923e258c12185368137258c223809b123e14dc12a8b8681371b644ae83d7123e111c4ad85cd12be196c2b188c9113a227c4478897147205340ad872d0e6e1d2404d88f5050a15d204dc03b0ac6196c1528309138e14dc1d486fd08a2105c03d82d1059a02bc04d80488973256c33585630cb617344af86af09721a344ca44b992ba23242b1865b12be0074335857702b618043278c44822f045c25c46d9923e2bcc4b146af92b6310c61546ad92b6173437146518b3218ba285c6e70a1a142c3288ca08513086c144469b90122674357468d88222532317ca6912860e8a0b4c1690a96043c0f18a1c82631cf409887308c5b12144d7462991d61bf2300c485129117be60c8995185615da2e3c14d0aed13d64ad810d09e906ee4898879073d05fe081817f148506d62b181b5037606e424d8343971a14a20c3c9550a121d7207dc187068603ea2e0c123006609144f080550eb90af615884f910d60af22a6c24b04a21cba240c72d0e621b04552416f95be05ba227c83918f22b445c28d330bbe349c6b78c6d164e007c46e8841198e178a20ac963054a2b8a1d9c4810a990626222875f04ae062218cc3b3082a0c6422745a796b22a222c8c95d117e162a23acc6312ba31e441c84748b1725743ee874c8ac325545088ad7179a24421c2c1130b9a196c55e8111022e132c30f8b530c5e169c1c244e998da2c9a09ac91902690eee1dd89dc8953076c29844958fce17ba14cc29907d9113647585c287d7257445f847f1209068e0d184d0825316f455b8128874b247c47e40218952244200fc8c50c52241a00cc021003e00644cb89528727205441b43498b2622f448b874e852308fc14841138cb6044c08c8a8a82e331e45b48170852300e41e4820904dd01f6220807c8517008c07141f98f6e31bc640876481fb073401c80fc82f3254c185820709d105de00e896282e32bd45c1878c829b00744b1412d935a2572094caab01fd046e4ad8845174e2c545d88b3517222c4a054c1510e15012e3e487b50bc90076655818b009600744a9895b17762d42025ccab0316256c054895312aa007419289c6803b32ac0c5801d12a6256c0548cab05a6095412b87f2803b257c4a9895b003a196c0548cab0ac622e42c98aa10076046c2d98055025219ac0a686dd025a245c48e8309054a0bf4025817702e1012e19c892302ee06dc0d981b90caa12b40338a5f009605b457e8b330d3505364a9895d054a0cd2094c01d0b2622e46b78d4d12be254c4ad865b015233bc562839d168a10ac3bb8c7d0db6224465584a309662e9c63c8aa10236158c5ac85b302b601544aa8ad7089a28445868839198e23340948cb3054a17fc0bc8917123a07e44a9830912b6007432d8cab0b262a8401d88b90ac616cc0ad818d00aa06dc0d981b900ce1324025816d144e210c0a641f9867206dc19a81b918c6012c0b681a918da1e342e585c11902334c46f899082f302a44a989551956007422688b90b26196c2b1815b1542046c4e386dd007606346508c4f036606e425684c9144e210c555804882ef02fc0d984ac82e319ac32d818d0a022bf40db81b3037212b4264816d0a82218c2e382e4829b2aac34d4129831a0e4c586856311ea0cfc2c98aa10236063436383390db215d4491871f0e4a253c1c7810f070610a44fc8601025104b64568501194102a64a9801d0b262a8401d811b1956063448f8bbb0de2)) (q (ReplayFast.packedGroup 6 0x78c645411792b6045c01581210a120734335895f09ce1fe44b1801317fe11040bb412192c6110407b823912be258c005895b022e19ac0a68add061600ac29d82fb050213ec193869f0eb60f0c51981210d66173401c88f5039a2cfc59e411781ee258c4aa844112c608e4185802b0a760f8c1578b7281ef00ac4b18873022e002c4af809b0dde00ac4ad812710da19ac27387fd08fa07340a7800b12be026c377811712b6049c07b85cd0cd60c2c01581cd00720f7400987fd09ce23d40ae813d0ab620742a785f10c06308c06f415d8dde21b423e87fd09ce19ac2e688f517fe04842828a330a821b1c2ad843b0dfe17c432e88af1289053e4ae88b70dba228c650881d0a0a126428b8bff007612b207bc66b00560734009895f0ffa139c4b180db017e11040a685310a1228cc1e180f6824f002c093895d12b61b7434c88b70b9a23d432d851515f1049e4b184410136002c4af895b0dde049c15a8b89013627fc4af800b12b6049c15a802b029a045c0a786c715dd053e46988db056a1d5434887f50b3a173447a80f10a1a0e645d28657039a1f6427e880d08e22eb447d889b0be2209441a86fe824f00ac4b18c7b12a9045e0158963022e21cc4ad4117824e002c4af87fd09ce19ac436844b029a27a437788f50056258c367814f12ba22dc08b83090896247c4b182a505fa21b437788f5017e1b8403d873e822f1d740fe81210c7a156c346811705cd053e225895f12c61b3c18487fd10da053448e891713d21bbc015814f0056247c63d8962829f1d740fe81210bb618f42ad807b093614f437041278caa112c4aa895f12c617340a689e90016053c225809b12c61b3c4f48127124622e4453412792be002c2e8809b12c6255422584e90d9e17340a6891f122e27a447a802b02ba001463d864112ba27bc42688b70d321b441d7896b024e1f945d685d682bb00ac4aa80190295053e2e8844b09d21b3c18488f50d8e221c22e872d058600ec0ae85f9075e2d7442680db1715052e09180e281670064184890909e202cc515839e8017258c015887302ce256c04d800b005614240e6895f09ce19ac2e687f50612258c220814d17862ffc61b8b29029612b403d80750326257401d802f0d960e7c0a78001103a145a0b3c9550016026c48f802b12c6052c4ae850b12c600ac005895512b6110459481cd029a064c0ca812300561a4c00c85cd0136247c378895f0fea258c152865b0ac622e42c98837157e2bac459865703060d643368be302ce0c2401c8033144619620b3c95d021604d453487d70fb6274c314896e829711045948193032a073409182a5061200e4019801302f2288c48981f1054e02e40a5414f8de2247c45b85970ca21bfa005c02b12c6002c439895a8017258c220814f0016207440d816714662bb20b3c02b12aa0c244b182a505fa1734005835902462ca40db830f106620b44fe817302da02e429486e0829f258c01581a90b9a0c244af8963054a112c17e869f02ce123c0058893110e247448b881d10360d640c0895d047e053c0da8a330cd6139c0cf83f917e2108c615897f0c42186c39386b50d4e125c254872c836b258c4ae802b18f625520d4c87312b5067e4b182a5066906064b1802b10e6112c0b385cd0612257c4b182a505fa1a7c0058893110e247448b814d0e5a0b0c39d87390e7a191432086ad106620b411a417f86aa21e2005c00b12c611045a8416792c6112c5a8400b92c61104005414f854a0c2412283571251002e4b1802b10e6002c4ae856312c60a94184895b0b9a053c4ae8963054a123c11f8245082e15120a7c529159d002e4b1800b08422c42090c95509ce277a084c25f194903be6318c7916c22c843bb809d188e12cc23a8ad10d56334c5c2822e80170c244af809b12c60a9432d895b0b9a0bf434f85930da2248c36e88b90ac6103c19f80ef12c60cfc18482a50cb60bf434f86dd0b2622e42b1883b0016000c28a873d090a0d0c64e85b702120d6c0a788108017256c4af8963081e0a9419f8a070612173417e869f0dba048404d8cc712be258c152833f13fa256c2078a0707fe2c44015830f0b9a0c2417e8ba716b2002c4228899107231e46778cb312f635340b980b30686318c5c8839d08ae2d8463e8b211186128c46684750bfe334c4728167018e0664062816482cf25ec5ac8ad718fe2d845908a1112b621145d38d6f19662b145c885610e8e2e6c33e8b3518da2c9c65d87bd199e26f425f86f714ea338c43085cb0c3a1a4c0a18166824325543358c2b12fe171a077c529049e0b3410d8515029a27bc25c40b382420424521402b92c6110404d89630056164c059895b084203bc0bf818b07f21bc45ea417f92c62d4401540ef923e2d42059c09b12c60a94184802b07be164c550803b11722ecc2e68b5117762554192805316aa2f5c0f78a7305d22574125825101b202cc5bc8545036a10242068180805700ac4b1833e8057026c2c9802b0726236422586d50d9e258a024c31106160b72015c963005611040c58b168057258c220865b0136164c4ad8283157e20dc40d80490056257c32d85930b9a22e42b1815b12c613a45a98cad0efd0126519819e8057258c2208b4508b22b5c1ca877718fa2e9c36d895b108a22644af809b12c62554562861909660a0c32d85cd16b228441848cb3106e) (ReplayFast.packedGroup 6 0x110404e8b1081ef320c3f9409d88820cfc57283f7066901b6214842313f2308c07b86a6806b255406a804514a500862208021067e2574152833515c9008603e802b004201b404e803507b61b746264035805615cc4af88d90dba256c2af88bf0cb61734089812709da300422387390e76150c332866d0996280a010c441054a25542c988bf013a1b740c181ef16f60084015800b067e0c2420780230032074c08b83c7006a035416380ae80430a94010414787be0522010c02105a6095c12a8bde8043255436e8ba715ae31fc36d895b108a22640368c63168a0e543bb8c7d118622fc0058a11005633bc6a6802112aa256c4af832514e6036c3cc8c4b02262af2010cc79107223345628619072a12845d88c63108a257c5c88021166a113a09ac543131501b6152844112aa002c19f8b7d081e01b457241278dba236445f8a350d7e28842fe89030a8613dc3408c0109ca2a12064c3b70fc61a9204ec91d122e112c4ad85cd0056257c18482a516a2271c3e9869f013a240c35f80c8813b112c5a8883918f20a94005840f174e2b5c63f86db12b6211444c8cef12be0ffc5ac8b6114321ddc04e8c7d0966233454a833503262e446318c11173635345d8844f166a2b142b040c9936a27e4601848b088e1ce439d85430c122944332862b10de2352036c309042a09a4133836d011a0d941c5806d09e2288c03a80ae805700ac4ae82a5081e110419a83fe8057319c015402f92aa034c03c80cf00ca287a015c95f005600bc06488d90b2618cc2bd885910aa26ec52640c992aa0cfc01588d9005e0a94184895f0b2611042bd8b11082a2cc417c89c709d20a141d4857d03c60154064402b888200aa08bcbe3028e15fa077cbf300aa0cc2070c07916ee0b8c50f409f867e1b742c988bf0af6060c3088c1280b3219c02c402b813e256c439802a8167318c227409f805601f45e78ac5005625ec005895f073a2d645b08b210eee31f436d88911a9a22fc19f840f054a281c59885df1a6620e436e8cb319de349c6b783ff198e02cc04e8c6301de12cc355844f01c2046c6158bcc80571104015408f958a2e442b0402b8b2600bc45f86dd0306103c15283ff168a116436d800b067e10545d3895b108a226459882d30056318c6638b11085235bc18482a505fa1a7c6598cef12be10ac3bb809d193e12cc23a86ab0bfe027c3358199185619dc0dc8193036e06543f18d4d0af6178c4e0816b1842023c408409f968a027c4aa402f805e112c005840f054a2d441698117005e112c152830912be1b7419f841516620bf434f89b50c8a111a08bc95d185a288c122892b150601b4434837106d500be225800b081e0a9419f83ff022e00bc4ae88cf07920c1a070c861184214541c682b8805f112c5a8844b00160cfc20a8b110852257c598802f1856045c4ad866b09ce108c311811f1842008c070897f033221145d38ac5073a1b6c44c82a5081e0ffc0598c6312f6331c2ef8d331ade27a41848cb319de349c36e80c715aa10b45908777193e027446184750d56334c2ff822f1a9a223c5578500818f257c3fe895b0cd625fc6158309138e031c41e800300b20ed42bb40b3867e0a940158c38805f112c005833f082a256c4228ba7158a0e7436d8899022e008c4bd8b11083a0a9420783ff061232cc677895f12aa31dc17c8b7b0dba2c845a8802b03a61ddc64f809d18c60f1c46184750d5622fc10d820b0bfe14540178d4d13420f5c12b80b2805f082c6638d6f0bc61fcc66d85cb005e0aea08bc44b05a60a9420783ff022e257c225833f082a2cc4588842912b6049c4aa866b12fe066461584e706120a9417e869f0fa62d4420783ff037219540db84a513822aba093c2a50896103c1ff82d3022e32cc00582a5168a11642158777193e112c19f841512b621145d386db1132103c1ff809d09662cc432d8b5118f22c44214895f013e30ac335897f13b223342ff830905fa031c05f80c505a6331c2ef8d331ade247448b89e919de349c45f802b08ea334c0d981b90392064c2568c11007635342d7822f08da30340b6411792ba091411f87f281ef1aec4fd409f854a2b1420783ff15ae027c19a895c813f002c19f8415174e10ac50884a117620a9422c8777193e256c42286db1132103c1ff809d09662d4463c82d319de257c41c88cd0056318c0d981b903ca07240c98b91182200846a68b35089d00ae207821504ca2c241a1400b8056258c439800a81370ad454e401d81ca1afc04f86c304062ae2005c00b12b6056401580f7003a026c37387cb153a07344ae84e10072135a04dc01d01ca258c1528ad8803b03dc4b184410016257c04d8963003a256c2e684e70cd624d409382a5061200ac5a887e90a12061c5c98116824f1b9440a88d90ffa2c6445a863681ef03dc4b182a501ca1bc456c40f78056255404d800b12be258c07b80530882045a07bc963088203da08bc963054a0c244ad81590b9a20545a883e308e6247c37d895d11a2248c46b83a5102e04d42cc8a5708fa29a45f787ef173d03de4af800b0d7e23644b1801d09d21ca2005c963088203dc08b895d12be002c5a3812705a6258a07bc96312aa110407b8127134e258a093c127022e25744af800b168e03dc4b1844116a1049e4b1844112aa03dc125802b0a762dcc4b141178056258c43981168243))))) (q (q (q (ReplayFast.packedGroup 6 0x17644ad8ca713fa22fc3738a0705fe00bc181875f019e038c03787bf03ca25e44f681a1075a30a407b821b041611e439b804c80df008c4b182a50016103c21e89550312256c01780cf0612257c17f833f140e0c0c4fe83d70f2a14ac145808305c60d6c09c89ed03420eb4614898517f2082c10f806f180d04263ca85e714a600d4145835481ef293c166807b10863144502808309be189c02a857681c70cfc09c83aa819f257c4b182a5087a002c649840f067e06244ad8a070ebe22fc2c9865b0d821ad4493804d87ae257c09c81e50a8a013410b8a5f05ce05b2017c02304aa095c5fc402392c6008c220895512c60cfc572847b134d008e4b1844100421bc448f859312aa258c005833f054a0c24572829f13fa107407b800b12c60a942078cc7053e10a419f89a312b62b945988021123e164c37888b31a9a25542ef8d33061232cc69388bf10fa15ec0c18b59005e04243df81e5036606e45c8810b091231f401181b90042257c3fa86f1067e0a94184865b042a2b3c641807b03fe210c06783770a86270439840238046285409440238236008c4db80e315861512084c02f11b6008448f85930de222fc0c18963054a103c19f89a312b62b945988955021204ac6318b5912c60a94005840f067e268c5d38ad718fe256c4228281198e2b944aa8a110bbe34cc1848cb30042349c4af86b50e262b145e682b90eee311c25189cf11860bec23a8bb10bfe0a14141814a8257002c4b182a5081e0cfc4d1829f085200844af87f50612256c5f4828b123e25542c986f1117e060c295808305c6045c4b182a50016103c19f89a317222b9414f84290042257c3fa85e70612256c5f4828b198e255450885df1a66349c0dc81e5196631e441c8c63174e2b5c63f895b108a0a045ac848918fa230c46685ff12c62d141ca84a308ea0a145cd8bb1123e2b6c2c986f1117e060c4aa895f02522c4c08d87c30fc21f6c32b896f158a1eb409540f792ba085464e8c9902f608fc07b417b860631a418f83cb152e060c0ee81b90326320c0ff818106ee290c013817b074d0a8e69482a2822f0cfc2078023022d0b8e4aa80d5008a1622145c07905c61782141c07901a621ec51f41098b26002c19f82a50612103c32d802112be08545678bdd193a01ec42180cf17d21a24001848506b628da067c2a50d8224c407b402f96b2008448f85930de222fc0c1800b12c60a942078cc7053e10a419f89a312b62b94598895f0fea25542ef8d331966349c178802f0212033c0058963081e0a9419f8ae50212318c01082f1005e2d644d18ba715ae31fc4ad88450502331c4aa8a110bbe34cc6598d2712be1ad45628bcd05721ddc62384a3139e230c17d8475176217fc142814a819f033c3df81e503722e442448c7d021604a4145811b98f220e46318ba715ae31fc4ad88450502230c46685ff117e1bc42c9895512c6196c4af8b4512f20e5456d84a308ea0a1408d8c6d164e32ec66782830ffe242c12884a7049618346a286f3097a172c430804514bd042e4ad895f042e137c30f80550c26042c1188a68819f25545f4852b0bce020c06782e901aa0d5602a87310a860f3c132c3a705be29520a5c12b17221582095cb5919662cd46368b271976333c14187ff12160944253824b0c1a351437984bd0322336c66e87ed05be2dfc573812b02962d12084c21502120994584433d84a20c466a28311094d03e607c855d10ee16d2193c8d904190c66537824a85630ac444443118c1a092a183cc250e650a8e69382a313a2183412584a70bba177c15842fb98f223345c186aa85cf30341d742c787de13dc34f89f516ea1a02161c86108da32320b1c4bb19ca058a15dcce3096d0ae62168a788563297448642a394ba34e2149ccd519d10a1666988e28507334c67442818db62262134c88b1131099e36d889084bf222c44842519ade21fa127cd6f1105092e6b785e8848b01ec26142359622258a117c59507d5080e1af896283fb2c6c4b1414f829e25720fbc687074505a6342816882bb05744af40fd824603f20f8cb1112c507be31a895883db1b9c5c041d3887207ba0e4c66d11fd06de1588c2c836b0e6c1b041a985522e620d0c4350631067e21883ba8227044c4ac41998546323a0c4c9bb12c504565e5895e802304543e2400d801a0042085c50d0215061e4238170804300844b140fb8796317a00ac0fb067a11140c480150191060651182a682ef1b040b3c0270d1d04f640f813c82bb1ff4477413d90da1b0c3fe895d0a2e04f401d82930e69056646c8a1a829f22fc0f6411f917e196c48b8494818f062c0ef8a31160900862208021067e105204ec65b12be1ff443684f706361e5c1d786390d821aec26585ed034229042d2818280db000c5f68a2f07962bfa02cc4f706360ebc31c8bd0805703246a6402180420164015884f12b501662208b51162202744ae86dd12be00843fe806d12b6139c33585cd005610a40cc8423185627e461180590c42188c36086a71246236c469871f023e0df41c580c7029b257436e87fd12b6139c36c846f090d0276220802b12be008404e806d06162c443fe895b09ce19ac2e684290846308c06f8b3c813b31ec036c021013a00ac4ae81f712be1ff44ad85cd0cd6139c32d88bf088221b40368b10826b257436e8135075d05260fc8cba813b) (q (ReplayFast.packedGroup 6 0x2c0108bbb0032142448f801b00fe258c54f8b8e803700640f580230042257c3aa8b3b0016247c37886791776164c32d8b4712ba0c2c43687f9003606342ea8963084200a45168b8f07fa020c05b8417013a07bc03d8771015e161c01d86bb0a2d006e4b180230016008448f85091272148428e866f12be1d5437886790b2622cc33384fd0802148c00c81eb16761f7c5dd865b0ff22a7c0148481145a18c4021801a80b30064011802112be2cec00586f10ff201640c685d512c600a4010800b003204344b1842100d6020c5dd802312be1d5459d83fd080e105c4c1891f0de2164c0ef8441165e28b427982ed055e017404e835d018e02241e78abb01da06aa02cc10d12be1d5459d891f0de219e43ec859311662eec32d87f90a12077c49c86670cde13f44768a6512c62a7c0148a2d128218ec04180870aba0162031c18d12c610840ef806280db142448f893912c6299454f812080d72eec0ef819a8037292c04340198042002c5dd895a801700644aa800b03ca018200cc9550016006400d40379a4e34cc2ef82b08037258c01089550016034c00d807f03d6108406682ed165d006e011802112be002c4ad801b12ba00ce185840f054a01e403582d680370ad42c9865b0de21fd41e6891f0eaa047c2bd8b03117e236c28680f90ca61aec38f89fb022615da005c963001621cc00d400b92aa006c0058033006e257402b83c90472084407e83a6806f257c4ad89030046008415a85cd12aa247c37385fd08fa1d3c45d88b1006e1fbc3fb87c705ca079432b8c0b11da20344b7808307ce23e44258851114100de01086e7123e008c4af895b056a17f423e874f116222ec48189550eaa2c1c28688531246235c0f2802100461f744aa832500a6256c2e6895f181611ac04180db138a186c23283d105c900ce4af895b1206008448f80230eaa1fd437886bf10422d243cd803712ba13644af8021004600dc4ae8039052200cc185827105ea2dca01bc5fd1951002e59d801b12aa00dc1ef800b02fe04145fe810d121202040b7400b811a006c01c8021006e01b4005827f05d609f4138408d8016257201bc0210036255448f808d013e10cc086809b006e023204dc95d0522278a046c01b001625744aa81e5052200cc091844116c9002e4aa8021123e1bc42c9800b003622fc0c1808d008a045a046c0230042247c4af89550b261bc445f818300160c3c4ad81e51676023404d80bd05da0bcc17580b513fa05cc2a58143028a02aa05ec46b01b61e6408985908137008c010895f12aa162406d879902261642046c95503ca023404d82ed05e602d406089fd002605cc0a1854a811b0f244aa858905d2035405e899b0282023204dc3c912aa266c0a0846b0206202c277408d82062ce2023c7f5160611044ae8b290b820a443f9401b8036026c4aa81eb0042011c10e895d0046302c04180d1011a2a741e1844119060e5a046c047003600844aa821d00ae31cc4ae8be5079608441d384410119026e4ad8021008e257c011855f01362f941e5821d12ba255400d8c7300ae08441d38441011b320c0078396808f006c59d808d020a2ff402383a6811b255400d832500db164c010891f0de222cc4af87f512b617341ef80230eaa2cec4aa805314e60ba406a8083028e0d6c214852b0a5a1b04390879d07022294087860f117a274c528401b8b262554010891f12be008c3aa87f50de222cc00d834901621afc46c84b113020154617806d12b6062c037c855190a2e3a036c0230042257c3aa87f5123e1bc43eb87d90b2625540f288d90d7e240c4a281c90cae294c27e88ed101a036c1f381130d062d7201bc02112be1fd43788023167600a401b84170e82044c00883ae806f2cec210818b07f900a6210800306b609dc35089230d8230ba00dc0210612002c20789550de2247c2c9806d03d6043400d895d042a01bc02280d5006e032c17886a900520592036c02112be1fd43788593123e22cc4ad817b001605b44ae82150b9a0a9420780230eaa2cec32d8011011a01b435386431502185c4c683ee82cb060c0b2401b88420434011802112be1d5459d86f10b26196c48f88bf023e15ec0c188db154a0e0c07c86c106b62ebc00d417b8b9a00844af80230eaa247c2c9865b12721f5c32b866d0fb21f7c3be8a02811b164c046838d07960d9c2b2815b16a505b6011802112be164c32d891f117e047c2bd88db01f21d5448f87f5160e143445f82b50cb600445f486bb195227ec2ab8b5282c3258c29d844110e9052e00684d3193504ae099800d12ee134c64c8a30800b255400286b918d5046e0418ac082170584181831f044d039635f899881c709344f240cf862a2b3a037c33f06b615c413b83cb030501361c0810304c900be3da812880470084037802303122eec4ad40238042008c4b182a50612002c207821d0b26247c4ae8215193a3264017804c80df2554010802312c60a94005895f00de062421e8c9307ae17642fa8ca70dce0de40588b4900aa111c0f1813908c501be4b1833f123e164c10e895d00de258c19f82a501ca0bd43a783cb03f901be63483cb0de21d3a026c95d11b21bc44f58af7149100be07282f5150e288c3a788291355008e4b1802100462eec03e895a804725544b1800b067e0a94184840f0cb600844af85930046062421e8c9307ae) (ReplayFast.packedGroup 6 0x35345a4847511b22c3c0ac833f0e7a1cec39b8d271356268c530802f14e22e9c4708c6d164e2d6465d8af1198e1ffc66784bd0096008a02cc95500de0162020c8b9117e0f2c020406f83ca04ac4bb8ba9029501b654b8a3a80b300643fa802911b21bc435f8c2f169202c402a8315081e002c4aa81e500da1ba415582ad1462071c01a895b00b2062c490806f13cd01b619f840f080610a4210841d06e21064036842706e901b64ad833f11b21bc420789550daa2b841e589eb07820f14364891512362fd451e88590e86063455440358d7e1fd44aa89030ca6294c01a89c901a602841e782cb074d01ae66d8cdd05b60b842a84063872a2e6c4ad8ba716be211414781f880531104014405d98c6256c4228ba719662e6c5af8c6d164e32ec6678293004226f459584bf121e2d3a014c95f12aa002c01481e500ba00a409b887480bb06f40c9819518910166207895b09ea30d41558b568097257441c8c7918c632cc4aa84cf168a284456b8bd3158a023c0b187b713e619245e482c10fda0aea017c78717ee0b0c2df8300805300a40058bd315ae25542678b45072a31fc3bb8b91059e2c8c659847508d2318c35585ff12ba2e6c19f85df1a6635346188cc712b62e9c5af8285108a31b45938cbb199e0a4c02c8955001600bc014800b12aa133c19f8c31081e04cc09b84d30a8a0c241058069149e002c5e98ad712aa28446598d4d198e2e444ae8b45072a11a463f8777059e2c8c63186ab12b621145cd8b5f174e177c23a8c6d164e32ec66782930bfe0a1441c8c791a662b1414787b717921fb40c884bf12160944253824b0c1a351459582bb19ba1ed40948b5902c500be496802917a62b5c2678b45072a31fc3bb8b91059e2c8c659847512ba318c5cd833f18622d7c6368b271976331c667829312b6211423486ab0bfe0a145d388bf0bbe34cc00c8d4d1422158c02585950b1e2d64534862f09ca2b1419f8c31174e256c2078cc712ba20e463c8c6312aa2e442ef8d331966133c5a28a1115ae2f4c1528a81011e2ddc07087b717921fb40c884bf12160944253824b0c1a351459582bb02c600bc66d404b8cc6257441c8c7918c62d140ad8ac5051e1edc5e487ed032212fc4858251094e092c3068d4516560aec43085bd0095016669387ff12160944253824b0c1a351437984bd0322336c66e8a5b0fda1ed45e481290f6e2b6c589404b96b2058a014c95f001625540f28029001a25dc0958c04808f242c19e404396560c42014c0190de21fd4005833f1862256c2078215062a25540f284cf054a2b9464181f11502033c2a289fd031a07fc20e823f0d820dbc181831f00962554152800b062a103c6418545047e0c0c18f8c9d067e08545728193036e060407f81f103fe0dbc1bb83730d82033c03d841d031a27f45ee8c3112b62a046638cb317a62b5c2678b45072a31fc3bb81e517220b3c591846917362d7c44285ff02e20a1463c8845174e00646a681b100860c4c4aa831f062a0a9464e8215067e103c00c8047117e04ec37887f5062a25540f282a1074e01643e887cf0ec61efc58f8a13194220c42418029127901664aa810901722174614404795c22a441e0826b01ae2f62021cc6518da010c6938a91000e035c02386f10fea245448d87cf0ca603bc529404796b22c7414d8b1319761edc66782930ffe00dc25e8191008e3372025c92d03b2198c50680a7152e1aa4566826f0ac604c407b404780961fb2021c13b0de21fd42b188b9008622e42b186f10fea25540f2891512361f3c01a85e70ca60e9c3d783cf075e08340ad88d30cbe2fca021cb1f142622cc46d882d103a209c418824714da17c432f86610c3e2eb45f986f50ca61b5c39887b914d100a638c870e8033110400c833f0829006618482a50016255422082fd0d3e319c4af80190d7e1b3c46c8c2f002a25744da873714c20b4c28d8cc715ae133c5a28b91081e33bc19f8cb3072a002c2348bd318fe1ddc1678b2305f617fc23a828512ba318c5cd8b5f18da2c9c65d8ccf052626f41c48ba700aa23646a681e510d22d6458e802100462c3c21383748047349c151401992aa0a940058441081e30d44ad884517a62b5c2678b45072a2e445cd8b5f174e177c00a8c6708d231fc3bb82cf16460bec6638cef1966284400c4021996629dc5f38cdb19ba296c3f682df17422f2200ccd4d1a6617fc5a2839518fe1ddc1678b2308ea0a144ae8c6318da2c9c65d8ccf052626f41c4890b04a2129c1258ac50c1a0a3c6a287b716562f24607401588820a941a1833502663222005c9630042002c00a80230a120d144af891f0031006e04081ba802b2554005801b002a002c1db802100461bc41eb895f1676247c4b18047077a1f0c4ae88bf0709005600a895a8037002c00d818912b5006e01080230de2164c32d801b00162cec4b181390755006e0a7800b12c610f40f8802112be008c3fa87550852044c1f7401982722c0c1d5895c8017008c010895f00162d1c4ae801b0616164c11c8019168e247c37886bf11b2208409e84b08033008c010895f00162d1c00d80571776006459d810d0052018c010800b0032008c00d895f168e015c59d8029021a01b2014c9630842051a00dc5930046257c005886d0042247c378801b104231d200dc00b00422eec00c810d0036018c036401b80b2))) (q (ReplayFast.packedGroup 6 0x1401f818d03ca04e40e3866311d204fc0ca802f12ba257c2c2895b18b61a6428a8077075d011669387ff1216023469385df12be2104663895b108a2e9c6998b91001625540f28a1115ae2f4c1e687990c3e036c0438565010201142358ac5051e1edc5e48cbd199e12f43798d45049e112412584c1139a34a453b82ed19dd0236017895d0a8624cc3f184f900761c22040c35b14b21a8404b836680ef1f8c22d8ab480b300cc02c406383d222e40fd405992be002c4aa81e5027216144ad81c70cc600fc0ca818d069e0f5c09f8005099e00bc4ae86dd117e23a402c81110f32213430f80db0822021c163855709da1d9c3b6867280b3162c55e830d138500ce19f800b12aa01dc152895f00162f4c56b8955099e2d141ca8c7f0eee07945c882cf164611a417d8d4d00b2018c0de8b9b0b0a2d7c03f87f5000a1d5419f89fd032a064c0c681c70cc6076414f840f08521074019800512be1d544aa818d13ae1de44218be916ee1b0426f8591042a320c0ff4033937e039c2c883ef062a08540018a2300660c0c18f8a970ae101de4ad84f5031618fc28782af1461007e4628081003d018e002895f1082331c56b800b12aa133c5a2839508d22f4c63f877717220b3c59182fb173631e4099813700ee07845af8b690112237c27c800500162f4c56b8955099e2d141ca8b911a9a016403b84ff173607845af818d174e02340028059067e002c5e98ad712aa133c5a2839518fe1ddc5c882cf164611a417d8d4d12be01dc27f8b9b03c22d7c03f8bc7026e1fcc3bc8be90d82249c4af8b45072a31fc3bb8b91059e2c8c63c8b9b16be2da45d388451082331c2ef8d271a6628440318ac5051e1edc637801f052e1ffc4858251094e092c3068d450de612f4667823f08cd02364df8b45072a31fc3bb8b91059e2c8c63c8b69108a257c4208cc70bbe349c6998a11158a0a3c3db8c6f18e2007c14b87ff12160944253824b0c1a351437984bd199e0c2465e8a15179204a42f28b59091902265c28175010320e453d4063972231e45a28ac500c501fe67783350166257203bc137026606c427c806d881e0ffa02ccad7001625542678b45072a11a45e98c7f0eee07945c882cf16460bec5cd8c79000a28442b188f500b2071c2c281bd0cc6256c5d38b5f031a316c4228b6901ce2b144ec828f170a1edc6378c7118f22da4637801f18b6272c0c688b91a9a34cc4af8cc710821bbc46f829703d2056c0fd83e10022010c1fb823480b304cc09b806d032a0162036c00b026e28c4099813b000a2b5c4aa84cf168a0e542348bd318fe1ddc5c882cf16460bec5cd8c791422257c663884100da06c409b813300b101b60f084ff12b62e9c5af884516d22b1414787b718de31c40ba801f11be0a5c4af84e909a61b3c4228b9114222b1414787b711ea06344df8841198e244c6a68d3318f2103c2ef820b140e010c03f895f0eaa23d44df806d00ee0fba03fc95d18ca0c5450a81290bca1f2465e8ccf097a12fc4858251094e092c3068d4516560aec5ac84aa808f29dc59585df008d01de2a1848503d901b63ee895f0eaa22e447a83cf127601ec263877b015a194c278821f04c204b416e87130671010e6778335137a2f2425f8cbd1216333c1288a77008501961ad86a1083a10644048a9707a60a6202cc4d307fe103a025c5df06310016002800b12aa04e421f803f03ca04fc0ca81d9005100d633180e7129a1462017c249068d00a61a783d7054a0c240e987e313fa042a00cc91318610016002895e801f08542078c5105c2000c0364005801600bc00284410c7d00161528955006a002c0f2802f038e005c2078005149e082c0058955005e1fcc64440058016255403f80190052256c2af859514d2079402c802f038e00d402981d912ba22fc207804b0416084c002801703ca1fcc00789210379003e0078077073e248c1df86f8800b256c481895509e20014235862714a61a7c04180650d7a14b41d38b010f6a000c522404b92aa014c4ad8903039e07940258a0d08d6189c529869f065a0c8404186b90d7a14b458087b505be0b8421b896d075e0f540018bb680ff002c4aa81e5003200a402c802f006a257445f86e709d606f40c98195189100d64ad8845174e002c4aa8b91099e01645a28a1115ae2f4c562828f0f6e2f2402c8c6300162f4c56b8955099e2d141ca8c7f0eee079401781c717220b3c5918cb317362d7c3c68c6d12ba2c9c65d8805052600a400c86e716921cf4058805511b21afc4ad89030abe099c2d186ab0bfe198c2078cc7050a1fb40c884bf00fe1654534803480ff236445f86e71a9a1d3c2758b0f122a246c01182c3057500d601a80a514a500be4aa805912ba22fc00c86e7005204ec099813709d6134c0178071168100be184802e80bf157c09b813309a6257445f86e7081e086c10586eb14621fcc53483bf1356291c542404b92aa034c02f8626805f01644aa80290032257445f86e7027613ac4ad855f005e1d3c09b813309a6012c0ca8c4880eb1e54502869f023501be3d98c510f56170c180404b92ba22fc373840f17ea26ac54183bf00ea0b3410d81f70f821baa017ccb315ae31fc0058955099e2d141ca877704ce2f4c02c8c630b460794014801912ba22fc373813b09d62e441678b230d5617fc3a7891b122a04dc09984d3081e) (q (ReplayFast.packedGroup 6 0x18c008895f001604ec00284e703ca133c3fe856311721bbc017800b001e079409b801b000a06543f98080805f070c22f81cf0396028c62d802f0066056c03d830b16020ebc5b18499079e259c06980db01aa036429884f10c0a3164360833f00c9021651183028103244c269895f081e281c62c86c10e01018e0058137000a079400d807709f613e4511880f01861182030ca4f00c20b32007ccb30016133c5a2845903ca2e4422b800f0b0a31f412f8bd3164612cc17d85ff037a01dc0ca8ba712b6071c00d8005067e02040428d4d190600766938215081e177c19f895f09ce21140ca818d0cc60c546598b91168a31e46638bd309a61fcc64e80cf003201ec0318843000610ac4308a7111be061c663895f10c20072031c5710d620f2c2b28062810b0f5c1208aca81030cfc00581e5001e06f403b858512b6071c331801b099e001464180808033103c4af84e7019e281c03d81150031020645c8563081e257c273818d09a61fcc067800100c601ec00cc6cb03d1003e09b800f12b613d400c40759172158c62f806309ae104a031c20712be08cc5278a0700c301ec029401d840e32cc6998c79052e1ffc4858251094e092c3068d450de612f4667801d0291003e002800b002a079400d813709a60c542678c9917ba033c518807b001e103c000895f067e281c273813b02721b3c2b188b907fe063436580530cbe198402d88a51166284c46d8bf3103a1b1c4168a05141e11fc3a289b0801f257c19f840f140e0c545ee8c9d09ce0ffc14f89fd036210741898215081e0cfc18a8beb0ae21ac41e08a3d095a098c49382010d820e9c50283cf0116021416d81f3001d016e0cc87cf0d82307a02cc6c11409014e4af815b10c6210c34486a70d6a281200ec23f054e03fc2d340158016005200dc133032606f2002c4410009005e45f86e709d50016005801d12aa079400b800b12aa133c002801b12be0074047875500b2257437381e5117e04e409d8133026e1d3c48a891b00a6002c4aa805b09fe065400e81331891014e4ad818b03c2117c07c805309f22bea029c1370266255402980a5064a13e42a68302802f071c00b81bc80b7257c00d8903001600740478955099e01644ae88bf02721b9c09d874f1236245400285fd0eaa198c0a780f900ea014c35c80db16ba23a413d848316010166005801d12aa079402c801d001a2554099839680b3071c00b81bc80a725540f28a73130e1a7c40c4045901a197c2b485b2803711040058955003a079402c806312ba002c00e808f12aa04dc09980050fba0f7c02981e500b60014005895500c6257400e808f0dce04ec0d88137026622fc00d8a1306b204e445281e5181613e40418bf10089016e27f87f304462554192805b0512013a02cc1c7002e06f2022c95f0fea1c844fc401b8016255400e81e5012e018c005801d0102257c3fa80050eaa257437381370266006c09d833f12aa01641ef805303ca0c9460580610c0e13e43ea8a7301061e6402280d5079e18741ad814709e210a411089f9022a0df4391810f127a2e7204bc1c7002e06f2047c95503ca02040e3808f0379005e0c9895500a60794192801709f2016c53980a507c5023e4aa801705ed020609b813312aa079417b832509f2070c17e80a514e5018e220806280370cfc1ef81d5020a006a031c00b003a00344aa81e500c6255400e800d03260e5a031c1bd02660e5a02cc95b09ea062c0bf8ac8807f103c26983fe803b110400e402f8dde00bc2e7812f0ac623d445c86ef023900ce377802f8ac623d45dc80628047257462d88c912d6144200ec02f001625540f2800512be1afc00e813f027200fc0e38585031a198c4ad808d1206008c4ae80330eaa1fd43738326806700140058955003a00fc0f2802f027e04e40ca858512b6071c331818d011a008c3f188d912ba257c35f86dd024e0c1c34f8ad28047257c48186bf16e21d5446c86f113910076017895f0d7e00144208cc715ae002c4aa84cf168a0e542348bd318fe1ddc0f28b91059e2c8c17d8b9b18f2353446c801d026e04cc27c8032803b071c2c281bd0cc6256c5af818d1206157c5b48089003a237c046808119de01dc4ae83b3060e049c02c801f0d3e1d6c2768ccf15e20bf425e8a77009212fc01140818102257a046c61d161501de0c98335190613e2019c08d005e002c4aa84cf0276236436986d51a4e04dc0998d4d12be1afc0028841198e2b5c5a2839508d22f4c63f877703ca2e441678b2305f631e40c68a71031606543f98b690112256c54188df120600cc4af818b12b6240c4aa819511b21b4c35f833501621d5402a89c914a60f3c2788a23040100ce4ae83b30af6007c14b87ff00b2333c25e802314ee33bc3e78b49122a246c51080330d8a1ce439d865f00ed023620783fe81031d544e440778f4225ba02cc95d12b621145d3802f11b2257c35f800b12aa2e4400284cf15ae2f4c65e8bc909d21edc1838b5915d101164ae8135117e2ad41958abc8067257445f895f029e23a4289897d061a2a62017cad7001625542678b45072a11a45e98c7f0eee07945c882cf16460bec019803f14e231e45b48089000a257c4208cc711be04e402c83f107ee0acc2c281c70cc606540c6834f07ae04fc69985df005e25741d986dd107222fc46288e9052e01140058955099e) (ReplayFast.packedGroup 6 0x22031c063000e002c091844305a628a409b8133001200fa031c95b00f9011e1d980468097110c01f402192ba1b744af894316020d44073894d006a188430d86a7131e236c469831b0f4e08aa004cb9119662f4c5a2845908ae062c63e8b2308ea2114659842b14e20ecc65d8cc7199e0a4c63c895d1072318c5e9845908ae099c2d188cd0bfe0a1467789bd097e062c5d384431a662d6438e80211656002201cccdd03e90026699890f04a2012c2534007800a002c0038009109e256c0ef818b0072001c4af800b000a0024427895b00261bc40c5803d11b225d409d8133026e018c427895b031604dc099844309f2213c4ad8421127d018e4508af70cfe138c2e988cb088213e44ed4039888206f2004c00b0012256c0ef818b00c600244ad8133026e110419f803880c711040de403983162ac2009c1df088201c431f801b026e13ea004c0090016004c01c8441100500e60098009000a001c4af8097001611040de81bf00b2026c21481f080631bbc580803280270024220806c8013002c0ca8193134a062c0c68097000e257c002801109ce00243fe809f0062073401c83f5107e079c19f830b14460c3c009808701be037420b86150846057c3508a07012a298a018c09f0012025c003800506160cfc4d2818d12be1d5400884e70ffa0a940f8821508520274031852d0062198c3bc8086813f06540c98005000e04dc518833f041213e404ec9a503fe1b0462c842903e1025e2208097067e2b9204dc95f09ce0454580806280db04dc09984f900d9025e1528334811f257c27387fd00b60ebc5ae842911f6137434a86c106f61c6a023cd33198e061c14b89bd097e32ec6678046810f20fc05583dd01be26c2003c00b000e256c22080758316077c0de801b026e134c64c8b4080cf110c58b4007810e257c002800712ea0212003c441000d01960d385390b55016e5de87a880830ffc207401d92be139c3fe860b17561e4402a84910486076c11489648033246c46d89f6800f0a940058315000e076400c840f042a06dc5ee833f00b6064c00e80650f1207341e480e903ce19d200ec019000e0cfc1d58d4d054a033c03d895f0016103c540831517ba06dc10a8cb300122b5463f8b9108ae18fc63e825f17a62c8c25982fb0bfe2e9c0ec8005010e064c5118065008203a400e81c703ce27f4548405b881e0a941ff401d832606344af802f09ce04540f48663003a014c1dc87ea8033002c003895f000a139c04386f1062a00243fe801910061e240e68039031a064c0ca81e300b2288c03086c700b6163c0f4862f0dda000435d829d0436298c13a805504861b3403384d880b7288c4af805903c632c401c81cd11721bc418a87fd18661b1c3ea86c9047a2bf44918055132624bc4d9805a80330a9403a8007010e002400c407587fe103a030c4c90d95016e0bc818100ce22a202cc7fd0a0e126411e40198016064c152819500ca06344af88b90ac618fc0ec800509ce0c543fe840f042a2f7419f829f13fa2a040748019083a003c54b8663158e20fc40483870c1e2e8c49283d30702314402c4007854a257c00284e7010e1bc418a87fd027204ec0918133026e001c09c81370266048c09d82a5000a021c101895f11720a942738315031a06540d887f31446244c49880750d82197c33082a512be139c37887fd081e2f74540879100b61eac3d988b3085e2292003c40f042a06dc5ee833f1502288c5188065008224c402d80e90d8222cc452879111b61eac3d982e1053e00fc20e836f031a06c4548836b000e15944b7866100c1021e22082a5066a103c1ff40718882077c00d818e802b1ff407880f30932165408e823c8013257c002800b03ca002400a884f12b601c4058851f02ba1104047407183ca1104641801b19290056002895f001225d40058015010a256c0388441010d023e005818b003618fc49f813709f1021e31f8b57026e0aac5a0408592be03942af8a6880131104004408183d230ca03bcb01074608c42fd402f8ec61382007c56311720182004c00b03ca001400d80810016079400d8009190613e2004c0050016133c0f2800f005e071c33181bd00ee006c0ec8c83031a257c008833f0de202342e981950fe6000410481e9001210444fe89bf075e1c045118065092e1b0418f832904862a5c2a1874b04e502064ad84f5031618fc5188b8f01862a9c032406392be174c273811503d20022017c00b03ca006c09b84f9005e002c09b8005099e079400d800f00c60cfc040813b08be021c2e781c3039e00442a486f112be1d5427387fd13b6109449f8c5909260454257841d0d8202ec0458b01141e1e941d7830b07321574123807b0e022a3c518825b0616002c0f281c30396117c19f800500f61e3c05b80c3015e0c0c01d825d04c6096451b836906761c0c0a983d30109021e00484f917e1002604685490de2257c3aa84e7022a12bc55687a10f3a022c078855713f626e404388bd07d22eb448d86710011022e5078b96810b06141f6408183621fcc27c895f031a1bc43aa84e70ffa02040ca84cd017e0192040c7010d8213745468653010223ec48084110f3a197c33089b114da2eb43934081811a0044378895f0eaa139c3fe84dd151a194c1d788fb120210443ce8497185e26c4198861b175a13f41f48a9280cb0c2c042402f801e)))) (q (q (ReplayFast.packedGroup 6 0x2adc61e8a7100fd019e1528441081e06540c98c11031a0c2416986dd010e017609d8a31116602441668a4f00f61ecc3d58c510a8e210a010c95f12ba331c63c883918c62f4c5a2845908ae099c2d188cd196617fc0c58c7d164611d41428b591a9a34cc0104035998e31e44ae883918c62f4c5a2845908ae099c2d188cd196617fc0c58c7d164611d41428b591a9a34cc4af802188561c74538805d1352011a004c00712ba1b744af80050ffa002c2218021006a133c09183f50c7e078c4ad84e70012219c39e8539110224ca004c95f004200243aa8443001600d4091863f07ea078c0028803031a256c032842903e100d60338007004201f44ae80090016257c3aa8443000a0cfc04680090faa002401080110d4e257c00380050a922574005818b067e06343aa80350cbe198c27388bf0fba1b7448d891508861ff403b80110d4e062c0ca8193031a15244af84e70eaa1b743fe813b026e28c450b84f900020e8c2078a0709260bbc2b3861280ef24b40e3883f14d601642fd88fb021e160c32684790b3e1a2c03b83a301ea023a046c4ff0cc600d42e7800b12be1d5422184ff0cc600142a488bf123624543fe87d5011a1b7409d8133026e285c27c8bf1013502360de8059047a2c0405d808c80cf256c0c5833f00cd023632988c1112a03e203ec95d0dba251a025c75512ba1f7436e88f50dde1a6416e86c70dda1e0458080f50b210086025802108860cfc572404b92b6062c033833e804300243e78020803b0d3c1eb810f12be139c14f81a908461ea40bb801c8043002c01084cf039a048c004895f000a1ff419f840f009501964af84e70ade102a011cc7f16b230f2010c0090f9e103c19f8023000e002c004844312be00143fe806512ba063436e895f0ffa00844468867081e0cfc4af84e71236245422187d5054a07c44fe8a07083a0454257856f03d21a9c1228423143e19a416d8bf307b21542010c1af0cc6103c19f895d117e06344af84e71236245422186dd0ffa1f0415281f112f2281c257856f0a560084353821b08461c340da86690b061c542e4833301ce15da032c92d0097062c0c6895f09ce110c3ea82a5107e281c53540238016001c4ae819503260024221895f000a04ec4cf81371462134c489840f0416281c010ca4f117e062c0c6895f09ce246c48a87cf061212bc16687b300de1eac03d861d0aba249402986130cd2151c11d826d093d003e45f818d12be139c207820b140e003c52784af0cbe1eac0378bf310e2234c39d8c968013019419f844315ca31e4003895d1072318c0058bd3108a2e4422180230c7e2e9c13485a3119a008419f8193032a00244bd84cf01922b546a68c7f08ae31f4591804a8013002c0ca819318f2001c4ae883918c62f4c4228b910886008c31f8ba704d2168c46681d900420cfc0048cef12be2d1422c845718fa2c8c01f875b13fa01f43ab875903d21d6c5a2800b032a064c0c6833f19de110c4ae86dd18c600143fe8663039e02340a7842b14e2113c6a683d70fc6223c17c89ed18820c141d689bf10122daa03ec92d038e2b540f3839514e2113c6a683d70fc60be44f68305044d019603e895a809733bc4af844f14e22d6461e403f800e2574005818d067e1b7400280350cc620fc1528024806b257c3fe8ab512ba22fc27386dd011a04d4265849309ba187c3cc87a3137e14cc29a8863085223ec48086c111e623b42c186a111a624cc1c785a11025008e010800b19de110c0038139024604cc09b803f18f2257441c8c6317a62d1422c8b9108ae099c2d188cd1a9a257c221818b18fa2c8c2158a71089d00860058443012a001c4ae88b7001223d400584430dba257c00287fd09ce012c010800b031a001c221804b0c7e00244af8005006a073441f802311ea257436e876b0ede25c422a893b0e921cdc39d87390cee2d742f988fb12020a52011c009000e25740058443009618fc0028035039a20fc0c686dd067e0a94012402198ae200c27f81bd187e127433180a300ca0054018802102321da4011409592b6077c0c58585003604dc19f8ab080c7063447a895d0d3222dc36e851515f21dac2d48a9a806b06344af84e712ba1a6445b88f508861b743fe8b450ac614544df833f00661d6c0218d4d112e223c2ba8035188220fc1434033831a23d44df819312be139c37786dd0ffa2ad401986a7075e198c4d8883f098e009404c84f9077201da025c95f000a139c003895d00121a6445b800b08861b743fe8139024604cc09b8d4d168a13e428a804b0087257c4208cc712ba20e463c8b9108b2115c5e9842b0b1a233463182cf16462b445c288df108a23d4699818d031629c44df8ba707660f8400f8235052e10a40218c230f6e0ebc2de85a6801302540058195032630446a6818d196631e4003895d1072318c5e9844300c618fc4ad884517222e9c13485a3119a17fc1528cef0dba257c0028cc7001225ec26781cd07ea2b5441f8c7f08ae31f45918475050a0cfc0128071008e29c45ac8c3c8013001c005844300c618fc004895a812b110c15283ff081d021e152800b0c7e06540c98c111a9a2e445e98b4508b2115c63e8b2300fe10ac538404798f2011a038c4e719b633743c287830f5e1ea43538749092e090a036c00712ba002c0c682a50dba078c012833e801306540c98c111a9a) (q (ReplayFast.packedGroup 6 0x11dc29f8871032e08ec24f896e803b257445f82a5134a06344af800512b6139c36e87fd1a4e0cfc20787ff140e009c2958a6b12fe249439e801c8043257c0ef895b09ce078c4ae87fd00b629ac49286770a721f0c383401d8f861d4200ac00712ba20e463c8c6300162f4c00784cf15aa31fc5c8845704ce168c466887312b621145d38bb516462b445c2895f000a11040918803032a064c0c6878912f61b74663801d056601c446f8021004629c400a806312b5005600a807e804306540c9844119de32cc6088d4d16b230f45388046803b001c005800f0882048c401878903c60634220895d0dba0a94012833e802b0cfc015400f8016003c4ad84410316077c31f801b026e0cfc558400f8882003a008c6dd12860202007c00f054a0102007c00512be0054003895d001206340c589a5001e01f40088b030d4e007421481f0803b257c3aa84e70ffa04541f786130ace283a007c33f000e25740c589a5031a257c00284e7002a22fc36e87fd081e003c001849710ce1cf428a84851246090c10d8707062e1f843ed8bad003a1ba43c580690c260d6c01a401d91a6103c19f818d12be00641528032801f0024003895d117e1b7400a895f00621d8c3b081e903061ba400589a5001e0a7c20e840f067e281c4fe8021198e20e463c8c6317a621145a2845903162e9c14085a3119a2e4422b8c7d16462b445c28cb308ea0a1469381950326063400284e706121f443df81d9142e1e7c2158a71076632ec66782930ffe00dc3f1802913da0c0c11380e905aa0b4410d807908f21d243098567003900de6a683e5006e08c425e86130c3a218201ac10f102100ce4af84e7140e293c25786150cd22fca018c021198e001c4ae883918f2318c0058bd3108a2d1422c818b174e0a042d188cd1722115c63e8b2315a22e146598475050a003c6938015001210ac53883b31976333c14987ff004f002c207833f134a062c0c6895f000a139c3fe82a5140e016c2b7852b01c2071c35386c10c26043c0138d4d07ae059a013c29f006e107425e85cb00d60f4c0134021881e0cfc0c5800712ba06540c989a5031a00144af8015003222fc00486dd027204ec09b8a13146222cc269820b140e00844af8763149e139c4ae83090fa21efc1668a170f3e01ec116823100a6136c309865f0cc218743a48bf30ea22812010ca310272257c27387fd061212bc295805d14fd003e00a800712be001400785490095003e0078563031a00144af80150032001c4ae88bf0dba1ff40058021092e219c39e84850e0e1f0c3f087db047a2eb40e3866306a211342d5402186120a94005800f0ac606540c989a5031a257c00284e7002a001c4ae88bf00121b743fe80310ec61d843e887bf03d2285c3cf818319421b1c40085590ace0d3c3f1810f0a220c0c30f8021031a198c0d7845108c6270410780c508a500860e0892d107e1ea432580208063002c00781d906120a940ca8193134a00c41eb834f0fc627b418182a503e2103c0d083ad06c620240748a4e8063001c002800912ba0054007895f00321b74152800b134a062c0c6895f000a139c3fe81f1085212bc2b7805b00ca1a9c0e386690cc60d4422888f1105a01ec643894b17e5008620885f0801f001c4ae800b002a257c0ca8193134a001400c88bf00121b7409d899f026e284c518833f09a6207440d8a0f0612285c6518a690fc2003a00ac00b08820084220833f002a2b92010c95b03be062c31f801b026e0cfc5584015802a257c0108c79000e257441c8c6300162f4c5a284591722115c13385a3119a11040c58193032a31f4591803100162f4c5a284591722115c0c58c7d1646064c00a800712ba257c63c883918c6099c2d188cd088204e409b8d4d09f210ac538807e806300fc3ad842b14e201fc6088d4c802b00844af800509ce002c220800712ba22fc00486dd0ffa23d43778563002a0084003895d0dba23d419f869900fa257c00284e70016110445f8b450ffa06340c58193032a26fc018800b0326257c00284e708822d143fe8139026e353427c8042806300cc3ad8759008635343f182f9061a01243b98a0901ea13b200ac4ff0cc6272c03381e9037a005436383a3160200c42ac84d506a10086220806d001611041528c79000e257441c8c6317a62d1422c8b9108ae099c2d188cd196617fc4af8cef0012331c0c6818b0326065463e8c111646353423a8b59050a00e40108cc718f2001c4ae883918c6002c5e98b4508b22e4422b82670b46233465985ff031631f45918475050a06540c98c1116b235342208cef0dba257c0028035092e2adc39e8243187a1e0c5388cdd008d00d6003800b172206540c98c11088233bc00480348073349c53e807f010e29c401c8ab7187900e62078d4d06120a9422082d319de1b74663895f027615ec46d803700ba00e2036c33f15c9019e09c813b03a2120c65040218012001c4ae800b032a064c6088b591a9a2f4c5a284591722115c0c58c7d16460634152895f000a139c63c883918c6099c2d188cd088233bc36e806d00ce331c63c895d1072318c5e98b4508b2115c13385a3119a32cc2ff818b18fa2c8c23a828516b2353445f86dd12be1ff42b1802100062adc4338485187a248c46d88d314e2011c1608bf7020628e4316842702d5019e19f840f004a281c3388b7700ce) (ReplayFast.packedGroup 6 0x134c000820b149e007c0f4808b0e9e314412982251409008e09c813b0e9d007e2fb802e80330064207895f0012002c22181cd038a256c481800509ce048c267800718ce1fe440183f5107e063450e87a90ada005437487cd14d227c41dc86a70ff61ae41058a050f5e293a00ec20b0af2007401081e88033002c2218019003e002c0048019031600f4221863f03be006c09b8c27168622fc0ac401f92ba01d200cc00718ce280448a800512be00244ad84e71206157c00c83b9001a29a44ae88ab0c4a15bc45f8a0f074619ec5808309048a10dc1d78485081e0a9400840198032257400f801912ba0c54004895b0abe257c481800718ce2804002813b0266134c0118207046e289464e834b040a2c9400e4023826600644ae8007029500464ae84e70ff228fc2f0875303b6054419787b3002214c2010c95f005e1e4c62a83f30449007611b820700020c544af84e717ba033c1a5807b044a00bc00e8a04803300244ad855f12be240c00284e7000e002c6338a010ff222fc207802112b604ec099899f09a6006409984d3081e110c0038c670012257c00287cf0f822d3402f86c1181228c45418b5a8043007c011800105560d2c1058a0f17ea063401081e303ca1ea400a89f1182e29a43dd82c88043257c4ad84e7120610dc5278c670abe283c45f8a0112362454012876314d21eec0f48647045e01bc02a8020804b293c45f891b122a257c312830900de0b3412281e8804700244ad855f12be240c00284e7000e002c6338a0108861fe43f981bd141630fc0f2856b002a1d8453487bb0f9a08bc293885b0ec61ba40f4885717be1b22010c4db140a219442b885b114d00564af895b09ce1fe400a401f881e00244ad855f12be240c00284e7000e319c5008315042a007c00082ab069608dc5ee8bf5044a06343c98a05086e07a400e401f881e257c002895b09ce110c003800b18ce1fe400487f3029606f461f834d03ca2fd41548014803b022c34440159156283c00a4019881e22fc4af800912b6240c00284e7000e002c633891b122a0c540a5821517ba0d2c11b822517ea28140c6843700dd00564af895b1206160450e400988820022008c6690ce225ba007c8bf01f224542b9400980120a941ff840e8013001c0c98011003e002c00881cd099e002400a895d00321f744af8755000e065400786e7000a062c4ad84e7031a1fe429d8789107e2dbc489804f0436007402d82c5140d007e29d84f8803b1a8c29c80a9020e12d2008c009002a0064005818b12b600142a4895f000e003c2738011067e0fdc1bf895d032622fc3ee86e70316256c0c683df08f613e415e802d077200ec5e089330e0a0f342a1868b11d20e8c3318567107e065a008c005001206340c5895b002a25743738019117e0cfc4ae87dd12be1d543fc8010803300640b0800680330a940058195000e064c00e8253002a257400788bf081e0cfc00486e712be00140c5895b09ce06341ef8a8101c61fcc1dc8051057e00640b4803b0ec61d8453481e90aae23dc2d886630b8a071c3d486a705b20adc502401d854a001c00e805106821fca00ec00b0316256c207895f150200544ae8007001e22fc00284e7001200643b1876103d200740f18a1d0ec21d8c37388750f9e1f443df83b907ca08c4651401d88f621d40e3866311ed00660c5895b081e257c540801512ba001c45f80090dce0014273818d0ff20f7c00e80090316256c207895f150200142b78007001e139c0c683df03ca2e54087861306121a9c0018018803b00740f1805b000612143518019131228fa00ec0090316256c207895f150200142b78007001e139c0c683df172a043c30986a700060c2400cc95f067e103c5038c1f095e1b04145835b009900560c98195024a001a008c40f140e12bc24987790eea1dec5368968801f065451881370326001c23d84f912c10026633800792be0014003895d001225d400a800b0882257c0028009001e04e431f895b01ca0acc169825504ae2f7a007c00712ba22fc005800512be002422086dd0ffa26d439d873711b21afc007895b09ce213c07289030e920acc3c88309081e00440c683fe802b0014005808512b6062c01e800e8023256c48184e70ffa25740ab8937086e00444ad890309ce1ff40ab8937086e19a433886b70b92086419b89b0802319a433886b70d121d3c2e4821905aa19844d8821b10c60d4c2cd400f917e110446c81df031618fc551801b026e2d0c50d40098016003c0918009087e06b43af4009802a257c008800712ba002c374833f081e100c210895b001e001427384290ec21d8c0e6812300121b741fa883f00b22874534823107c90046005800f02460074003895d0016003c00a83f503be133c4ad800512be006427381e30dba1ff40c689a5002207c42148423012624940108621092e22c40a6401d8882200a008c00b000e2574007801500120fd40ef895b12f6133c56a802314e231e4631884518fe1ddc62384a315a20ecc00f8cb31976331c667829310722f4c5d382810b4623340448285054a0014184800b134a0fd40ef895f00b2079c0f1812303b20734267801d00220f5c1a781ad033e27b418183b102aa12b4075869a8023257445f818d12be256c00c84e7039a1b743fe80110a061314030824512a21fc44f8852f14d600ec37087e111f6))) (q (q (ReplayFast.packedGroup 4 0x257400a80130ff227e43608755001218940038239024604ec0c5803d001a2a740458525079e015c00c83cb04220e9c0398ab3146100960d281a280472a74045402187aa05f41d0401f92ba08e418583cf09a2317413880fb042100765188ab2803315743a785b3122a246c2dd8044802f257c3aa86bf169900560088009000a213c4ad400f801600540ef818b088206f4091800b0012004400a81df031600f409d8019002e22fc37380231236257c3aa8137026613e422f8afb001e1b1200ccc67000d0056004895b0022213c0024011888200544ae800b00ea004200ac00b0022062c0ef8019000e319c00486e7117e008c22081bc80231104005800700222574006800912b6157c6338005081e007400f81bd187e079400a86e919322d2a00fc40f000e003409984d302960d2c1fd401d842a256c2af895f1206139c633818d032606543f9843709a615e4000801d00422a72008c4410016002400c800718ce1b9c45f802312b6157c4af8005081e00440de8c3f03ca00543b187610dd229a40f485eb135625ca008c40f117e001c63386e70012256c2af895f120600142738019031a10dc00f83b9001a29a445583090ade12bc5078a850cf60a943cf8245075e1f842428010803f06540c9840f117e319c373855f12be240c2738a830fe6) (ReplayFast.packedGroup 3 0x28c400e8a83041209e42028c608007001400380090022003c4ae80150016062c00981df037a048c11c800d003613e422f84ff039e0c2c1818323002e04ec4af87550ff2000c292808309c6008c07889fb0796084400c80730f1e31740538101004a09c200cc00b002a062c0ef81bd0796003c4ae830b000e08e4006801b09f20c0c518801d04122efa001c007001e257418582390016003400a81df003613e4181831d0646062c27f81cf037a048c22f81d7027600444af80130eaa001400487f913f21b0400e83bf00e600642ab801f0a4a000c0ad83cb04220e9c49f841b083e00844b64019802200144af800b001e)) (q (ReplayFast.packedGroup 2 0x2c00a818b03be006c008895f001e25740098755000a00243fc8007001a0c2c11c84f903ae13fc18181cf0646005c57d80030002154c564808300e61e3c0538271083e0a3426881a50339000e0018007001e257418582390016003400a81df003613e4181831d0646062c0de845f03ae04ec2ae801f00e6) (ReplayFast.packedGroup 0 0x12b2254c4ab89630882))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40800000080000000600010000000000000a0086000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40800000080000000600010000000000000a0086000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40800000080000000600010000000000000a0086000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 86, 91, 101, 103, 156, 173, 174, 207, 235, 242] 0x40800000080000000600010000000000000a0086000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
