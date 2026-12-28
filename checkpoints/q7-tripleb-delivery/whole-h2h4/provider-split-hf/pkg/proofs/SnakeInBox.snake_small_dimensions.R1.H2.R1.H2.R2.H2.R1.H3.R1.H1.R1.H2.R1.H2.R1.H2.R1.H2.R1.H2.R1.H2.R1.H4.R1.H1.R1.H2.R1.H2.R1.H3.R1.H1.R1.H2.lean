import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x176ee65ca)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1be17c2781f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d639471863)) (.fork (leaf 0x10f18d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10416f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722c454889) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19631c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x2b9)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18624c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1558fa)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224447889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc31833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21c434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f43a83d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1a433847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a473869)) (.fork (leaf 0x13225c4a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1de2bc5388f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda1341680d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1538f6)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e639c718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2b45582b) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422744a88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110a1f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc34867) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2c45782f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43282d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2b452825) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14620c11803)) (.fork (leaf 0x1722d452895) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15787e)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xca18c22825) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ca31452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043f879) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x5602c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b875) (leaf 0x129822))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744888d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xda19416825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1528f4)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842e851) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x15e2444780f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437869) (leaf 0x123816))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x11519b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1622bc54831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x63e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a25449815) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2c4578a7) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19224444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(finish h)⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15687c)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1c61cc33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da394628a5)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec558a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1111c5)) (.fork (leaf 0x1d21a432849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1422744c821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x85)) (.fork (leaf 0x16e2d459833) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644a889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c63897)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1141df)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba1540e815)) (.fork (leaf 0x17e2e45b897) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xd619431843) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x11318f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x124818))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3746d89b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1a433847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d636c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1131a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15623c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18ff1862e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea1a432845) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14e29451883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x6704e)) (.fork (leaf 0x1762dc59893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x18e31461883)) (.fork (leaf 0x1ce19c23827) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b62744d893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1776e75cc)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x11518d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x108a0f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x2bd)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2d459895) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1857032aa)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c31843) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239452865)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10e1c5)) (.fork (leaf 0xf21a432829) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2d459893) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722644b889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc33837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x10d1df)) (.fork (leaf 0x13a2444688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e6f52a6)) (leaf 0x1822e45a839)) (.fork (leaf 0xce19431823) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e234466851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ba2744a81d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1161fb)) (.fork (leaf 0x1622b454831) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45683d)) (.fork (leaf 0xde1a433827) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d432855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2c45782f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10f1ed)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x19623445883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18bf102ae)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239c718c7)) (.fork (leaf 0x13625c49883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61b43582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x20220438861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x5a034)) (.fork (leaf 0x1e62d459893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1101e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a3144684d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2dc4b837) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17aeee2a4)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d639c71863)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233464851)) (.fork (leaf 0x1021c437831) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19a324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63bc758cb)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c457891) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2c45788f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23746a89d)) (.fork (leaf 0x19226444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11620c05803)) (.fork (leaf 0x17a2e45a895) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1887092ac)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xda19431845) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1da39452865)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ae324638c3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x102159) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10a177) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e4748b9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1161ef)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x181efc2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619431843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da39471865)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762bc558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x104a07) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622b448831) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1dc39867) (leaf 0x128820))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x10d1cb)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15626c45883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d434865) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10e1f5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c629451883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x73066)) (.fork (leaf 0x1e62dc598a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1822c4578ad) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x122894))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d6394718c3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x105603262))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1776e72a2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x10aa13) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x11218d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10716f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22c454889) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc56831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2bb)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d232462889)) (.fork (leaf 0xe21b435865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x18628c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x184f022aa)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xd619c31843) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239462865)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21a432849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021f43685d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1a433827) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422644b889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x112a23)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x130830))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17def42a6)) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e234466891)) (.fork (leaf 0xee1d439833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1141fb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a815) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d432855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2c45788f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0x1da1c43682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10e1ed)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1578fe)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19431825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625449883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844e821) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043c861) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x5702e)) (.fork (leaf 0x16a2cc51833) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023045c8b1)) (.fork (leaf 0xee19c23827) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1b22e44c889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3346284d)) (.fork (leaf 0xde19c2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x15229c52889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc53897) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a6ed2a4)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842e821) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d639c718a3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c437851) (leaf 0x123896))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1822c457891) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc5382f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15226444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1568fc)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac31823) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da39462865)) (.fork (leaf 0x16228448889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635469893)) (.fork (leaf 0x1e61ec39853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1181c5)) (.fork (leaf 0x1d21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x118a2f)) (.fork (leaf 0xee1bc33847) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x1722644a889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x108177) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x116a2b)) (.fork (leaf 0x19a2744688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1816fb2a8)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431823) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1131e3)) (.fork (leaf 0x11518f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14a19414825) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0x124898))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d62b45588b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x102a03) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c456891) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee1a433827) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3646b897)) (.fork (leaf 0xf21dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1da1b43284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1171a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x19623c45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x19222424809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 50, 82] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2b3)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xea1a432825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12689c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15629451883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x6a054)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19631461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x152874)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842e859) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63b47586b)) (.fork (leaf 0x11419b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2bf)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622bc5388f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b435865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x185703604)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3b472865)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39833) (leaf 0x12581a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10f1c5)) (.fork (leaf 0x1d21e434865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c22844e899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22644b889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1101df)) (.fork (leaf 0x19a2444688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x154878)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e63ac71863)) (.fork (leaf 0x11018f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233448851)) (.fork (leaf 0xf61d439853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17a2744681d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822c456891) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1161ed)) (.fork (leaf 0x1111a5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1a432845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a626c49883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45288d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc35863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1101a1) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x20220438841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x6604c)) (.fork (leaf 0x1762dc598a3) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1762744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x153876)) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c32863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e639c718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c234466891)) (.fork (leaf 0x1021c436831) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0xd219c32829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3583b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10f1fb)) (.fork (leaf 0x1622bc48831) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2fc588af) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21b43284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0x1922a444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12620c09803)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x188f0a2ac)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1b432863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea39462865)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe618c29833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1121ab) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0x104169) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227448821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f636c6985b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x109159) (leaf 0x4e01c)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722844c889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10c177) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac2782f) (leaf 0x121892))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4778ed)) (.fork (leaf 0x16e2bc53827) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x15a2744888d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc53837) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15587a)) (leaf 0x1f22e45a839)) (.fork (leaf 0xe619431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021f43d83d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc778df)) (.fork (leaf 0x1e22c456831) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c23827) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba334658c5)) (.fork (leaf 0x10a16d) (leaf 0x120810))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19626c45883) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x2b7)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14624c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x79072)) (.fork (leaf 0x1e62dc59893) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622bc56891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcf619e8bb8871b0fe45dc438b912223f21c4cbaf138e19fc34d42d785ba0b5c10943878caa2eea033c445089a019c2468218870b2d543fb4383826e11ea1c0cbb30dd21db21bfc2270d8a1c5435f437d844e082c37586be86f722cc4b6424f849e3024125437992ea31944b941fb83ba07ec3b74377839a2eca1baca0f1422085a1b9c69f175d0dc62b0853686df277c4f08bca86bf25ec1af4367937e26e45e5436586d20dac1094363977a2d144588a6314910d860dd894d06bf25fc10d435d8d462eba1abcbb30eee31343b843538ac2158c3fe434d8caa19445d780c70677037c0708218865f2cdc593853e864f246c48f821683772eec4a481bb12990c5e1a1834904310c2681c9048851f0a3c74b4307851e3a52181c28f1d250c061478e9085ef0a3c747423d847a36a217ac23d1b4d0b9e11e8da485c308f46d142d3847a368212dc25b1b350b4612d8d98859f096c6cb42cd84b63652165c25b1b25097e12f8d7c8593097c6bd42c784be35e2162c25f1aed0b0e12f8d748583002c6b64287850e348a15ec2871a410ac61438d1e855b0a1c68e425d84ba340a133c26719e50aae1338cf084d309a4672425584d2338a11fccd5047e095466342a7847e330a152cba911450a865d486d4853b2eb43084299975217f214bcbab0579024e5d58092852b1b8c3ba42919d5222d4755428f9d160004746428d900a201c404880b0436243c4898bca851707245d942899772013c19e804301a909ee5708bb300b22ee2132ca13142a085a12fcd71044e35ca12dcd8f1b2204e63778bb302721bc45de42459afe2fcc6c041699b5636b40b4423d9b3a08b46cf42399abe357469c8bef1a75002e0058d4f1ab5002e144828b050e34941428d1704f6341c1338cf904ca08f4122825b04be08e40059047208a3222005c00b192d08e611c8ca484bf097c657425b84b632f2122c245199908f611e8cdc84cb0994675428b9a4e34da144c287050a09746a58d4d1a7234ec6938d331a4634546818cfb17d633f211fc23f19620874659423f847e32d2143cd190452346a142c25d04f6341212ec285050e097412a823f19ae33646688cc5198e330465a80cb19650a1e1348ce6850b099c67a427b84f609a41328ce884f7099c67b426999be000c670426799da087c6774265847a097466d423d848a08f4665424584b6091465d425b84be096c656425f84be09948229043190d09960058c9484bf08e4651425d847a0954664423d848a08f465c424584b60914655425b84b609748219041190909760058c9284b708e46504255847a08fc65b423d848a08f46544245848a0954820903f190509560058c90848b08e464f423f847a329c11f8245207a40ec63f42458016323211fc239193508f611e823f207e40f4640423f8016323a11ecc9d04732eac64c400b974e322a004c009186a002a11ac0091866002a119c0091862002a118c009185e002a117c009184e002a003c009181e002a002c00517b6001a116c00517b2001a114c00517ae001a001c00517aa001a000c00117a6000a113c00117a2000a10fc001179e000a10ec001179a000a10dcbad17522f1a10ccbab174e2f1210bcba9175a2f0a109cba717562f02108cba3001508365cc800a83db2e5c00541eb95f2002a0f4caf70015079e579800a83cb2bc400541e3918e001a0f0c8c5000d070646180068377230400341b7917e001a0dac8bd000d06c645c80068347221c00141a1910a000a0cec8810005066e43f8002832b21ec001419390ea002a0c6c87300150626438800a82fb21b4005417b8e0a001a0bcc703000d05de380800682eb1bfc003416f8dfa001a0a9c6f9000d054637b8006829f1bd4003414d8de6001a0a5c6bd0005052635d8002828f1ae400141458ce6001a0a1c671000d05063378006827f19b4003413d8cce001a09dc665000d049e33180068247198400341218c72000a08fc6350005046e3178006821f18b4003410d8c56001a085c629000d04263138006820f189400341058c46001a081c621000d040630f800681ff187400340fb8bc2000a07bc5df000503be2ee800281db176c00140e98bae000a06ec5d50005032e2e880028193001c2e78004817b001c2e680048177001c2e580048173001c2e48004816f001c2e38004816b001c2e280048167000c2e18000815f000c2e080008157000c2df80008153000c2de8000814f000c2dd8000814b000c2dc8000814700242da800a814300242d9800a813f16b4004409d8b52002204dc5a7001102662bc8008812b15cc004408d8ae20022044c50b0011021e2848008810b141c004408388160022040c409001101fe202800880f30b4400240778592001203ac2c7000901ce161800480e30b04002406f851e0022036c28b001101ae144800880d30a1c0044067829e0012032c1470009018e084800080c30294002405f8142001202ec09f0009012e04e8004809301dc000404780ea0002022c0710001010e03580048083019c002403f80ca001201dc063000900b60308004804f01740024025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x18c63b88bb28c5f1ddc5d9462d8a7e2efa29bc537177d18ae2a08bbe88f711ec5de46298fba2ed2313c7db176918963f08bb48c471dcc5d946218eea2eca30fc001111518761188afa8c3729245de461994a22ef2309ca4b177908ce1198b6e8c230014464460f948e2ef22d2ca4f177908d611a85a48187030c5d7460d8d362eba305c699175d17fe34e8bae8bfb08a433a45fb929e2eea2fbc94b17750a6e000829a8bc725345dd45e1845e27c22efc905176d17764818bb68bb7089c088440d845e10322ecc21f00f5031e0638bae817f02fc5d740c181822eba062c0c5175d0c361868bb68baf087401441cf839e2eca185c30b176d0b5600282d4890b12145de448389062ef2240c4811779175611885108397072c5d945d3844e1afa149c00705250cde19b8bb8862b0c545db431386262eda2e8c30f176d173e47d8bb68b9b23f45db45cb846a2e6a2e4c901176d0cfe19f8bb8866b0cd45dc45c7962a2efa004c009174917165888bbe8b871f645da45c196362efa2dfcb17177d16f65898bbe8a7314e45df45bb843e18ea2d7c0090b5d126608e814d028e0a82163c49309322f22158c2270f661b9c35f4269858e0ac46b382391ad2353c6a98d3f1a4e09a2158cd4f056116e613a825088133d3c2048f5085d70bac17982128b6f2ebc422865106e516d61f189bd0789074e5d9812b03ae074a2d9cde30f0637922c4c0090b1216ba14acbb30ef60a522d8c043043116b657085ab955a319c55245258a4a334a158c2b11aad102e205900c8b53102c805450d8a1a33fa283c5071a19169e16c8bb88b472eec44e89d5129116865da864f0b39167e47f8bb68b3b2ed440487dc8b0b3f9c7f4858509ea2ef22cdc4f109ca2f222cbcbbb07ba0f8c5db889d12a116167f38ae31fd1160e77e834b1dfd160671a880d1c6d15f65da88070d921f822bdcbb5100e1f840a687fe8af33d3c4c08f508aef1e3c0fc821b0aeb001410c45739ce209fc73745719c8638d46058e3686230c445db456f976e0c545ef83108acf164412841d183a22eca2b1c3c718360f022adc97d12f22f2a2aac91d12420dc61b88bbe8aa70aa424684488aa32ebc0638bdf01850576277815d0981153e46985ed11f915365c685fe8a97095c124454784ae092429ec209040e084a296cbb30dda10ca294cbb7020e043c47d45278e521cac10b447f88fe2ef2160c21d0bc50a16392871f042d097e5da87e118921f7212ec6c70fb1096e37288070ff509164938923042d08f677e835b1dfd002e1228527047a096c1338d8d04be002c693825d1a5e0b0411c8d4280170b0411c82851a8e35640058d6e8a4f05a46db42459b96372429382451b75149e1338d8905a20bd4164c1691b69099e16485270562356413382851a91149e6b582b11a9e355a158c2671a8a349c134c23f1a55099e11f825d1a6108fe15885270a52099c1348525047d14a62868d008a4f141c6874525999e016c66845219cfa001c73f45199d6e001475c451797723b141788ec687fb3e0c1fe8f848a1f3f7421a8fde8817102c804854f200d102e2058bbe857b40a411a902a850f40c40049032850b097469a82870a0e0a14689425d857a143c286825c8a1f141c688450d99f62ed467e838685232ee47558ea905220aec5de450b8dda21843ff45099766076c02683768a0f342432f8d0a8a0335746af81cd8d5e1aa410d41c98bd21a6a032cbb3039201940e644fd8452086223bcbbf124a11da27bc9d113962f2a26fc54f15fa150226ec00105be0a8c14d44db8fbe2ed2250cfc309423f121c0c381042d131e5da8b270fb512ce5d98771094e046c10d44af928e2eea256c7d71769129e5d98433029e1dc2252ce351c6e207c5da449d977e2c446368b18892f14f45df4487977e2d445038b1088fb27f44ff821688f30fe41e24477964627d458d44738d422eba237c48d091e0862235c90d122e086a22fcbbb129a318c4a7445384920944606883c887f25245dd443d9f86296c7e244378f162f2a21ac4db158a2eda219c76d176510c62478119089110be247811908950a965db8bbb0376252415782a4885b09e40ac824e80b7016c5dc44238d621acc5e5441b8c8a1a6a205d00720122ca45dd4409931e262410d43ef919a284c553402394ba298c5e54019807e008c00c83ef01b1101e5058a09042d0ce619c8bb8880b37a46ff43f59122253a1f7c3f917710fb64a88bba87d7129c5e443e99766074c5fb837687cf3fc41188ff287cb301412443d99f863f145348a6b04350ef614080da8127086c44b8950808321a406a402597da035200cc3bd007e008c06a8bed0cbe0ef4020801b003200940118011001a024a1ebcf211e6d0afe7c7822f1f21025e80983d68127025c049429784f2035204bc297012e141415f43ad875a40721ebc3ad20350f5646788fc879f29345de420b84162ed44038800877f1eac35f43bd87f22ee21d0cb5b07410ee65558c7d15510ed67e184911f890eb680b823320310ea661283c8874f13a45de43a586ea2c421d1cb5307431bb43fb4399926a0e621cfc14504350e763df87bd042d0e6e1008246873324cc10b41d383a62eca0a0c14102de086a14bc33d071e0a5c1cbc8b517790e564e98bba87272ebc424838886c30d845dd439192761efc33c863a871f2ee419e8c170671) (ReplayFast.packedGroup 6 0x1cfc621820a8ec7202410d44df976e1d8c3ad84de8ec72efc12b842c8ec30bbc174853c89bf2efc36d8bb309be14dc5b085390e1a024c39f82750e8d1d76561870f15c22aa23adc3c7183a0f0a3abc8050ab51d5670a8e288be72edc2f9875395861d462cf8c610b911d3e32385ba8e9b1b242e144df84022eec26f873f01260d7c62085fb112e086c3a5c8090cb61ff226fcb611886137c10580928e172ebc5db85f10b3e1c2c0878c3d08e51d2632185ba8e8f091c5fe824c8e870b5410c47418bce0b0239fc6e1100e1ffa39ec17b02a61ffa39dcbb71576227439cc5cd0216177a049cbbb06c20d7c32780928e670d7c10d88970bf51cc6265815c8e432eec44e8b35087d1c7627184c08e372ebc4e985f50e2f2ebc32888510c191c56393854a84171b8410547139776086c1af864f0bf51c4613a80d28e1b2cdc5dd470b821e042c2ff45a397762cd42d14709976e133401b830c8e0f1b943ff46f184021bc2382c1a717e206b2381c5eb05811c06390871d042d10560b182128827105420982128853285c5df8429141a2ef22e8c5d118260c4a37fcbbb113a1b6237ec6cd0c4d05165dd864f0c5205142f146fb94ae296410d46f98056056c2eb46f7823206aa098c1310bb51bd6213842504251bce0eb81db04311bc6139825702b20942377c03503b606a236dc9d51775068e0ce81a30c1d0abe157889f176d1b665dd89bd087d0d2e486834b176d0c0e7cf8f7b06050b3e1678f448daf3cac7a246d59e563cfa369cf031e3119961488eec8cc73b6477645219db23bca28bc5210a2d198671d8e4e8caf38ec72a465385a63892324ce111c4919067088e2a85970b2c6ff40298052376231fcdbf1bb115ce0148dd28a3336fc6e942f785ee19947ab42f7859e198c7a042cf859e198479642cf855a195c78d42ad855a15cc78242ad85221464777429185220ab416782f71d410a461488eda855b18f415686531ccd18f631e86491ca118f631d86411c7918ee169863f1c4d0b4e169863d1c250b4e165863b1c010b2e0b482d31bd505a601482cb1ba900a616181691b810036007800d043a015416b80288aef1e240f88576877f1c744fc82270dd21b1c1df460593d6181235bcaeb0db119be5b188a88c2f2d8c36b450f972229d2282cb910d6d140e5c8861688172e344524403971a2b4a1d7c403075d0c262828502847f08fc33742a7847e354c153850f1ac90b0e11f82c3061235521f3c3e708151496292840a8cd30f9c33446d18a4a19a2365cfc11f9d1b067df8fce8d7f3f047e646bd9f7e3f3235dcfa51f651ae67d28fb08d573dcc1fe46a79e9a3d8a351cf4b1ec51a867a68f608d3f3d2c7b0469d9e423ce234dcf231e6d1a6677c8f0e8d1f3bec787468d9df63c42345c3011dc90a3e72d828e8d13397414746879c66391a342ce311c8d19d67198e488ce7382470f42ab855637da338c2ab1be9002e6fa800b1bbd19be6a982c2847f19bc11f8d2c8cdf34a46a04287a0420a1a336d01f050d0bd6810902485a3407c812426784ce3772164c2671bb50aae133800b1bc109a61558dc284cf19b416482f505a209a41338d8a8cdb0aac6e3466b85563712143d023050d0eb680a83ac881740142054669a006102a2d4d0010b51199e7ff85a887cf3f6c1f345259fb20f9a286cfd50a49141e7e9850c87fb3e0428343079efe0c1a15fcf7d057e0ff47c442bf857e3e52332cf3d0cc73ca4330cf170caf3c042b9ceeb0a330a4476b43019d4e0c02173cea505cd0b8675182e08a2f3a7c167429185ee145c28c8e9d05223ab228cc5191d75145e28b8ec8851f39b414742cd9cd60b32162ce690589148673282ac85ef194c17b85211cc615cc73945218a423a02329ce4d0c9338e4320ce230c7f383c31ecdfd0c77379c169cdd1059705a46de42c39ac60a9a0b4c50f02d20b4c1658d831ac20b0a0b4c1691b5d143e6a883099a5234f212accc104a90af665f8254850f0c2414382bd205d0a1e143903686130c2428782bd2059143e143903487cf0f9c7f7850f1fc90f9e1f38ff88a4b14947f6850f1fc514961f38ff68a1b14347f5850f1fc114361f38ff48a0f141c1fe8f8c8a0f0afc7cc4307860e0ff47c54307857e3e5a181c30307fa3e1a181c2bf1f250c06180830305223ad2181c5191d850c0628b8ed085cf0b9c18082911d650c0628c8ec085cf145c76742e185c20b9c1488eb085cf146475f42e18a2e3b32167c2cf05c20a4475742e18a323af2167c5171d950a3e14782cf0ae639ea167c5211d110b3618382cd0ae639e2166c5211d0d0b1618182c50ae639da162c5211d090ab618082ad0ae639d2156c5211d050aae15582e704d2361c16742ab82d236ca153c2a705c20b341628d84854f05a46d84255855a141c28682ab04aa0a9c29246399ef20f7c7bb440188022ee2187c03f176e038402180f1175e0c3c1ef869e886f25f44bc843706bd18de46788d5071a0f02288c1670a95124e10f86410c7504461138415022e044203dc21f012201ea20dc22702da04cc0884391975e19dc20d434f843e0e42105c201041508c6272823109260d3c2884635975e1a7461f835c8c6709245ff824c8a7f2ed43f08c410fbd01e603b807908910556116848f025a075c08c81548a772efc29f8c250a7515065df8541181214ea012c02501b1))) (q (q (ReplayFast.packedGroup 6 0x5842a5488f96a61bb43ff434792fe049c4b94345868a0d1c5e4488d9dd22ee47858f0d1117160c77888899da63b72443cf071e12160c769866291030eb43338097110122163fc8c590fed1ea63d48bb48ce32aec55742ab8b0a19c41558dcd086d0aae16482aa8f7b3e6c2148f9c8b0b35fc6c0811c857b16145dc42558f7a09542698baf0bf20af23decbb7057a00f412a47698ed22eea31cc6390f7a2eda441c81f175d220681382868e671ccc5dd45ed82ca21b22a7cbb70bda153c0db859e90ff059c43ec4e9098121ee235838e90f316cc6dd487782ca218a43acee91de11bde0eb86f690e72d4c5038b1c90e3357c0738d5c836b06d42d2486f842e1b1c1428bb5042e11f4158479b97761e6c5db47778eee2eca26fcbb30c121bb426f828486ff085c20386eb06fd1f5e5db89bd0fad21b602a886290d72e044fd8b1c90d307840d8897690c700ac2eb4855977e2d543cf45ff987a17fa427cbbb055e212e328843e908f30fc1f644eb89d613020d2cbb70bba177c2fc843503491bf65da88070df9136e5da88070d9a136a421cbb7158a167a420c59f036e173241ac5f90bae0592411c859049605620b7c5c302de18a23a6cbb510a21d32410c2b70535207e4ec8bba903b00bc2eb410b821e042c30541b5836a183a2a1c5450a85204612b816704951c1e38385de8feb0d4410c477b8ef6086a3eec46f08911ece7de86cb0ed61e767e48fcb076a3ed47dc4781911e187a153cfb91f8d08fe7978f431eb108e611f8239054d002e005875b1771134e15e803904a9122678384839dba3bc221bcde303be37920ffc4370c61002e12b800b03fe09d4126432997661b8c2d281790c4101f65de847f182e120a031cfa91f71002e5dd848900162c9c5da400b97721ecc0ff848910222ecc12b824916aa1e7c78a8f3b07f20f040058adb15ca2b845de84f500c614541948459056a0aec5da83dd17762edc36d873b0fea01f432f87fd12e220142ad8abf0e720abc5f8844c80fb000c1ee8bb70db62eec0b087d50bb201f41c38219087e04643ee432987a60f844088b550f3e2ef42ab8257049a0ca432f838502721f64240432997661c5412b824d013a2ef41fc824907c20f4c3ec84d280c712241e983e117721ecc0ff881117663c5479d83f900162b845de84f50782092412680630cbe0e1409c87d90905018e5de83d307c21e0419480630fb2120a304c79d1765134e5d983dd176e1b6c1f083d3090204e4031811b0c120c74317826f02121e3c5e4859f09a6175240dc2d10cd9018e03187d501b202b42ec4781977a1f64242400b97661c5440c8bbd07ba2eec5d987150efa17cc12b8e5f1bf62edc36d873b0f0236ec71083c10af22d548088fa70b0a3edc1da83dd1da62eec3b48e4b1766204c6e682c91be238141348dd71bda380c70d800b0ce638b433a828f0d161df477f82ed1fa22edc3de8f251f363d945da8e0b0b0238547218e291cae38fc1668e5305ce0b1477082e10d1e3b741eb8ef70d3e3c2c3558f1f0d723ccc35e8f471eba3dbc1838fa31f5a3eec7e4850d0a4a0eb4168866d012e16a42838fc71f723ea47d082bf1ed63d647a18f2f1e3a3c1c7748ef090332ecc29686ed0205204e6f1878f1bc9204631982568f6712240ff82570c662ed45d983dd176e1ecc5aa873e901f383470a417797661b84310817710011fd62258447086a1f5a3f7cbb30dc21ffc0bb86208fd300ac38247e58276086a09ec13d10011f6e50987da8fc302b406c413d827a048c2f147df8ffa05443fb47dd855e111a3edc8910c3d1f66137827d091507fe5dc8489177607fc5938bb48faf0abc39c47d585de0ba410941ff96aa1e7c3b083f9078107f60fe81ff04251f26137824a8f8b378c3c48de48f832ef47db83b50d7a3eec7e4876a8f7b3ddc36d8f788ed33a641578e9a8917122c3b447b38db6024a3cfc5bf18fa171a3cec6ed15c214b4081c1030c411e4e40287928f37225c2ef81e107d91c1e61d85dc841b201c3834189831208345e54799870e194405f4797843a14f23cac27901a51e4e4058bca8f233d1c7ae411b82360414317478380fa17623c0cd81023a35fa3bec0b9016a0414259477584f205cc123476f80ae1be215cc2b905351d0e1ee83c305ca0b7c29e439b84ea0e6a32ac0871791122624483dd0eb62ee2244c4891769137e32e87f689132edc26f876f0a721c345dc875b0db60f4c1f08bbb0e8610041e082ef05d2122432f895b04ae178c12486550bb2084c0b044898a6e2d8429c870d17761cec3be8bb3011a095c2a58747013a09d413787f7179204e437684d1177a166c2448481056a0c642ea818102fe07bc1a6878108911d0e5dc875b17760f841e98bb70db61dbc29b8539011a2d8426f80030e761dd412b86330492093429b809d17661c9c32f875b17760f841e986db0a721c34046816502c20fe413783c117920ba410985d9015a0e1c03e80d9087e178c02d831d06520abc4c0878309a2122421887428f071ddc5de4781855e10fa3bec63304ad1dde570852c8eeb25b43ba8bb30e8e027413a826f0fee2f2409c86ed177a0aec2cd848909011dd631982568ee73eb43b8cfbb1f911dbe5df8bb90ec20fe41e0476d87f20f023b5c6d10a1a0eb433382d1012e19b23b4c48917911d9e12b842c89bf137c5dc47658402) (ReplayFast.packedGroup 6 0x27965e5880b165a18a24f1caaf18a62a924eec53d129e176a4edcf331f923d1c7dd89d99eba262447f49cf9b7618fc6f68def086e373428c49c984ae0f961f2824a938b178c45289c387be2eda262c4c50e390e7e5a987a7041a1d8c3ff40af800202bc29e839f177d26ee5d98285086526e65de86ed15c2183a343c2c10e061a1a4bbc27b0515226e44d84d292af0d7c10d88b112ed22fe1ed8bc88b7b24942de4687807a2eda2decb230b7919d634386751c6a38dc7168c0b1c4116f65df85bd18be170235dc957177d0ff61fe86ba85c30ff445f42c5858a0b82164c2c91be122e61338df28d7722e435d430191723eba15fc2bf1eaa3db2173c2e70ed20c0477348bd85ce3b8a45dc2e71dc10afe15f88ba90b33dc445e44fb89ea2ef457084fb176513d627a8bb884c72ed442c8263175d252e604894a930711f44c14975802a25d2425c0ab10950ca61948bbc8ecb1ea43b24145828a2ed24c6c9d313192446057891092ab25545da48ef923a23ba411c8451045269e422885902ca092a3edc8cd0fb51d0e60487428e2b1c8c38a46f18b221bc21bfc0b306fd24fe029893e90eb12ac43a48a5914a2eea3a8c751176d17462e88bb68c7f19ac31f434f8c8a19741a749a3811e035a2b8c7a50ae1268613f82751109266646c88d7042d104e48c8429129e104c5df8bbd17022c9c4cbcb510b8121be561884089ab21bc5da44cf89aa133c5e44995841221545da499396aa16fa4c8c0891791263e3d785bc931b194444e8b3512a5262e5a88bbc93133dbc45e49878852281c29c417182e2261602b85d69307085c14286e70f4625c24bac6f5104121565df891d164e1e9c42a4959923a25624b8c6c70ba525be0da821a922302a448d88b3122125ae1a283148f3f1e7c5df496380aa03622e5cb330b95258608681010c5d25764588609043525365ad894d1779256613288ee92af14e42ec894e92ab1b0c403862491df2c9c3d388ee92a30dfc10b494f883a107c10942f1976a0bc42e1494d96c22d542a08411177d15c6323857092971d844a4c3f90799251e13a83f901ad0dfe05580a70f460dfa463c8c7117d250e3d9855b0c421e343c3835e927f056c4314359887a2ef21aac35506b22f2249dc1691182101421b8dcc927315e45dd493581ae2f9406d49339eb224c645d8f6b057d245e02c82968eff2ebc1b98c3708e51dee3bf877a8f6f1ee43db8216922b357c0758d5c92270ed41ec8bbc86b33bf41ac8efe922311f444a861e86ab3bfc77e835517710d661ac8bb8921f1a0c3408406921b1ca45058aa4920f27044db49058ffa312c3fd470d8e1a2ed2097cbbd091e04bc03e47498f4a19743a446438cf2190c3d28570920705840b28212818b03145d7490195c20a14552484b864e1d3a178cc59095903f61788bb881f3122c07c80fd08dd1f7e71085811c5238fa161cbaf1a760b0a3b9c8b90ee51efe4258bba8afb2ed4428857c8f672b6c572855a870b19743df83848b3f24b449882168ae324c432e85ba858f038c07282c70675128672285711c4238a21f5c59f1082046c10d43a58bae084a1cfc7a707490e5e7e18fc509420faa0d3c257034d0aee15d839686eb1f7c3fe839f12e107de1ba87b283e707cc0fb8bc890eb12442548bbd043229a443a48ff91723eb247ec64d043523ee3418681042d23de32f896c91eb1eec477cb55163908be1178bca91d7013c01248e9908a194430648e58f5e2c9c58e48e3964e170a1facbbb137a0fd246ac63901b121d6001821a83a322cc30f41cf9766073c5f181d0908f09fc3ff47c1916225c23dec28105150e4e5d785f507251ece5a88b1c80bb035402e80d287332d441cc8b1c83c3177c39c81e08d732edc44e8abb0bbe1cec0f0c1e104351aae05f80610181130e261871c83f3378c6f281f103f2086223fc1390dda11fa31cc0e301ca2f221d2cbbf16a60e9215dc2bb17710b0e43882c28ae72eec593884e89a72eec42385f6857b0af43d942cb8b0a37345d784d31a7615cc5d9840510f20b2a183c2bd0c721ef477b868d07ae1a7c35586b90f823eb47d183071ede3d747a38f331e3e21d478642698b0a373c5d98dbb086e09a46eb8dec91930af43e0476b857a1daa292c2bd0a49231e31c86aa86071ef431c83028a0f0af428342bf8c720afa335c5850cd5145e3b48516852316143b4825505223bca170c76905c10b9e3b482e68d171da434542c98b0a0b22462c58504d100a612a85850051099e2c282668ccb09542c287690cc9194e2c282550ca518ee2c282550c750ab612a85850ed20ab478c48c384aa16142b9463d8b0a095431e48c18b0a095416541698b0a09540b442c38b0a095416142398b0a095411c42d38b0a09541698e2a8ce70aac33942cf8b0a1da412a82ce8da30af436843e7857a0f9a334c2bd0cd1143615e850c8d771ef435d48bf8f7a1ae245ec639060d0ff631c8f7507f922ee3de8fa091731ef47d148b78cee19ec10b48b593b6172a157c2af177500c65d780e10062031a456c6770cf6099225ac4b5086a0ee2455c16d02e2084a451cbbb042e228c448843e8e031edc3dc8bb310c22ef437681a3042e1c04076852c9153275c2e540c5818a2f7406148a58bee31842f148a3925224ac10b484b9382212a1c3c3871769228616f82e50425227e32d89709133)) (q (ReplayFast.packedGroup 6 0x12e40ae8bbf097a2edc3848b370a721c3459c85390e1a2ed4328884517662ef41df8b4b04be170c5188b19165d2ce659c87ab16952ce650785c316320fe41e0415196762a645a18bb9176a194442284bb096e12c425c815d17662ef45df84bd06a22ce45a389d311a61c845368a0f02a22d5a5a3cbb916722cec5df84bd176e2d1c45b822716912d1e1a884b9097a12ec25884b715322a8c5a18bb916722efc5da8a9f06d22edc59b83cf108a13b45a387a117692d1e41e827f0ace2cc412c825306ca045c04c896a82f72ef4371817b14a1288e5df8651177a2cd45a38365022e176c09c8a5114462d8e3df8b2e94b32ef43718a5914a12d5e5a78201141a2b2c2db88df0c1a041c3894b4f87f2211445b82270dd20d9452a886d00aa1f4c2eb8025012617e45a6c6af0c152d26598836492d722fc4b543cf977e2ed459a8b4706ca045c2ed813916920f3a59ccb3b15322d0c25d84b7096212e41a88b4d177e2ed43288bbd166a08045378b5d0c32288c21f87bf13a62ce25a6c8810c6e12ec25b84b1097205745d984ed153e2a8c54c8bbf097a0d443848201176e2ed44228bbd177e29bc5ae860f0dd222dc5a5883d04fe159c4a48253117d2d2e45b8651108a1eb4536899901ba183440f83f907952d2651187bf16712d1e5988bb6968713a45dc4b41805e0c3259dcbb9097a12e425b84bb096221f45de8a0902ba2ecc4598b3a8ec7201c3b1400d805e003259fc03d103e0c3259ec1170bb5138e3288845176e2ee427684b7096212ec25c89c1170e19fc4db85b70c1a100401e830d06220ecc1e883db063e0c9444084e301e6009259dcb5b13712ce65da8651165d2cde101820504262cc6017800c965f10fc40f831506420f12507c6290a7e1c345074b2b805e28ea594c445163f04742e144ad977a1b8c0a883cf02ea12b258dcb870cfe20f258cc845138219fc0a0415182a205ec1e746558892195404cc44501321122384cbb707ba1c22440cbbf0a8a18ac04a844c855b2bd457e8d271dd20ab2334cb010cd2220258bc429140e2c562758bbc96273904706864896231924585c657058904a618b85d0822704a408985da9603403c5b0901095fb2eec78989211e2919ce57a8e050ce5128671784a08c97192c294cafb0a51291609c8b61148a01f2294c37318720d72087cbb70a52043c63385dc82831f442db860d020e05020afc72702be2eca57dc5c3028218a2343c5eb01ba032c5db868709b20c42098c11702612be65dd89191382178a57bcbbb112e2a0a57acdf90f5237ea579c3dd07850d2e77e834b1dfd29be5df8a6f0a6d2bc636d8bb694c7349c5314ac587ba2b12577c32106292bb62cc85910b812bae47f8fba86cf0d9c1f64ae9970e1c8c2d6441582d61052571c6610a2d2b7601e860c89c70b6c1a28bc909c60cfa569cd2703f2245449d4acf84ea1d1a566cbbf0a6e14e42ac855f0a922f2445f83f307952b2e13a816704ae163c1284ac98de604640d44ac787f20f12562c3f907912a3e6938d4f10e205a230fc2170b3e187a545c36d07812a1e6938a62943f385c7148a1e950b22ec77a4a839776274c32884ae94f721945e54a758c720092538c8cd11a6085a537cc29092d29b63d587ad042d298e6a7823894bb2eec4de83ec94b72ab46348aaa91c32b844f98aaa88371bd420d48df91be23843064a558e52174a528c3cf18ca1692527c3f107a60f1201fc03f00860c42526c0df01d61dfa45fc3d1117d292e08e82f094930b1471f8e528a5714d42958248948f1bb45294a4386ca147451ec11708890b365dd8651147904d609a8110858b22e4162428f917219d4717828f1c861a2c72b8699059a0f5c45d869f1dea231c78586bd1e3e276c3b545179172145a520c8b905991a2645c8688947f22e4147466591721992156c8b9055928f65dd8b27087d10f67da8bbd06023eec15e86cb1f521dac7d3843d1f9128ee02985d68ee7015c41a45c7977e2c9c48e85c68d373b7477b8a330d1a3c7c34d8f330d3e3d1c4638f5d0d7a26243b9876a94673bdc446494580b21e524a0c8451079211e4ff8970901f390c2508581101d023604a808d08950f9612583e5108d04fe09f89451282078250ec435143a10a42224a2f97661b8c3c2862082ef05dc62187ee943f3904705864894372ef43078c730c3525ce7da84571f6d048e4bf812312e528667e18fc514d613ea50bcefd1dfe08f43fa4a119766093413f86ed0c41283e222811c941b02e405e873291fb23f45dd45e18ab61782502c35f12ae196c1bc4a038ca2182a326cbbb06c219344ab48fd91fa0d82500c2630b85226e5dd897b1135023e04789348cb31964249446b9dfa11ac77f49fd977213cc02c833493eb1bac2e948738f4e21ca1c1c383177927c61a884b1155911ee09c86e70dd62ecc5de84f308f527be2798bb8870713cc1c145bd977e27ec5c085bc93db2ebc35685f10c1527ae5a3880b0ff522e673082631cbd099e45c8267074e375a133c2671be10e9e6f18de51b9e300c6e642f3843a0bcc2608407074d13ee7e188751f890d4627d8bb8835b2ed43d78b270ca2047442285c2805b0d445dc4027805a009c0d649e9879a0f841e98bc887072ef42b0838291a323443a049e7919e27cc5708abb156119165dc805907f20cd20ecc1dd03b22f222ddc6450b75) (ReplayFast.packedGroup 6 0x262c12c874700d2027c5db89190f7e28c432a83d1062a23245dc493b92760c5440f83d10caa28c421f8c6b095d199e333809683ef001c25b84b1097612f425c87a903ee2ed43288081823a1d1c124809f00d2098c0cb825914460c3418880811321288e5da8bbf0a8a18b404a82f1166a11320fbc4b9096212dc3d4898b000e2ed42758bb7097612f40fb87470492027c034825912760c5445f84c5177124ee044893a93172efc2a2844f012a18b249dc8bf179201fc1e248c989da0d1245ccbbf0a8a156431647698a8a15245e444eb8e1a2cd42224399916626e20fbc919097212c425b8007176a19443d48bb7097612f43df87470492027c034826304b20bc451884490132021c45f8315068a2ee2003c4b1096e001c0d684eb0732247433b867b17062ed43d781f7177a13a45dc44eb8e1a2c8c2224399800e2ed448e8399108a1ebc5c1883d164e12dc25884bb097a12e4275886117650e6659387af073113ae58b84eb0ed10e665c184b7096212ec25e84b915361c8c395872917660e6458a476993162c7234dcaf515a50b0e69382c28b0b2bf4580869a887b2c0421e430396020c0446442f795ea349c49d425595fa349c57a88b906061da412a858505ee3d9a147cafd16020a3a15ecb0105790c1e57e8b01060d0b2e6938af50595283e58088c88ed72c043b546d395fa1b4a148caf51a4e22e4148469d95fa1a721ebcafd07ad00a669380288ccb349c57a86648ca7349c57a86528c77349c57a863a9187349c461463d9a4e2bd431e48c19a4e2bd446041699a4e05a211ccd270471101657a840485a72bd469382d285572bd41558e071c3d0b3e57e8af51a4e22e416743ad96020eb204bcb01012d271657e8f1c91532bd470248a795ea380a31acafd1e3d001e31a8006845f1c0c5db822f06291c0e4e985f90c191a1e4e987208c6b12dc25d84bd097213145dc457b862a207c5db870915ba0c42271c651108a0e44083860c87232edc42285b7167e18d21c4c4070dd6183a003cbb9177e12e4003891909760fe4545417b977a17c42f5821b080e06d20a8c25f141d001e59d84e31772001c4e9815116762efc25b84b1097612f425c815d17662ed4328817b07120e44436836504062b2a1c8c4b1096e2ed4328884513a61c8450784bb097205745d98723097a21f45de857b0e1a1f4c222811706ca087402a85d70bf20e422bdcbb50ca221144e9816f0b8606ec0a0867b0cee101c5a743899676054400389d3097612dc25884b902ba2ecc5da865102f60e241008bbe871312e45df8bb50ca2211425b84bb13a614e43868a890be22b2c3288845071205f2271cbb50ca2138c5dc41b782160d7c10d81b70bf5141622684510c55138e5da87a1108a12dc25884bb097a12e40ae887d17662ef4391886116b615ec3a5895d13722a5c50588b7107912b65df862b180e14e21c8c60d072222dc20386e90ba505f61fc83c082f7211439187ab14da22dc2f587030d4a183402d80e707f20092003c17b09762edc0a88b3b177e12dc25884bd09722ee443e8bbd000e22c40be8b3b17722ed425d84b7096212e40ae8bb30e4613b45df8709176e1ea43d58a6d116e08741b2811707f2229c04c84ad07f2194442288bf103e16dc30680f311521a1a256c4e3078905f6598836504062efc25e8bb9176e2cc41b28227116e045c1fc8bb50ca2211425d8709096e12c425c88a7141e138c1e2881f088a05045114007967605ec0a88bbf0a0a2cec5dc8bb50ca2211425d84b7096212e45df87090f521eac53688b7043a0d9408b83f902fa138c22283c5103e18342f2870d06c22ee41a88b3b097612dc25884b902ba2ed453684bd177e08741b2811707f21eac45b8651108a21f45de8bb309da1c245db80b7017612b44f984e301320f1440f89c5117e16dc00382a48a0b08045dc8bb50ca221145df84bb0e122edc25b84b1097a12e40be84e307f22cc41e28365103e089c08b88b7088a16dc306870d0a092a260b7836094f72ed43288b3511362bea511c70d0b8522a61928024914f12ec25b84b1097212f443e8bbd06a227cc5114505820e0f3e0dd8afa82fb12ec25b84b1097212f443e8bbd06a227cc1e7400792f2001c0be422f903e2b720bdcbb5108a05445df8505167605ec5dc8bb5097612dc25884b902ba2ef438487a9045e27cc1fc85390e1a2ecc3918351114e28ac5588b87078114161008b3b17722ed432884bb096e12c425c87090a721c342e188a7146208be5dc83f9096e12e429c870d176e141432884bb09c608ba453c65116c51ad60dd81408a0b19fc1fc856288a70fe41e0422f959a0f2c003881f138a16dc30682a512f225fc083817d81e6229c28286b482f712e45df84b704020dc20a8cb43177a2a6459d8bbf096e12c425d84bd09720d445dc815d17662ed4422865102a22c640be89d311a61c845368a0f02f62d5a0becbbf06d22a645da8845097612dc25884b902ba2ecc2768bbd15122a7c55184bd06a22edc3848b37144608bc328884517662ef43d687ab14da22dc10e80ed01ba0d9430681170bb627344eb84490272294431189bb14ce29840be8a7a845f2cc41b28227022e176c45b8445089204e441e84530e1a1524528886510ba094c4548a6714c208bc32a4b19977a22c425d84b709720ae431b8bb50ca2211425d84b70962)))) (q (q (ReplayFast.packedGroup 6 0x3b4a472c4b117661c8c58a8bbd06a2239411b88610eee206402d8bb504021ea43b28b5b0742281432f840101a523960038baf097212f412b825104fe12ec38484b117661c8c5de835111ca001c5d78acb16292396376881916b623941f18bb5143709fc4d087a10cb61cfc4e4c7331882024a472c4bb09722b1c5dc44b7940e2e0c5a888e4896312c42778bb8827b202409e44b197662ef437684bb000e2ebc12b8b15096e12c425e84b906a22d6c4e48b3b0f522ed412783e504fe2684403865f0cba286c5dc85ed0a7a000426f89bb0ec6281402d800514d210042248b3901b12cee25e84b904912ce608c833a939312f425c89c8966f198c3694b319122074250dcbbd17660e8432e8b5b0dda27cc50d8b2f11660a12597cbb3177a0e8432d8b29977a2d6c5d9895d13712c7e3d187a5042d2c664bf88a4962f2edc1ee830c931f2efc593898e962b21545da4b018676009257ec7a90b8e2ed257dce35101a38da57ac7cf0c1529a65de88b114d12bbe2008a0495bb207c4e98aef14452b4e086860a8e9b2ed4428874d028b051410d48af915e1e02566c51f0889174e37385d295631134224870d163d29a6534861a913f25fc44f45bb8f7216ea551cbbd0dc629ac52846cf8d9e0bc2308c8b114d21842500cbb51306085c5d987a30d8e2804216498b9b9a262c5d94a99820e0dca1f9c3f307a20f1212ec651166a097252cc651166a0efc21f8895116d12267748bb9176e3b542c18488908f1c7c373884694af270430645bb8cba16ea4c5c8c31315290e33f817c9447207c4e083c48d0f194434349919162295c30c481b87ce16a440d47e58fde142c0da87e50fed262e202887905ed221e7748bb91dbe3bc44434937913a10fa451ca590fb7226c47e478f912a10fa3c4c7890f1e086a318c7cf08e603fc08486308f9f040408686308f6b17c45a64721964e2ed2003c007177101a61e88654800f12f425c8bb500d22c9c00384b7096212ec43e8bbd123a113a262c3210789113e3d38b530f3d0f2e57783ca800f12ec2628bbd00d2001c5da8535140e12e44778b8107820fe45dc400780d213145de8a07000e12dc25884bb097a12e41a887b5126e14741248bb504c62c9c328844f043a1f3c4e987210f622ca2227cbbd16a21474521844f06c91ed603484c509722ed45de8a07097623bc3da8bb88f9f00bc5dc444f822e176c2278139185a16923dacb8102f91ec63d887b51145167615c860e8ab3247445987da8a8715642a144c589d22ee21fac1010c450e663c6861c87132d8419741f78202182a0bdcbbd0712085a0aec67d0bd61832040c6eb02f501a604089d3177e001c25b84b100d21ea41038201176a19440fb836d0a360d94390844502ba2ee20fbc1f717710bce40488070e65057625b84b1097612f425c815d10fa2ecc5de86ed16b601542eb819704960f9413f89a11012201c32e873305e60e6426f41f78976001c040806907ea12e41fc84bd0f9212dc258815d09da13143d481f707ea2d6c5de41f7897612e41e08bbd17661bb45da84b7096212f41a881f7166a22044f4859d04c61f3c1f2459d976a24643ba8bbd17661bb432889d302a22024403817b131507de25d84b90782246431b8bbd17661bb45da865113a612dc25884bd06a207dc131824b13422a6445241f7976a0f0448c8775177a2ecc376865113a61674178816f023a05ec0fb89e913171834305867d1356101c50289b90202043445982850c451dd633c874887eb13a45dc40698102274c5df8007096e12c425d84bd0972262c5de89910e8e092413f809f00d22ed43288b5b0eea2ecc37689a10cbe19745118bbf132212e40038bb513162ef45ad8081096e0db425e874704921dd45d986ed13421974328827f13a612c425d8351119e2a6445283f509d626ec08b819700b62a6a511cbb904b2098c5da836d07f211e451184eb022e065c551836494472ed4178811d14452a8e02a85d69537175c1b24a998cba2ef45ad895f12b626e454b84070cfa26da4c8c98b0102001c5dc84bd097209243a3806904fe2efc25b8539176a14dc04d85490a8a1c3425884bb02ba13145e483f107820f340418bb30ca22ef44e984bd09720d445ae8919087e22441cd86ed110a197c32e899101b1288e1a8843f0e42224432a89bb0106016c06c499180b626ea4c5c4e9177124ee386832f08a21132464c8950f7d15ee534821a84db094c136824a81032efc0408207096212ec25e857b06ca00bc5dc457b977e15ec04088c909de2ee2464cbb3119213a45dc48c991922ee22bdc4bb177e020410384b1097a15ec1b2802f177115ee0038081176a194425b84b1097612f425c83510af62ee2464cbbd096e12c425d84bd097200bc29e829b05720cb41e08b5b0cf219f4464407f976e22fc5e4831500fe0f323e4c2530f91232620389b885631b0c15847f1977e15142ab862a8af72efc5db815d098a21f42768bb3177a1bb4017853d05360ae418f83150af62d6c1318a1b0496220413788be805f2edc01785d7064a0c4201fcd5d122a00fc10c47ed8fe21fb4307481b875a025c40d41f7977e151422780950a81020625c8007097a092413181f7176a194425884b70976020427585c3131609643a38069013e2edc49d84b7097207dc0038bb50ca212f41248263096212ec04084eb0b86) (q (ReplayFast.packedGroup 6 0x16445dc8bc107f226e46118b491769308e2c882070ec20d941e049b9976a2ecc5de8bb917822d6c4dc859108262d265d98bbd0dda2d6c3a38715185924066178bbf06a224045da828997662ef43768bb907f22d6c4dc82bb14a216445d78c3705122ecc0c38bbd0dda2d6c611871f18590a263a382070ec20f04144868706ca14bc28d805516922fe261bcbaf0ca22ecc5de86ed17720fe45ad85910e9230dc6168747040e08243b083c106d20d944818055134e1c0c2eb4b4980ba2d2261dca711662085a61bc71f14e22cc41424c2793a62afc613490192022efa4c6c35f131924065da8bb3177a1bb45dc8b5b1372233c5988591175e19443ba8285120230b44da87470ec2104c0b28055134e1c0c2eb44138ec2082410383650a7a104c15c4c35880a1902618c2d908f130be6178bb7177e30c41ee8bb917820fe416c83cd18670dac1b489030a8d30c62c88bbe985f30bc2c88bbe985f2ed476a8e4b1b762314133867311522a1c4e788a71c3619d451f868b1dd22edc5dc85830d322efc6148e211c5a203c72b8a4111763bd478586350d3a373428c8ffd1e762ecc2bc8fd10b02353c34d8b131ca60b1424489c51e6a1a847a38f5d1c1619243308517179a3cc47a18f5910b20ff421e82bf0daa3c92616c60f177a09fc4d086090652196c4b48956985309d41008746984f215c2e54afd940e2d446138afd159d309e5038aed164e2ed21cec5ad0e4a0e723eec5910fb9308e13f89a1184319743ac4c1f9eba3d644c4893111fe3ea47dd8fb91f923f1c40dc50d0a0e206a60dc7630ff51f761008ace830f2ef45ad88b3141226e20c1c6ed110900c63288387018a037c3cc80310306061c3ee4c15939e229a608cf091389303e08b81a8981b23fc5074c038916300a605c4290822263a602c9030b71019e07284110ed2019a3d8c5811c7d05165da81bb0f6205bc0a24bc59eb22f1245acb71157e215c45a4c038ed22fe22d4cd5f01e2357204bc3e70a0e0eb42d482f5012e0a1a5ffc28515552ff646c88d713052fe62268bf1088d2e8608e8ba083e707cc10c4bf78cc2204c5c64bf58e1a10fa5f9c4f909ce2f9c31c8296846b135c2a4823484c309e4128423587c2098411a4bef883e253c3ea86f89737038c0728b9b06752fb631c80d497d7197c19d80d697d33b4c2c24be584ae152c319815f10312d366ae80f381e62d325f1c70d079d1fae3b187eb0fce06d25f0c4070b551f965de8bb30e46218437687e4931f2efc5c1898e93cb14e438683ce8eb3085c07489ba8e5f2ed432886b10d661cb64f28bb48293056429f87fd023a052415087590e5a185c39743e587ca098c3144bdf8fd618c43b14bdd845a285a4f6c76313da1e4a27ecfc31f8a0f6425584a909f92f6e55a842291c32aec4704bd9920609225ebc26304912f560ab813097a70a040694bd1977e08042c88a6e844b353c17b42239c6a38dc1128223062d2f3e1808fba94cf3f0c7e28a6703ce2f2a138c39704e20172129c25304a12e8613182f0940319e433e8a0092e31e8c4b84443889230a4221469b9a7236ec5d08405000a1a6a5e6ced5176e2ee47748583166d2f1e4268150978b216447f4a99953218325cdc1190ca928965358874833b36ec5d98dcf086e2e6a07dcbb5166a0bc45168a2502922abc30c80fb033a085a11fcef10939009e47f8f0710b2271411f40198032009c2eb4bc39b9e07146e64bc185de17b25d8c22d04312eb614285aa97573d7479789891e860ff449983029753395c5204ba7976e00dc58b49ef93de2eca5d2cded114d0c2e185830c97472aa463a8aa4974334e45d78dbb080a0bdc3e28500973f15dc6f2449d9e0e27121cecbbf16a60e7424e430b86360c2a5ccce3f17312e7646282671152386c2508e1705ba2e6e28c840485bb353c11c402f976e0b740174039807200dc2e64b999de2394c1628edc972f2aac62b8aae8ce32aec4f9867118ae2aaa5cacb491f892e462028e16943b16ac50e8aa8971f28ac513843e971b101432447018e022a925c4c43515512e162838b798b52025a5b9cedf1de10e065d9828507012dbe3248ae296db3d0c5b5cf07138a3cba591c887138924de591893696d320644b741f99bc637940fc82290f112c4e70b8b1296cf09fc318466991fe3ff433447e597661f945de4b139c421f7c7148b1296cb2c8c58e4b638bb6084a5aece5305892d5e2028e171c5100d65db803506920c425a7c9890d7a23fc334cfbb1f9214343344b4d81ea2f22189c313176d19c64f9867092d72edc16c896a862b12244e24313862a2f84189463d8c7a145a4b7c32912dd1dc635e88ff0ee21daa5a5c41f129e22845954b49895212ac10c4b47896213a45dc44b1896213bc5dc49718dd625c258ac27101a9239636186df14a904c610181308e131b2429f44b9964e21ca258c4b117662c5425c88610f522ecc3918bbd06a208040bb83a10eee20645ad865f00b62814200823701a512e60038baf177a2c542588bb311ca1c245da88610971234630388d094371c342758539022e0d9225cc9bd17661c8c25e84b906a22b2c12b82510dda20645ad8a1a8e1312ec0038baf0e112d0e4de88cf136d2cfe5998b2d17952cee41f81508ccb0d941e0432d865a0a6a09fc3dd15762cd42d185970c8e29c409f42ad8cca0ab43698b398b06) (ReplayFast.packedGroup 6 0x226a12fc22706ca29ba0a4c20104ea159a077c8e9175d02ae02e831681130d4403f8baf17662ef439188610eee061c5ad85910106282c5da84d90ca2211445b8baf0b76101c065860d17720b6456e4083977a2ecc39188610c121f9441b870080ff01fc42a8bb480ff01fc3b3808880ff2ef403f80830fba01fa041cbbf16a2281c5df8bb50b8e2c9c3d48aed159d01fe18f8bbd16b601fc5d7808902b20d442c880ab08522ed43288279048e208c3d4820701de2ebc5de80ab00fe274c0448a0713e62ed432882790b22208c059842d04b20564123826d1c962a1c4e788a71b76231413388a91c363884716880f1cae29047058e150fbe394c16288bd1ffa3e9c3398675147e0b9c7da85791fa210044d58bb91eca081c2c8815909f2245c3b083c507823c9479d808306ca0e5c5958be881df052432e80ef080e201c372821d0c4a14f41b281750c360aec12f829a863f21545da42a18bba319c2e7425f85d22ee2108c70d17f102ce5d787490c1a17ac20340ab8b222ebc03f808902b22ef41a88bb50ca209e412388230f5202cc05580ef100e1b94312817514a103be5ad80ef177105263d48baf0b2209e4411865116b6096c5dc80ef975e274c1fc89170f6a2812055c7a9176a2ef45ad814901562ef45ad87f3082502ae12d8bb5135602ac0a482110f522ebc3288591177a2d6c18f83ab0c4a18a412f8c3b023a0a845938b3301de0eba209c9690c1d052620081490cbe25145dc4149977a2d6c3d4820d063e1ff2055c9ab0f522ebc5da86510b222ef45ad80ab014a047c12d831f0ffa1894314825f042204741508b27166605241d7c6b70b562e4c5c5431f88022ebc5de831f0be21f0218fcbaf0ca2274c305831f0d5e245c5dc431f8f822ef2059cbaf176a19445de8b5b13a61d2430685f10bd630ec0598955063e28121d5c6eb0f461fea1cfc94f0a710c7e5de8b5b0be217ac61d817b0dd61e8c4588969183501fe03f8855176901fe0448767175e2edc5de831f176a19444f984d9140e10a42c8808902b209e42168247104609b412c87a9040e082455888a1010e2cac1b2888100fe13e45dc438d976e0d4455284d901fa0c3218fcbb501120c7c2c88bb702b209e412382070412228459583650ac60fe45dc431f863e2ebc3288bbd16b616445db808902b20d444d484d904f2091c41187a904122ee45a5800d08260e340a8439d9e763d1a18fcbaf0ca22ef45ad8591176e02240ac835109b20c7c13c824710461ea4103820911422d2c595815106ca14f42b184dd08020aec1c6c7ed12d90c7e5db8351011213642c8815904da23bc5d78651063e09e42168247104609643d48207041222845a58b2b15620d94043888100fe13e45dc431f966a2ebc328859102b22ef44e0877504f2091c41187a905e2097c363880b100a2664557891115662ae4500836f136d0c2633c867d042d028e5dc831704320acc19e4089977a0d4404480a306120c7c3ee8afc863f0e345de8bb3140e156418f86ed17720fe45e08a5104ae26e461187470e2a284413f85ab02f22c24597438d90aa2ed218fc5910b320e72184c0a3176e00dc1ee8bb71772136418542d5976e169c26c8ba68147028c5da428986522ca2051c089177a028c593844e814702241a880a305122ed2051c591177a02245038bb705aa14d45da80a3071a158a16acbb501120d443ee82d485132ef450380a305110b562c88bbd140e2d445d986ed030e1e9c0da874704fe137c1cf40a3970223ba044cbb50cc22efc5de890113e63e9c7fe8dcd1766392c2bc8dbb118a099c45486731fa21f747108b5b0dda16046a788870d0a08e451f89cf0a32229c70d8e2d101e395c52082e70112081c29e8e0b06ca385479287df1ca60b1445e8bb91c1616442148f3b1c963ed45de876112960a6c1ee831f1da63ba477e8edd0d3228cc77883d70c6a3c1c34f8f33138a3d1c7978f5d1e860b847ac8859087a23fc15f8fbb0daa1b2c369876b0cc63f2428b8bf7146902265de8bbf0b222ecc3ee86ed110e282412b8b5b185e27cc11a842906a222643a38a1106ca09fc04f89a1130e14dc5f287770cbe196c2a2856900b615ac2b68309075e2ee427f83f901460214044808701b22e6c06f8005043605e430d82bb12be0eac16a488784ae2d6c10e8165080e221c1274c2f82be30b6142824f110f19744d04661976a392c6dd88c504ce19cc4548a87139e229c70d8675147e2efc3ee8e211c5a203c72b8a4105ce2ecc5de85911b9a146448089f31f4e3ff479d85791fa216046a7869b1626394c16288bd185a392c54389cf114e2efc3ee8dbb118a099c4548e1b1c4238b44078e5714822ecc6e68519177a353c34d8b131ca60b1445e8581175e19cc33a8a3f05ce2d6c2c88c2f120227cc7d38a091ffa3cec7da85791fa21dd420382850cfa23447748a351dea1a3444686350d3a1a7c70586490cc2145c44389c51e6a3d1c7ae82e10d7a1dac7e48fbb11fe21647ac8f431e5e3c92616cf651c16192433085171dbe28cc77b86350d1a1a7434f88c7185a3d1c7ae8989087a24c47ac8f43110e27147978f24985b3cd444389c48f832d6c3b1835f0f8106263b18bb30c4230dc0bc87870312156c6164c378ec6086c1b0865b0f8e200a616cb2d046528d67e283d9146a227a5a4c1790c3524065df83511202))) (q (q (ReplayFast.packedGroup 6 0x4c427e86ad14cd07165da807f06a200fc5528bb9172e10d40448bb705b22ebc422865101ee0c840af8bbd06a22d6c3a48527116622bc30786e5037a27041d441bd976e2ebc422865101ee0d0c30684e3007a086c1148ac9062d068e01f8bb717720b645d7808900fe2ef41a88911034619fc45b8227121a0fe42c9856303720d920d1c1a3176906e60ad8b2a834701fc5de8b3506a200fc5cb8baf108a194455c8ab312221e843a48527154a2dfc516831f0eae1f8a07bc22f175d00fe01f8bb481470b641fc841f07820dac1b2815b169500fe5dc8bb705b22ef403f808917ce13e4051803f037206f426c80351f4e3ba42c18ed51b7623141338673115201a413488a71c3619d469c8a87033a385c25086890d161a645d783f91e4a0f5c1d48d4f096e3ff442286511b9e10dc7da857906a23f442c081c517722edc16c83f9075220ec5de8b5b0ca22ee455680f7032a068c2fd86e506be1abc48b41c59abe182c169803d1c7e0c2c1ed83d1038e164c0e28130838f2ef45ad8bb709b2194455680f7116606540d18619087e17ec37281e7165a2ccc4bf897b15a22b54287827914e6017443a41c584e2069a07bcbb709b203dc3288bbd116e236c37588dd14a2100c20581e715a22ccc15241bd976e2ebc5dc82d907f20ea407b88450ca22cd421f8895116e29b436385c283732ee45db84d900fe028c5de84b701f602220d3cb951f8504c67b28bb71772160c7748ed51cb2290445d8ef51e1618d479986a1118e1af43b58fc91f7623fc4c4839d1eb903ee3d08591176e0b640ac802f07f203ec103866481f72edc16c8159072d00fe03f883900fe315c395872902be2ee40518bbd096e3ff45db8ee90b063b546dd88c504ce19cc454806904d2229c70d8675150e067470b84a10d121a2c34c808917ce0d447e8803f00fe0d445d7884518ae19445de8b5b0e9203ea01fcfa71c1619045dc8bb705b2136401a8baf072234e42c18ee91b9e10dc76a8fb5177a15e45ad85810e9238fc10b8e590346290437288bb1dea3c2c31a869d1a9e00fc1fc84fd0d5e245a01fc1310c9218ec710850104e600140e9803e82633d9432b82c50912271479a86a1073a231c7ae8b4e8157275c2e540a3975e01fc4228651176e2ef41a889b3133a235c46c83730c1a29b401e81070532180c30286170cde2b5c05185710a4d028e52d84d9163629ec1528b3315a2079c52884990fd614fa034c08900d206e40de8bb7006e13640d3406986a201fc3918069154a164c5d78089038e06f45db8bb901562ed45d7807f176e01a45dc82d906a21c8c552859316fe2e0c55581ed086a02241c88bbd038e07140518845086a06f41a886ed0f422944017820103ce0b543978a6f0442251a055c2d9103a290c1b28227030e22da051c1830cbe0fe406940699772022427c80fd175e07140e38bb700fe2ef40348223176901a626c8035015603dc33f83f900ba0354069865f061a071c0de881d09b20b54048894f0262084c05186f7023201bc03483c8861b21840c3841281572ed45db84d901fa2ebc0dc81c5038e06f41868bb709b203f41ef80ef007a0c4419080fd01550c36186803d01de27041cf44138f6e0e82034c3db00d1060e5ad886103050b561b58412835321843d0883c81572edc26c80ef007a06a418881190155088e07e8baf176e01fc5de82d500fe0d444d9899d04450b5616a83f914b20ea61ef83a914450b5603f8bb706a20b541cf441386ca253c5ea439f8b2230c216ac3df0445022616a8088871b2ecc5ad88610dda3084442408980fe2ef40448bbf096e2ed2117c22f06210de671f8b0a863f28ac51384d284472ebc07785b7020e104a044cbb701122ebc03f8bb30e462ef41a88223107619dc33d8407154a2ee45db85910b4e13641008add14860dac1b48903005e0d941138bb5116e12dc3288195071a10fa111cbb9177a01fc18f8bb7176a382c1cf89f3140e022410085911e4a3cec76a8dbb118a099c33988a9150e273c4538e1b0cea385425086890d1613647fe8fa71f6a15e47e882d9006a088c5da8bb709b22ebc16c8391140e10a4422865114122ecc3918351138203bc271803d06160ecc4c389e50e1a20a4536837906c1088e7b28223176e0b642c88baf108a194426c822f05fa30c2111cbaf176e0c2c11183df09c613f2111cbb70b063b5418882231dd238fc34c8e5907ae290434f88bb118e3bd435e8f0b0ed618d44ed439f950e273c4538e151b9a36ec28c8bb30c82353c34d43798196129a18fcbb5063e05940b0836500fe08ec2c88bb701122ecc21e8baf00fe1c8c5db8bbd06a22e1c4e08aa509b2169c0778bb9134a138c01e83f906220c94388805d0cbe0c5c1cf8378887b158c1fc8bb888272cd4451439f845a0d7a18fc31f176a01fc5d98723176e20dc2d384d906a22a944148591175e19443d687ab07221f3c5dc8add01de00f406e8311042e0a6419281950c0217ec281835f053a129a18fcbb5176e02245d9831f073d0ebe5db82d909b20e5a1cfcbb700fe2ef425b820109b2169c5dc8397975e0e4442286510b222edc1fc800d15ba158c271836b079e0e364a78a1a863f2ebc03f88450ca22ef425b859104021c8c5db8b87138213642d385b701de138c5dc802f007a0fe41c6831107660c941e787110e1a02441cf426d966a) (ReplayFast.packedGroup 6 0x16ac214809506ca045c0ab81bf143a146c2ed411f80fe020c41d8351177a01fc01a8175176a0d4401a807f01662ef40d98083037a047c5dc821f038a074c2d58429096e026c1a8803500fe2ef42c881b28137095c1008c0506d2026a0e9c3f90e46057c5d9828109ce2f9c27c826903a603545f7857f04e507161a889f3107216aa08fc11f176905d620381750b55047e03f808310760d445de807f006a020c0de81b301662ee43d080691da638846dd88c504ce19cc2c086851152353c11c89cf114e386c7168e430d121a2c1fc8871096e3ff45ad8f651f6a15e47e882a51e4a07b47d3811f00fe20e4041411f8b56282c5048407116e0e3408f82031a7610dc5f38dcf033a194c58986571cb20b1479d8a41117a16147e18fc5146e12ac25487f7067607120f6c9f303da16ac3238174854b0d445de807f006a16440d941e7880e30ea0decb87119e243c3418681121a30ea043c085010e110a0d9cbbf140e06f204cc2011809020e5da807f177a020c50389f3016602642cc8b871772079c0d98407043a2efc11a84e709f22f9c21483f9012a0dac1b4836502ae045c4ee81bf837e049406a827381c6039431c82a5067502561fc8bbf046a1d6c1e982730a8a2fe404a862a84e718e458a8bc8839b260420641b38f5a073204ccbb51772079c27384f917ce2ef40418a07177e27cc5048a0b085201fc01a80b306a21e84172823507f209cc0e68527080e095c554821d086a0c341b28157022e06ac04c81b317d90c7e2938a7115510c361fc888117e50b965de8083140e16445df42b381c6039431c8b9b054b1da42518bf8839b02940e6427391a6073453841e783ce2ed2111c63901ad080e3dc865d10c20e820f3c07f17661c8c5de8083140e2efc4f98429177200d4059835103ce2e1c2cc8a7d1526080c03f80a50f5a19744254203880e0874144827304be080c04d8369044509ce5d98723177a060c5ad87a110c21bb4296865b0fde032c034895d04361d440f1861a813722e41fc8bbf04be08d413980850a6e0f0404d832b14e908be07088ea8447095c60241e780fe2ecc3918bbd0106281c5df89f3141610a45dc803501660d440f3840714e208741448aa9086a2afc55a8223045e020c5de8a070b222efa117c2030f42095c5df823505662efc50d8257137a024c17289bd136e27845d98b61054a2174117836e854b26f44db89e1107a28bc2ad82a485cb29bc1b5836918090ace12f827306d23012101c3f9177e08141018c0706ca1f54109862b0b6a0a6c386809306620acc1168b00845f156c40b822e854b20fc4de89b706de2d1459688a501261f34117ca650465088e5d98723177a0d440c18b5b0f422184296865f0cb61fbc2c8805b07f2086c11a80d301b2001404f8b9a83cf01fc05287ad0cba212a041cbb506a22ef403f80350446079c2cc8c57170e2e0c0de8bb90166020c12f8269045e2eca12fc3f906d6081403d875b078202b41958024845f0d445de807f006a02cc0de83f9045e080c3ea83c117820d92117c351177a01fc01a822f016606f411a8bc1129e097c5cb8435143609cc1b28227022e30ec2248aa305120d7c04988a518c223b4327861104350a26303874084e70fe43ad8a6f07820f4c04d832b0faa009408b80e30ca909c618d8321078109a65f38bef17aa1f5437c82d504260cb41e0425f977a03f453882270dd2097c1b2821316c21672117c671077e29c2041c07f03ce2e1c01a8351177a06f45dc80b316b60fe412b8083178209e40ac8c230acd088e03f82230f5a2ed2111cbb5014a19744254221977a2d6c14441ed8ce2168c07e83c483cf0d4403f80350b5620cc1a88bbd00fe00d42d5872b02ea2ed40e6c65d109506f65df8b830ab206f424341c584fe03520bac7290e5630ea059c03500fe2ef41a88baf016619dc33d840718761ca441d85aa81f72ebc3058a0d039902ce5de80b300fe00d45d789d30b76101c2f580ef176902ce03f80b3106e00d41a8807f01f62e5c0f38175038a2ed20f3c07f01f62ef401a8b31175e274c2dd82170bd603bc5da41c7809e03c406a41c5975e274c32880ef0be223c41af85fa81f701fc01a88cd11a603ec5368bb481f701fc01a80fb038a2ed20bacbbd0dbe29440ba8a54838b234c4668217175e274c5de88450ca203bc47288df0be20d7c2fd40fb8b762eba059c03500fe2ef41a880b301f62ed2059c0b3176906f63e185270b5502ce5d789d3108a194407785eb016624342dd8c3a81f72ebc4e988450ca202cc46685ab0b76149a044c2b3053500d65dc8bb709b200d401b83dd061500d60448bb9006a2ef450389f31412282c214807f175e22dc5db82d9176a2ebc328884509b22efc5de835116b61e843a481511562149c40380fb163627043f3815914d206f201ac03500fe263c5da41b985ca06e20d1c65d0e9d04c60ad8157042500d65db8bb9006a00dc1ee84d9061501a616c83dd158a3094563403f8b22308c128403580fe0d4401f8035107620e4552403583460d4403f803f172e01a413488a7150e067404481c517062e1c5bb8b7f0b263ff45da8ee9176e2ee42c18ed51b76231413386731152386c33a8e1709421a2434586991e4a0f5c21a8bb717720b645d78391108a19447928fa7006a3ed45de85791fa21e842c080a302a2382c40286411c7e)) (q (ReplayFast.packedGroup 6 0x10a45438e430a6e14645d48f3b16c20b941738e150fbe2d7445e85a7166a227455d89b51352267c5ba8b7d0ae200e423e84ff01ce12cc1ee87990db112ce2e685df019621a414684b312fe168a2d3cf650b4e00dc2b180d109fd169e7698edd1dee28cc346838d0d3e169c2628ae30c92353c16543039eca3c947978f491eba26241fe830312623d6479d8f42819f2ed4103820904ae00dc3a183dd114213fc1b48365078a240c06785d68b9f18dc5dc8bc106c9170602d86228b7723441af45a79ffa0cc47a38f5d13120ff418189311eb23d0c7978f248b47193c32d85fc8adb09b42b6459d91a623344c189ee88cf11b423385368b332ed40ba457f985614e22b6cbaf0ad72ed40ba456985b225222accbb5166a254c37e897f0d71143e5da8174882721342ad426d8b222edc13683dd020e143c5c38413177109765da87ab108a0972209cbb705b2104a130c25702b20982294c2390a31143e1368591064a2ee220dcf0b065909b65dc826d08072edc1038209114200d420d800d080509b61368bb8894b0da41b58bd886e30d941b8440b9f563ee47e5850d07ce0b44287866c875f3d942c1830d11763bd4785832d0d42231c35e876b1f923eec47f8989073a3d72136c10704da102c5c183ae88172edc2c8826d05b22ebc227840b02c209241318bb5166a194421f8a3105e10ebe5db88371076113c0b083af176909b61fc803509e62ecc5db82d909ca13c45d7810706a216445c089b5170e267c20d81970e8e09fc1378bb5166a190c32884a506d609b43df8903112a092414282630c620bc436688fc894b14dc1e68557117d0c4e77a8f0b071a1a7c29441079772041c2c8803506a20c4c2798bb30e4616ac5d189ff01fa233c5388bb50c8e168c5634321806e0f7405f41078b2200d4083831317720d44190854b0ec210440cb85ed0a8d0c860af85ab174610a44ff80fd14e22ee410f819712050c4e5dc8bb7020e0f7416c83130642156401a84f317661c8c1a88591176a12941e24559820e16441928bb8819b1d9c5d983dd04ae00dc0af87150496081c06680d111420e941b483cc864b2edc1ee83248a5b07d4202432585b20c4c1908325079a21dc6194107820e2ebc5da8174820f041c4fd88ef1769041e5dc852d006a16441a884f317661c8c5d18bb705b22ebc2058bb5166a21143288107176a1c8c2524107889e089c21f8895116e03bc2db80dd020e29b4544452d883614b45dc453f8a7a1d1a296cbb7175e0d4401a859105b213c427984e507f200340cb8bb30a7a1d1c137852d176a06cc59a864313322e8c14288950f7d14b61e288bf0aae151429d45299de20cb424e8f471755145e5da8e0b0b022dba287cb790a0e0ed47e345039da6131227fc0c701820e1c2d144fd8cbe060a273cf491eb913767a48f5d131223fc7dd8fc90a1a0f9c17a828716f2141c7e38fb91f5224c47ac8f3b1e8507d66f181f51bc913162908c111dd2198a04bcfc7012d0dbe4f089df176a1e4c3d08b2d18822cec1b744ab845a0cea033c0df01c6038403344a9937a2974253cc410bf512965d181b317fa235c47d8570894702ec05a88fc894319dc2dd4499973e378a244ce351c6e129440a836e890f2d5443544779bc61e246f2444f8b2200341fc843d86ca158a205cbb707be102c511441b882200d2206cf3b0b090c2e185840c88271314189440d90aa2ed2185c07f006a2ed42338bb705b2065c23684710615102e19083128617164403483f9175e158c328836b1206020a0cbc3691041020e2c8800d07f2158c1b483650a7a176c1978ba1049101fe01a8bb700fe13645c0846708ae020c2c9803508da11c42338bb705b200bc201802f0a6e0dac1d9836906ca0c2c48185db032e0922201c2070a7a0d94410407f80fe2edc01b84d907ba0c2a1e4cbbb0f961ad21d4c9c10751004e00b801313b90efe103801308350eb650587ab11c90b9e34482e6873f28fc17343978d121a2a1c8ca3f0d150bd61d682f485a30eb4168438d8c6a1a72198c6351e690cb631a8f3285930b24454426784ce22a2186ce5914810b966f788a6858b06ec3a642a58a522eba0dbc1b7177505063e58140853b24dc5dd4273889e2efa0aec15d175d09a61008aca84bf1c0c5d74235819228320f6cbb90802016419c40a5814a212a008c01112e9074e07e88da8157215c05541c5883e2f520dfc57f046906f64fc897083671e8c42341758d0e2eea08fca511779043e083810e816710d44f8409b80b60a7203fcbb5176e026c26c803508ce115c041859109e62ecc5d7846d06a20b6404184b90eea003403f8ba30886045c1b28a6f104214f2017c165005d01fe46b88d9080e01fa04dc03508ce115c041859109e611b45d7809b18d22ed45d987250e3e057c5db8baf001a19440418775042e0004488853d065e092426c8263015f292c221409b806a2ed45db84f31766119c22b808308da11c4392871f02be12e43ba8217001a02bc088809586ca14da041cbbf16a2281c5c085c108ee0842006c165001901fe10b898308861e8c08e89f4806b2ee45da808300fe047c0598351177a00d40de81b3012a234c338821d096e164412f894f013502565dc8bb501660d445de807f006a020c0de81b3023e164446986710e56087405480a7096e0e3441d84f917ce139c11a83f906a2) (ReplayFast.packedGroup 6 0x8f64678b871551081677f823d069611ac3be87630452196c10242b397662184391841108ae060c3bb8bf90cbe016c2a288d4840b1d2c400846f1489021e2088535010d01167fe8467141d00c62c88045064a01140168b47006a16441028bb9066613942788257037e10445da8c1d05de0c6c1748761076e151c302824d04ae10445da826f00620acc60181cd11490cce1998411032e0dac481886d0bd90cce5a3803509ca13c412b802d0b220284195824c864b0c945dc432b837e10444a483d304de300a050c411032e139427881bf041214f4481887700d60ccc60180a113d108160168b47006a10446dd88c5008a06fc6e68dd70af23f442c88bb909e213940628a4f032e300c035816102ca0d941fc83c080d7095c12585ed00d61fa2062cf2509ca13c47b282571c9606fc6dd88c504ce382c70c8bb50b020ed42088fa7055603f416c831b0ec23b4c7748efd049a09fc252875b00160f4c3d38c031ffa119c0fa8f3b1f6e0812043c51b1ffa2fe4033c457141d012e1af88a501261b6c018404580ce2ecc5a3802d006a10445da8603037e16047108dbb118a099c7058e191c5a390c15586851b9a375c1da85791fa23e9c2c8804501fa233c5dc8ee91eca13c42728f3b1a9e0fe403482390b6a012a022cb4717661c8c1a88045170e2aa455a8abf1a9e16ac4de8591005a00d42088bb51772305c30188610f423f447d38f25010e15e45da85811c4236ec46282671c1638647168e431b9a375c11c851905ca38543ef830d10e22ecc39187a110c218d41658649161622f4155868505ce3ba477a868d07ae223419686a11a76182440980c5170e1c8c5098a1511f615c41448958818b18f47fe85591e763cbc7a38f431eba3d6417088591819021e1af809309523104300893b06de224439982f30a462d0c47d865b08f62002033cbb7174e0b645dc40458b2200b45a380351b7623146e68dd71c42099c1558411176a16043428e0b1c3238b4721804517723ba427284f11766180c0df83b50af23f447d38f651e76019c36d8ac680cf353c034823900973b4c5278f250a320e5c60182e503ea385420287df0c920c3458588bb1dba3bd45198ef10d1a0e34196869f1e8e231c7ae898911fe1afc0258bb310c21c8c7d380b50c1211ac7db8307093a3ff47978b8309b9012e049870d164e2fe47fe89730b0901165d98861005a2d1c01a8411176a1e8439181bf00962ee427884e5183a1f541958067076e0acc06c80450189019e5dc804b0faa0dac1958c1d168e00d427284f1005a10440df85910eb60f4c60182b304de0352025cbb3168e00b401a8411176a180c43087a10e46164408b8449010e13ac22a8457177213c416c8c1d06560f1c4de83b70126000c237806701b2012c06243c78822045c2228f2517662ed430184eb0b8211ac77485811c4236ec46282671c1638647168e4305561a1476983970d320f5c6e68dd70af23f447d38f650c663d947928ee9176a16047108dbb118a099c7058e191c5a390c1558685072e1a641eb8dcd1bae1b6c543851905ca38543ef830d11763bd4785832d0d42231c79d8f471eba262447f8a0f1ffa14741e346338126204c5d28e150fbe0c3445d8ef51e160cb435088c71e763d1c7ae898911fe283c7fe81610c6503160628635908a2c6a130c53d04c118ce08b8acd167918ae3288bae8c332ed440387a30d86189a2cbc5971769185e328884502a118465da87a1175e1944422867f05e20f240a84605964e286a256c70d164e12b2301c8610f4209b2300c70d164e14122fec0ff0bb917b629e854a8bb72d346af45d78b022c2a2e0c64f163116ee7ac88588b4f22f477a45a19eb621622cccbdd08d508165d28e15051d01ee102807a8b2f1944422816e84db1b84403826c8adb310c400456b97661bb440c8621019e086a2accee917723b7c2628ef11da6160c24e450f843a057429e8bd6805b2d1c01642518a7a095c12844ff8c821ec226dc8af043512ce3d087630fc50b46168866c88fb113c5dc43b18dc6186a181c41b1e8d09b64008c430e7d07ae3ef8b5c820f1e1c2ad40cf8f0a1e1c5e5402d820e00b45c3803504da315c55d83510b22209c41b883b176a2cd40d1859d172e10a44ff847d0b42136c0ba8bb9019a087459a84f3176604fc144875b04360d7c1b4836b06ca0014452853d1206044c1c3833b018903365d789d30bd603ba016c26d020e0d4401a85910ada12cc10380cf176a1d9c5d981b3166a08243d48257113a2aec4da899f13622dd45be80390a1e13fc0168abb113a00e45da85710ece2ecc59a825707ba03343cc8a5b12a61bf42dd847c805b177c2ac8799076e0ec42cb813f12f225f411687650dc20d3413f885f005a093c5e5838f02be07ac2e040cf8b32033c1b28bc11771033e7258bb50b0236ec46282671c1638641008e211c5a390c5d487671b9a375c543851905ca38543ef8b5d117a0aac34282e7019e3b4c76e8ef70d1a28cc1c682070b9e08243d482570af20c0c0af824b04fe002c37a8bc117710c0e5d988710b02392c55d8fd111c20ee47fe8d4f0596192457184c506621a8418144b38ada09b40838591176a382c6dd88c504ce0aac70c86750b021d1c5e18dd704ae18cc5d9827f094a152c0af8e4b157615e41a88fd110e21f7431b856b1c4223841dc8aab1c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b745198ef70d1a0e34792832d0d422ee401588c706160e747978f3b1f6e0cca03fc723170623d442288ad0351012e42a8bb480572ee47748583047d009e1af878d0ab500662bc8b4708aa11ec2c88019176e13640158f251daa10445da85811c4236ec46282671c1638647168e431b9a375c0188a870a320b9470a87df061a22ec5d789c1009618447258b5d1dba28cc19682ab0d0a0e5c77b868d071a1a8432881bb09462ecc23b8405064a14847fe8fa71fa23cec7a38f5d05c2009c5dc404b88222edc5da84d909d6180408b83bb07662d041b2402780fe160c0138a0e80572d1c23d8019176e2ed426c8031175e190c32889c10b2213d45d98b810e421e9c4ac85b50e4a19f45dc84030e8e09fc136863106c100665a3845508f616447e884f50af236ec4628dcd1bae2ecc7108267055600645a388cf137a115423d84110b2213d45d98189086a1364132802b168e115423d8591176613d44678189086a09947928ffd09b23b4c4de84111f4e3f442bc8dbb118a37346eb8e2104ce0aac5c389b516ea2df47258bb51c1616043288e190d0a38b41c88e43175222ec11a804b0e1a2fe4246845703f22e9470a8f3b0fbe2d7476e8a331dee0cb43468f4707ae1a8c7ae82e1141e23fc42c8f591e863cbc2628325080a2a1c28c404b976a190c3288435119e26f42088bb30f7e178c4488bb9050a065c555804b0f521e8c10b82890e8e024c13f86e10c421e14083404b97660a145da865109b210d404f8bb3050a2ed4328823509b2104412b80f90296085c10e82890a8e14f4025824d04fe05da07ccbb505e2189c34b828d1085027e38580930c3205dc10b827f043a14fa015caa9155e2ed43288643050a00040cd87bf17ea17345fc8451065e150429e83bb106a01545dc4019975e00c41db8a8709a22fc421a84d91c96146476982e51c3638b433a880f07222ea445d801904ae233c27a83b90e4e1c54295824b013e2ee43b0832a80333c945da8e0b1c2a1f7c5ae8edd14663bdc196868d07ae1a8407c8bb5175e095c208870d17f2114419785410412081c1dd83b306d20d94481802b00321aac23740f988aa2ed42c88f2509b23b4c7258435175e233c4de8fa70af217043cd8477080a0c942628f2f06de3d7417083c704122ebc12b8455037e10442c88bb901f2164428d8399177103e627881970ec22fe429e8903014200ac03583b301f203021e3c2571e7612947a18bc500890e663b080a084cb2e041a7826483132d1c46789bd08aa11ec208859109ea36ec4628dcd1bae2ecc7108267055600c45da8e0b0b0219443218e19150e1a1471685191c860b9470a87df061a0b9c26e8413176613d426e8ffd08222ed43218651119e26f47e88b87136a2dd45be8e4b16ba22f428b83990f521e8c3df85e3046a22444bc82851772085c0cb85eb02ba0a24287874708e62134049809504fe1b845b0818887332e1c5be8b75136a2ecc27a84dd08222ed432889bd078e2a5453e83f508a212441cc8411176a13d408e811708760bc43138505100e0d940498b67134d0e662228bf50bc622444bc8bb9032e025411a8bb50c862ecc1cc850f17be085c0a5862687332ed43218523046a2ed4373861907ca024c14683990f25148e10b85230a1d0fd65da865108222ecc5588449109a04742f1855b0c4e0bcc2f886310f1a11cc62583f4878f2df45ba89b509ea10445da86430ca2233c4de85bd16fa2dd44da8bb50c86194446789bd09ea04741788627109a201c04987bf0bc60f1c2ad8ab50e1516f62228bf50bc622441428aab156a23c42ad884d0c19104e61385a50b7a1ea43d1893b0f7e178c4488285042e2aa40ae8ab5082516f62088bb50ca226f411a8ffd0b02382c7e88e210b7a1c345fc848d03f210143248b0b117a16d472585168b7b13d42d28bb5184e190c32888cf137a10443df8891050a2aa455a85e312f2156c3c98bc68b6b218439186348b4b27845ac8867001102560b281610a7a0252291cbb9032f0ba40cb451788222ed43288fa70af21c345fc848d08ae3c9411a8f3b03f210141928edf14663bdc196868d1e8e0f5c3518f5d05c2283c47f88591eb23d0c2ac8f2e89bb2ed43218651119e26f45c0872112b2309c132867d02ba2ad45a1884d13c2156c452447b90aa2ed222ac02d0b790f1e44888f317fd0ede5d98b47006210d426c8723047a2eda132caaf07721c94132436f9e763d1a0dac5a5036a1cf410d43259c42145a17ac0390f310b764e982cc850f0bd414342b3968e00d45dc84f11e4a0d440188435005a13645db8bb30e4608f47b288611da6135c0428dbb118a37346eb8e21076a10442bc8fd11f4e164413382ab0b021e843018685040a0acc5938b83096e23d450983b9142a3edc07e831f149e3ba479d82dd0942300c28c8d4f1a7607d417288710ca610145ce8b13072e0c34585869911760dba159c02d168e00d41a88411006213645db8bb30e4621845dc87a10c0608147108dbb118a099c15585810d0a13c47928435047a3d9476984d7010a37342bc8fd11f4e16447fe8ee91e76382c70c8e2d1c860e5c34c83d70d3e231c1928e150fbe0c3445d8ef51e160cb47a38f5d131223fc5078b5b0c122bbc159436f9dba0f5c7788a330d3e127419688c71e5e3d1c199c6bd1e86307a192cdbb118a375c1728a870a31) (q (ReplayFast.packedGroup 6 0x3f4472584f5176638840418f651e4a15e448d891f123a025423384111ffa2edc2c18ed50a6e14e42ab8f3b06263b745ae84d90a92287c296896a813f15242368513141e1d1c47f826f13120d541818f5c812b1e5c26a40878412081c29e88a10535020e4d68923124e26bc1428ba280d7227459a8a8280972ecc00c84f5005a001c0338ffd1fa216441b68411009615e4635891917723cec0418bb51e4a3e9c20885911c9636ec236845116c22fe4386851315ee01fc7b28bb50b02388446282671c1638647168e4305561a145d482e71b9a375c5d9874b08ee2e9470a87df16ba22f453183070a3201aa041c5370ec20fe4545407f84fe1d1a035cedf080a0c92033c92b12522c345838bac809700646358bb5113a2cd454140319c2a1f7a016c019123a2efa00cc08300d6025400c87a117690066018804b177e00b426c8bb713a62ecc03588610e4613d40bb8ed30b2210445a38fd1003236ec4628dcd1bae388413382ab176a382c2c088450566194470c86851c5a2a1c7218519072e0b9470a87df061a22ec03f873300ce2efc5da8bb310c21c8c27a8177176e3c947d38ffd1eca15e45dc8ee90ec2081477a8f3b0d1e3c2c1eb832d0d3e3d1c4638f5d131223fc0438a0f07822d6c3048aee812b01ac0258bbf175e0acc5da408597662ef43768b5b103205dc0da821b085229a42244083896200d2035c03100962efc01684d91da62edc2c88f2517e2135c1da8fa708223ff40428b471fa200647b285791b7623146e68dd71766388413382ab1c962ed470585811c321a1471683911c862ea445d806b13a6194404182350f521e943d18f3b012a2efc238846703ce0dac1b4821d12062d8a04acfb70b0a2d743ef8e15174a1f1440981f911fa123410840838062012c5df802d09b22edc2c88bb50ca2274c11a8dbb118a099c7058e190b02392c7698f25076a3e9c2088ffd168e3f4400c8f650af237346eb8bb30556020c018804b177e00b426c8ed31c962ed42c08e211b7623141338e0b1c3238b47218ba911760aac34283910b223c941da8fa708223ff45a38fd100323d942bc8dcd1bae2a1c28c82e51c2a1f7c5ae8bb90ec23cec2c2897317f2146c0be40838e8e3cec13f826d00ce11ac39984771dd22e9470a828f1f6e2d6c26f88cd14122cc2035ce4b177e2ed42c08e211b7623141338e0b1c3238b47218ba911760aac34283911e4a3e9c7fe8f651b9a375c5d78a870a320b9470a87df16ba3b745dc84f1032e031479d8a4f18060c1c035846d0129019e3a583890b81012e27a8b47009600c426c8bb7086a2ecc0338723170602cc1f78a15063e12845d782b31769019e27a8b47009600c401680f90b2200642bc8bb30206020c018804b005a16445a3801909ea15e45d9809f1fa236ec4628dcd1bae14d40338bb8813f13645db854b0e2a22642e784b4810700c4025802d0b222d1c7e8801909ea020c5dc85350ec20fe41e04083976a2ecc04f8f651f4e15e426c8ed31c9636ec4628267055637346eb8d39150e14641728e1b0cea0e447108e2d101e2ea445d8bb716aa1d1c13f874b176609b4235868f1c1638543ef8b5d1dba28cc1c68ee91de2127419886a1118e1944593858113a60ed41248263032218a46f18405064a198c3698f311e923d744c488ff0d7e3c94166823505e61b5c448850109be3d647db8f3b1262353c7dd808282072ebc0818fd11b7623146e68dd70a6a019c5dc4103813e152a07cc7a71769027e26c8bb7030a1c9c25a84a50c6d020e12a840a80cf0314050404b90aa2ed2018c031082221545da4031968e00646dd88c51b9a375c0258bbf005a00c45da8e0b150e14641728e150fbe019c0258bbf005a2ed42c08e211b7623141338e0b1c3238b47218dcd1bae00c469c8a870a320b9470a87df061a13d42c8809f1c962d7445e8baf0ca2274c11a82ab0d0a0b9c7928fa71ffa2d1c7e880191eca15e45d98bb91dd2139427881971dea145c346888d0b820f5c19684770d42101446383250ab20dbc7978f5d131223fc50782bd08e211b422b8fa9012a2fe46a789310f92020c2a485451eb20d5476985db059d019e5df8bb50b0238846dd88c504ce382c70c8e2d1c860c3476a88bb176e0aac34282e7175e19442c88f251f4e3ff47e88f650af22ee477485831dea1a6478583d7065a3cec3508f4701f2231c7ae87a1108a262455888ff00cd03e61868ed511763f447258b5d17723b741858306813f2ebc4e98bb50ca22ecc43087230f4221140a882f300ff17c457a404b968e3f4400c8f650af236ec4628dcd1bae2ecc710826705561c84025802d0b2200c47d38bb51c162ebc1da85811c322a1c3428e2d0a32390c1728e150fbe0c34173807f1c962d7404f8bb30e42012c5da8031175e01fc00c8f65009600b47d38579176a16047108dbb118a099c7058e191c5a390c6e68dd700622a1c28c82e51c2a1f7c1868e4b16ba22f4155868505ce2ecc5a38591175e3ba477a868d111a0e343908bb91e4a0cb435088c7076a274c32882350b8211dc20283250ab23cbc7a48f5d131223fc35f82dd1122305c7e884f501f225cc7dd8fc90a1a0f9c1688b790a0e3f1c7dc8fa912623d6479d8f4281f32ed43d38bb317f21124558851f0a2a0474131874708fe131c124827f070a26ec17987270205027e45e8bb71daa) (ReplayFast.packedGroup 6 0x234c0408a7102f6259c1d540dd976e0f2c07b83df05fa03bc27180dd03a60a642a688dc814704ec5d780a3176e274c0048bb909e62ef4090810306a2020c5da88450ca2052c48d891f16b60c9c0bd8407121a22c44b38b9716fe2ddc1d58ab513d9031641c883b1549028e5dc80d10242002448c80a302420d44004808301a2040c09d8bb9176a24642bc84371b762a1c31f8ba51c4223141338e1b1c5a203c15586751c1638543ef830d05ce2ebc3d0836d05b2290c2c184f31f6a03147fe8fa71fa203e440480811daa0f2c45d8f251dd20f7c34784e307ae244c1d740819012201c5de8b5b123e2ebc4e980cd01de0204193414b975e19ec06640c1806e0f74060413b82760344090836d00122ee41fc83c105de0ba4130413b92320482062c92b1252149c0624121801202142798bb8820f2e0c4ac4103801213bc5dc40f98c2e2ed2068c8551769031e5d78d3b151d020e004808309e62ee2050c7a90e8d020e00480c7014202140418bb8818f246404240c5961a2c1c55240b398d62a0a050cbbf123a021204acf0b0719020e2c882790105021e571858117690216258803480332ed43298018808b164442a40198b022b8a008cbaf04c619442e14009801200642c8891d177d002600480110f422ed2008c01900220024022808517661ea403f8f651c963f445de8ae70dda3ed46dd88c51b9a375c710826705562ed470585810f4e38643428bbf1ffa38b41b68e4317520b9c0438121030e0a12043c819012a2ecc03f8bbd176a1bb44f98b5b010e088204acfa714de2d7c4428d4f17720fe411c85630a323b4c17288bb1c2a1f7c5ae8f250af2196c1ec840c810f196c442408592320062022c007097a2ebc02287a1176901163d4854a80132ecc0088bbd15ce0114430872300722efc2c8801900222ecc5de8ae7008a21843918039177e0db437686210eee1824042891f16b605dc1d0865b0a16019c4b2896704360634203861b06c603b406581c103d2078c5dc802f176e1d442ee8a7d001213da01ccbbd140e00e2042c9190031011604a8591008a006404a8087176600445de8ae7010a246400c4085810a01fc0258bb8810b2ef45da84d9014227cc5ad874b010a045c23e40a1977a2d6c0334045812a1644022409f84c6095c315815c80cf2ecc5de86ed103200b63fb802d0ffd01167698bb7003202541b680871c962ecc0088bbd15ce3ed46dd88c51b9a375c13382ab176a382c2c08e19177201147e880671ffa027c48c8018813f3d9479d857916b6353c1fc804b04721d1c54586370a3209fc18d88e105ca20643a58ee91dfa3e9c70a83d9051e3c92022cbb9003202541b6891907f2011204ac019123a2efa043cbb300321c9438f83268107012c3a3406b84121d1a01ccbbd16a62ecc37683a3111e2064016c13b0369004601685911772004400c802d06da00bc48c8018805f0fe42b14011802200bc3d08bb4805f00b42088bb51dd23cec00c89191eca2ecc0088861177213a439184f502ee247c48d8c6b0af23f440178ffd1da62edc016836d032e01ac5d98083176a155c01c4083812a14da035c20500d63e9c7108dbb118a099c1558bb50b021a147058e191c5a390c1cb86991e4a0f5c34f88c71b9a375c5d9846d08a22d845078bf90e9623fc38689891eba3d1c1968f0b1dea22ec18687df1c2a2e9417284770a322bdc161406b8a6e012e1fc8761151500e62ce8abb166a227427884e500d61d6c5d789d507c2095c25780390c720e1c063404589760f02017c91d003100b600c891d177d00ae50b822908d500460168591005a104401587a9005a00645878bb9008a00bc1b685831dd236ec4628dcd1bae298c28c82e51c42099c70d8e2d101e0aac33a8e4b17520b9c34c853708a2012c5dc836d18d613a400882d915e62ebc0358bb4809713642218117089d004676a88bb0021011648c8018805f0064015802d161e0db42c8804508ca00ba022c019005600b4022804b1fa21ea4587836d0b223d947698ffd1c9636ec4628e2104ce0aac29c85371e7615742ab857917723ba40418c6b0e1a16445db836d02421ea444e8abb010e2edc635806b1769021e5d782570e8e1d6c36d83e107a612bc2cd838700da031c01c859d1769020e7d38bb51c163c942c08e190d0a38b41c88e43175222ec77a868d07ae1a7c463809e809713a45dc404592320062017c7a914dd00b600c891d177d00ae015802f005a00641b68919175e2edc01b82570e8616441ee87470ac60344060402f805a16440158baf005e006401683dd06da24643ad8bb8805f00b42c88e4b1b7623146e68dd700562a1c28c82e51c42099c70d8e2d101e2ea476988bb003200b4155867505ce2ebc27a8bb317723ba42748ef500ce1a3420884e91fa213c4272836d1c96065c79d85791236247c48c8f6504e21d6c77e8f2507c20f4c0178761012a0282017cffd08ce14dc18985571dba2f245ae81f5080a287a016c019123a2efa015ce4b003236ec4628dcd1bae388413382ab005a0db40258bb71daa001c7e8859117723ba460b8583150e14641728e1b1c5a19d4407839117521a6445d8ef51e160e340088fa7082213645da8e0b005e385479280870fbe0cb45ae8edd00563cbc7a486a712323d944638579123a2764022401197720db45db82d9002213c42728ee90b22))) (q (q (ReplayFast.packedGroup 6 0x14f2023cbb9008e2ebc49f853d056e13cc32240478992305401880cd033a014c2648c15006203340ce8861096e090c103843d10c212dc12182070cbe082c5da8dbb176e089410380470faa2ee2112c3c115160e545dd83650ca224fc11a8d390a020892029c861096e090c103820909a6081c1b280530f29134e1e087d5177110f60dc843c89930fe45dc44c78cf619dc4c144bd80b20fe406944bb87f2308a25bc7230f5218d45da44b581f60352258cbb3026e1ef20efc1df0ef112be07e88cf0eda2ee2018ce4b00622d72254c919120d121e48a85a91762140221acdd717490c36018830c819b2ed470580cd040210d21f6cb871332101c24340bf97760fb418580be894f295c5d7426b84d609dc5e444a5977a184c63c861a89472edc2fa886e83ab062c0ea43a39c5a390a0e7c3a3039d128642d883c893f2b84523405180a2076c0ea43c387862efa24dcbb9056e27f2042c2af01090a2e1458bb2892f086c3b1865b1005125632185270c69117e349869108bd0a2e279828a86e30dc45df449389f216ba0dec7290379122e1a88976867b2ee416c833c890f1c8c5708aa48717274c1c54485912229b223fc4c909de130223ec4c9000e130214fc6f301130a7c044447b96c22d5431642c191b20b02163c2c7092a126c31c44719766086c3bd81050c4511b6208848b089507d613b84ed03e9119e48e8bba876329ac1d844658ec60d7c2d1821a87b328241ec445581fa233c23c8bb888a309fc13c8608806308045da8e0b0061113e5da8b270ca218a2125c27f10c2092a21cc20716790e86266843882ef2ecc1d0865b16b61bb40bb881904361bec4588a5288730b6c43e406796b6019a21ace210b022c42218cbbf0a7a1032215c42b06c9075e0eb8119035d02fe2fb84d3070e02fa097cbbd0ac2104409744139206152a1e1cb510786316c2e2440b96aa102a206cbbf0afe125a205c91d13f62d92201c139026e1fda1fac70f06550cfe5dd8baf0cfe27044228651067e16da1f7c03d176d0f26131884504910b261648de304ce23146dd8c011bc90a665db803d05310d8e1b18bba827f04fc5dd42cf8fa60f220e9c2cf1769069616c81d282a305445dd413b82760692169c8c105a5027e4de809e8147032405143e5984a12921b7c92f090d0cce4fb836e8183059c199404b9812012a009c0c1175d003e00780128347247c0d143e38b822eea16ec2dd17750f863d085b487bf02f425143d992362cc21eac91d096d0f3e2b687fe851f09fc14743cd85de1dba1e5cb211169065e2128196878f247c25043bf801e0efa1e1c997177d0eee2548bba87730ba417781fd05d21f544818134876f10c4102433f95320f3a19ec31717720cf45f3833e860f0fe418343af882e1cc21d1cbb304f214221ccc59507310e761fc805900b90996207859505da09921ccc2ed08a50e161c28bbc83c7078c554412182420e265fd81ca866f2ee42798059066e27f21c2c2b507050cae4f9832a86eb2d845aa853686df224c0e8418986760b1c0c44205977a081410c40db91ee036a1b3c8e31769073e5d986f3043204b40e7408b81161e0a1b1c55b06cd0cde60c8336851b2edc44e8bb715760f520f1cc79154d06c60d881e30c25097612e890905190d6e13182570c190cce0ac815f17660cae5708a5a8643084c16b8320864b1e8c2e943219156261218fce151c5e203a18dcbb510a21b3a189cbaf0ca227041b9430b93aa270a183c21300aa0172024c049078106ae21a8ac303550186190806101810b4e543866b1bae2e9470b82d30f622ed2181c3f912890b3e31d85d6858702445e942bd9a9e21c446142bb824e124a159c65f06e90a9e1f18882851f197c0694271899a21fa132c4cb10fd098620a84cd0981020e176808284bb1e4c485828c80eb01d419b422984520ad419b420588de062615a8484810708145da8083031109565d789d30bea182a0c4cbbf164e24740c4423f903e0f0a114c35b0fe9079e19381e684230cec32f8934840b105c2c6873083eb0fdc2af858880e70ce40398334824309fc09040d186ca03420f4c3d70d3d074e1ee8365129106d614185ae8107020c5c18bbe83432c9c0494083882e020c176873083372d6c44f418d857619120c4cbbf0f76264a092c1730b2a130208ac93116da3d62009c115024a004a0c2c3dd079905f6340857082ab2ef47db83b5054d0546049835f094d050621c848482771c1c5db412182721d7c1454103893e175207cc12d03a903de59a884e80ef01c403b8340811f037c04740dd80e201dc19b40d187f20f02066ce0b1c2a13fc5da40838b262e0c5df40819c7e0c32022c52717c100d60aa8218801300240228bb480130024068803501fa02041b6891917720fe41e04081810a13cc5dc40358206020421a8351010600245cb8bb909e62ef401a8a0b064e13645db80cd01020d44081843501062e5c0048bb909e62ef401a8a0b064e2464068836d043a0fe41e082e904c103360a58bb4814702dc36684b28103020409d8baf01a204841b68351010600245da825d0f422cd4422865105e218a448c891b064e22dc0668bb7177213cc16c8bbd014627cc5ad899081472ebc0a0881f0785020609080a3135a068407e813b175e03441b68351010600245da88450ca22ee42798a4301ba2ef45ad891f0342) (ReplayFast.packedGroup 6 0x56c51d4383977a10941c140d7815a035a1a4c7a106910a0e2ae828309b90aa65db84d9055217322e7c207022114ae71085810a55029633b80a48abf0ba417782c283fb2ebc4e081fc87ff157c1ff45cd95920862213c76908d90c365b08a6e8257357c3578d5c80333884591849d0256006405d830c8227109c08945c58e322b045bb81e285bf0b7c2e2404d809a0fa22e2c03709b20a8c58b44c18e4606a20ebc257006e075a00fc021003e13022e0c0b5016e11aa290c0bd019211aa082c1050bf90cc676985030a420cc2106c20d051e096a186c9150b3108962878225061916f64c48ffd0ee116d61058b908a9704142a545af8c8e247c45245a7865e196c1a945a3923226322cec891116d16565df8b510b8d1626593891d12a5151661a854483972ee41fc8281039600ea274c4e91e5d15066eb8540841b2d6c10643498f260f3a0a7c14f169100ce5db82d9069200ca25fc58101010ebe176858d075d0b0e161821281672eec4e982af0166213a249c8f901dd0fee193889102a106865dd891d03410d2e176873083970b0c249412b97721274591834b097d00ee1a881cb00e60ce4095803a86df2c941b741b58aba0fec0da45858b4e0cb22a6cedd059504065c88c3481ff040407f44f5939a1cb225fc50100310b2e28f84f4807b00dc01e82ca86bb107c51e40ff81fe0d7214cc54d05310726104820705d502a6214815f097e2a92053c0a7015207221f7cdcd1766141446183ee8aff247458e403b80ba00ea2bdc6c50c490cb620d888b0659024e48c80928aeb15742ab8bc8834306845dd457189ee383418f45179dba145a29bc05b0a6d0cfe20b833e8adf085c29389f481870e1c34a80c28adb16442a345658eca125a2accbb50f5e0d9a2a8cedf0a41152e07f85c88a4728945584123816a048c1b041ef8a122e3448a8498820707bc081429d93a60a72090c7fd120a04843fd44d5899a1352235c46b176e160c5dc44c1942e2ee21c6c4c1071910f6172843d1b7500ce1ee80328a0b373429144f5865a13067748ef0845f0fe411743bd8122016419d83bc86872edc1a184f489372ed45dd8651164e17c42f5814486232edc1a2831085532edc1a182a90621049617684ef02490fbe5c888790a0d005e2c78417098100565dc8017002a1f5424d43b18bf20fba1d3cbbd0c360ec42bd42e58a0a2e9417283a70415151e13c82468a8b2ed42c08a48806700cc2e84541974a10da29fcbbb166a17da29bc0590865009e4be80cf004d072645b8849039114b643087f686372ed43288b350635111e2258c13088d14ae71480808a4708e46eb82e5087a36ec29441759776227459a80b302e90e7e285850f0cea13dc1cf401180222ed20c4c189177900a611c8028865b3c3419643319e1a0cc21c6cf0d0719031e45e80c68a3f22f477b45199176031a28bc8bb1ded0b261648e188a270b2470d42ab85920aaa133c2671c31143e1338e1a8a17099c15542f785ee1902284c2f70c91141e17b8e168a0b2a1c31f44ff950e19aa27ecb691779125605d84fc88ff1e8424a42cf8fa20b3a021c043175d04d64818134807300e45d9433f85b611fa169c33f1769074e16981d283972b840e544b9924a12e2271c2d909c50e2e1c58bb68873107c21c43b187622ef2088c157022111ce48f865887b311cc5d7416d919a0f62007c16d001d068e3d281a28667232c496833289fb1dec3648744873f2ea41cf44f9885227ec2a94239847219aa27bce210b020e8a27ac2a90add075e26c81d68037007c010801b16c22d6c102403b80760862008c54b00220922088c1330221122e4e985eb06b50d9e5da865106cd021e31d80868187154457880c285870fe416141f781fe07da0e5c27b06a22ecc0e58bfb091504865d9827f02720482249c1c50fa9105626584150981009602a802481b7035420080da87ff0a0c1ff84928587016416142a185422eda258c9150b5215d428044a18aca16ba047c275011d0e265d984f3026e12c4140805907110a6e3d0883f094105060a0829a80872edc2f8810f0c1500ee01d8043004913a66088ee90cc5138e1ee894889bb0ffc27885ae80732ef4570803889632ecc02c84f30961135e5dd891d0ae50e0e5de82b7070512e65c084b889ab0b8c2c684c083fb2ebc33f80ee826b07f409a821288e717fc23944d385da11e2264c36d123a14e225bcee91772031c34c8b391175129e1ee82d9158d126e5dc83f9093510f65d98dcd0b6610d2202ce0b063d0b2e5d7867f094d054e0bc81530c45090e153875a842b09bc129419d93161922066c8b30c3d031e3468ee91de9011e6a78239182a00c40238dbb019a085421b8405018e067443084b6844b382c18f42159a9e08e460a80cd033a011c0188dcd10c236ec28c869b10e212dc16540479a9e08e460a80cd033a36ec10a8047177108566e685190d362ee41fc8bc11845083e1e381e6808f2ed46a78239182a00c4066819d00b20fe40238bbd041e13f4181420f841e0854069420b950e1462029c0530bf5011e023824100622a1c60a4047950e011a051c8450ca22cd405140479b763054066819d008e373428c8d4f0d36082c11282ef177108964368bb88417305401880cd033a36ec0238dcd0a32353c34d887105962ee443084b70975014e15784ea808f011c5dc82ef05d2)) (q (ReplayFast.packedGroup 6 0xb942878571072e068c2bc8fd11eca09ac7d389d31c9601fc5d483f90a321d1c13c8dcd041612f45ad816d0dda2b845d68285134214dc6a784070cbe196c20185eb01b207ac79283d91dd203ac76e854d07ae3bc424c8019026e3cec143403f976e2eec5da801d03462ebc61389d3176600fc422814b0f4216dc1fc80f1175e2edc5da8bbb04d6007401f89d30b6e01ca078cbbd02da011456c8adf01bb1cbc48b407397660a0c279805907f2056448b827906ee085407a85670322062c0ee8259084d00fe5d981590a8d00765db8bbb176a15bc0a580dd0e462ebc1e38383177a09ac79d83b51f6e353c4308603108a3f447b28fa713a619442c38bb717762ed42b7814b01ba1c8c5d783c707062ef413584111e760ed41fc8fb71e4a353c30188450af23f447b28fa71c4234e427f85810a161944769815904f2016448b81db09e6159c705826709ee0e5c01f84371a9e34e45d782e5005236ec2d4801d00e500fe70a8e290a5614641eb85bd0a9a0de40f7858502d236ec0cc8255033e03c401f80f88b0f161c2fa825515860e2c45b82290dce20244b083eb05e60db431b45879da6388427f8bb50b02142c14d850f0ae20e5c6e68f250af236ec10584031c5214ac28c83d70b7a15341bc8e0b070116162d48501000a03e22b7cbb501ba2eec1358fa71c4213fc2c0850b1da6392c1c885791fa22edc3a3807f04f20a6c28785711752146425084bc826f3d941da8f3b1e4a1e447978989026d12f67db8bbd1c963d941da8f3b1e4a0f5c2de854d03d6382c70a44a184f22d6c0b686ed15c2268432e8bad14161d62201cd3905362ebc1f78b910517357c6ae89150d52126206ecbaf09422eec1e38bb5176e052c00dc7a1176620bc18181db0cbe03745d9815904f201642798411039e0a2c00d840281bb03745de44a1976609e43a340dd96b603740f3447d908a1302135cbb7175e2ed40ba410f976e2ebc2f8810f07b1094e1358253179111a613c84f30b5203e221ec4a30a01106608b846c826f3d0c3508933118e04da14ecbbb123a0a721fbced30a9a24e42de43f586d20dac455856c836b12740da43f18546106423e404986060fe402443e782da149c0f1402187ce15d200ec01d004203e2114c2170f6e1b9c1e7407380ba08a410c8073176e17d43a943e789a211b2114cbb900ba08a410c405782b20b6402b881c878b0b640dc80d0836b3e9c7da8f2f03690e2e5db88cd07150ce60048376862f0f1c5de8b5b0bd617c410784070dd600b2039c0fd00e507b60f680730b610196032831706710f0e133855c877b016c31742879f6a3e9c16382868707101c2d641b59e8624e427381b4838f0e0c0e38218870b0fc41e2438381d6268a041c6d501050e066e68bb31b76082c0f7435980b60e021a1c723156a2b6c11e430188c611a42254095812a0e342c1888883df2e3443c8d39175e2e343e2850903de02f428042f7876a0d6214dc4ff087909765df8b5504b90a065df8b550b8d097648e85be83b709e41ce404d83b609e40264033806621545dd423387ee162c25041d98cfa12a20ebcbbf125e2e0450383c2836b262457586a11266231c7d486c11f723f2c2c341378b5e3ea428385cd0bb904b67e885f6812f2bac7e4850d0d4224cc4638fa906023ee404b40d596ea0352090cabd07e9039e17b8a48806b3e9c35085bb05c200d2071c91902a103867e8850c81bb1bac44240d5937e214c2e5403380661d9a041c5a1057e014203cc8070e1101d635e85f680a33e9c1f3403f81ba01e403a8442806700cc5dd8083177100ce5dc803304f20e7201acfa7177a3edc1da85ec80672eec42a86f1006a2ee401f8bb70066136416c834303ae086201fcb5b177600fc0be87a1170e233c0b6852703c62afc55a805113be27844d5879304f20a6c25e8b3f0ab62f2c32f823313d628dc51c8aa480a300fc4678b87177605f40b6852703c62ad455f8b5b12322d0c341804506a22b7c13c803f177626f41fc80590f4212f406a865f01ce0484402825d0bc21e4a01ac03f177624645de8c0b006a0a0409b8561177213cc1c1812f070a08141de813100a100d65dd803f12322ef460587a1177209e45de84f3036a0fe402c81bf097a035432f80e101c603940968b610aae15d409081d909a220341188034850f3cbc2b788c71e8616144c48aeb0d82141c14384dd1272175a07cc6f301f20862247c3cf0e96123c5224435886e10d22c3c5070b0d0f9e7d483e68b7b1a7c3c888c70b7917de2838fc90b0f161c16845ed8b5e19a22eecfc9050e161e28684dc87cf3e9c2c3879d0a1a137416883e70bb71b042d783b51f69175e499850d1f521e722e9cfa90b0d0afe7ac82be86030c0435f45cd86023ef22d7c8ff0d7d161e47f8fbc8b0b3d247af456f9e8e1a8a285c50b0d090aae15586848abb142c33a45079ffa1b4226ecffd0ccd033606682168247101c2b740bb8176048a013c979004d126e61c849a892b032424a40a58f5a02920ebc15903ad10e62d78bba86df1e9c1b741b58b0e06d214ec29d1775029e0538bae8207134408142f7841a0bda1e6c16108710b1e2c28bb8841b0b94283403f807e21545dd403f97720f341fc827902b2095c01f418996b60832014c029174900ee14083f900b200ea096cbbd058e13cc0c4812d00f910961eb86a082b7) (ReplayFast.packedGroup 6 0x3f2440d81551f5224cc7a18f2f093a3ba477840eb976a007400c8b090b261d1c13f8b0304f22ecc39f8bb7175e0f240758b07175e2a74546839503422eec24d87cf140503ae5da801d0b262ebc00c83c90e8e09fc5818b0915fe09e45d9873f16f62c1c05d40e7823a11b205dcbb7175e0f2c5dd849b016619444e9844f114a042c402855b156a1d4200cc01902ce00742c9839b177603ac5dc40839da62edc5dd8f2502ea15e42a68fa70b7900663ee8bb5175e2eec328801d01062df45ba89af176e271c00c8bbd0b26190c0b6823516b602ec5d98ae100fe1bb414288850c42206432d87630e6608843ff8785080e009c0ae87c715f102ee0ac856c81071f747258ed31c4213fc5da85810a160e4400e85930e8e09e414d850f09ee2ea428c8019177a2ecc3768ae11b9a09fc7b280831f4e3ed47e88bb7175e2eec79289d307ae2d6c0c388850cb6197414289bb0442114453e84071526244c2f580e91e761c5c42083f71b7611dc2da81ea813f15142d98afb1b76039a041cbb7176a05d45d740198fba392c76984ff176e00742c980f908222eec5da8019136a1c6c6dd82e50a1e15741c88baf0ca2274c4d78235135215e479d8f251f4e03d47748bb91fa2388427b85811752146454283d70d3e382c3a38e1504f209f413781eb1b9a3b74196820b1de21e4417080bb06d60da448182490792096404f8a9906e6049429d847b0aae0d1c04140bb977615e479d8f2508221fc420683750e1a152405d8082824b2fd45f18891163d020e1aa8477093a2e347978ae31e862cdc04140198fba3d9400e859301f22eec2bc8f3b1e4a3e9c07a8ee917723f447258bb51da62edc27f8e210b0201fc28583911c161d1c133827909ee373414d8ba91c2a146454284bd03d60f5c570816d16b61bb476e832d0d3e353c4d08ef10f22231c32d865d13120a14028862112663d0c797849d003214843bd8dba81f32ebc5da8175176d03d65d981590ad903765d7814b078e041a067c65b10122412059cbbb13a60682052cbbb0ca20a7204bc70d0b2d007600e8bb8809b2d6c3768861092d01165dd87ab07f629b201fc70d15ed00ee1d6820e806b0564026401d806a2ed401d8bbb003a2edc5d783d50f5e2c9c48e814b108a274c32882dd1122011439183f90ab205142cb849b153203ec305882f116e245c01f404587122ef201fc14712c100962b08411065e052c5d7884513a619442aa843f112229b431485970b862a2416785f1116e03ec11383f9004a0dc201dc035176e2eec5da814b175e211400e89d30ca2164401f8bbd02da00ec02284cb082e059c17681f50e3a22e40398235055e010c38985b9075a096445b81e704a616dc05280f50cbe251a022c03b007e2ef40a5816d14da2ebc613884513a6194411a83f9008a19dc05285b71532197c38889470606025c15d821b00b609ec3598bb3165a1c8c371883d0c4621940674097953208d4152404582da007c0228bb304f6072a01dc03f177a16445d7836d0076105c17684ad016601ca01dc14b064e089c0b6891f0a4e101c2d680451766157c01d403f8b22052c5d7884513a619442b08411065e14ec2aa8bf5112229b454485970b8617c454c81f701f6182c41c882f116e04341fc8147122e18ba01ac7dd003b2ebc5db8bbb176a007401a814b078e041a01acbb5003a1e9c5d78bb71776274c32888ef16aa284c2c8803f176601fc136874b006a0d3c4ac82850cfa23441af80f9043500d65da8bbb003a00d401f8bb30b22353c5aa87a700fe1d2c1368b27123a21cc5de83b504ca3edc7d38e4b1eca3cec7108d3909fe16042858ed307220a6c2878571175214642358fd10af22ebc5db89d30ca23c9411a83d70a020fbc0f58edd0a9a1e444c480971e863cbc06e849c81f3225c2c440dd9dd23bc201fc1590ad900d63d3840a803b2ed45d7801d006a00fc1f083af176500fe01a8417003a2ebc5db8bbb176a19442c7803f02ce132c321812504ca09245d9818709160a1403f8b1f00cd00fe5da803f006901ce0b384cb000e005a01ac01d04d62ebc5db8bbb176a309c4678035108a19fc3d083e106262ecc32184a907f2278406e859100e503765de83e7156a037201ac5910069006624e85210031007e0b682850705006669c8baf0032127400f81f8806b00745db88cf04d62ebc5dd89d3176a194407c89190c8612a44ef89e10e8e09e45d980350dda2d6c0b689a1050a256c1c181e302ba2ad4426810f967e178a07cc01d176e2ed45dd826b0e8e09fc13c8bb31232128401ac5791c4234e427f8bb50b02142c7698e4b07220a6c2878571175214645d98d4f1fa22ebc5db89d30ca23cec792823507ae382c70a81eb1dba15343c880351e863cbc2628ae30702067442885f515861c3c078c4950a0100765d78bb717762ed400e84170b1a0bb4075884502961e843988bb30e4621840d4867700cd00762c8801c80cf2ecc1328bbd15c2101c03340eb85da16345d78bb713a62ed432880eb176a00fa075c3af02ce09942658bb3177a005c570807f0dda001c157810f0346061c5ad8285110a196c124896f0916101a01fc58d075e09943a38bb3177a061c570827f16b61bb4442865b0cba0a143ac8a0b044100765da8baf003a00fc23e8bb5175e00fc7698e211a7213fc2c0850b176e2eec00e871b1b76)))) (q (q (q (ReplayFast.packedGroup 6 0x3b4c76e851f1c42160428583910a320e3434f87a9017a3e9c1038c09132a24643288bbd1f6e0ed420880351fa23c9417982cb0f220b8435e80450c8619445938b8116aa2be44ac81d912b62412022c50705a21d841fc84dd0a1a3f2457585bb1e863cbc2628ae301661c3402285f50e362144561838b0af60c22022c04507021234279805900ee2fe2059ce0b175e2a241628263085a0e02022c38102b20164022403f964e2e045aa857e8077006401f8bb6806b0bac01c401797762ed400c87a9002e08045df8b27123a1e7c5a883891779005e5d980190166081c6048bb5175e2eec3288bb713a61ea43b08017006a005c00c80b30ec22ecc1038c0902b209e402c80bb049e063c1f44035977a09e41fc8059009602ec0c48823076203ec14b4017803202cc7258bb309fe373c21a850f0ae22ea40188ed31dba147c2ae83910a320e347058c09176a160471080171fa210dc5d78bbb0ca22edc4e987a9119e00d45de8fb5097215e43218b5b017a3e9c6a7830304f20fe402c81890cbe208c1ce803b02ba2e340f38ae30756140c1988ee910121a8450c8599166e3cc427382e10d7a141c16884dd0a1a3f2457585bb1e763d0a075cb75184d03263b087730a7900d60598bb7119e00643b08bb302b22eec5da87a9175e13cc20880bd04f20fe402c8035085a0e7404f83e908de01dc0c58191089102f63288bb713a62cd437e873b0b4502ce5da88551775027e5d984f302b2076c0e74017976613bc0ac8019013e082410382eb002d027e5dd809f176a00643d48a970501027e5d984ef02b22eec5da80190f52027c104820705d6005e2658016813f2efc593825c805314040144097850a101c1588216810b061c5de8951008e3ba476e854d1de206d2033c67d051101166dd8d390a120e0448a8468807f011c56185b3176a00645db8d39175e011c01885f510a21c3c25180f1005100ee69c8baf0416230c21e8dba8073132c207887e803300645da40259a722ebc04f828b0a89006600c8855177500761068e28803300645da802500722edc00e803f0c062ebc422859317062eec32889d3029601145db8019176a2eec0a58039175e00ec5de40458ac2155429d832f17ea12140b7403f8072009400c801d176a10a4208841d083e2ee45de8ae10dc6047c0bc8603075a315c5db8045177a00fc5dd404590621882012c039176a00645db8025175e2eec0a5803a804b2ecc0228bbd17722ed400c8039019202dc5d78845003a164c5db8b8316ee2dfc0888bbb0ca2274c0a580250f42201c1e3806706da0dac1b4836502621f541fc8a3b0762097c305882d17c60f3c316814d0dba0d4c25982170cbe2cb41c58bdb12c5019e04b8538808b2ee400c8bb500722ecc208841d083e01145de83ad176e00fc5dd4045977a1e845dc83f900b2062201fcbaf108a19440b688b70586157c12f815a8073006400e8b831772019c5db8019176a00e45dd814b175e274c328801d082e21142c982ed004a00fc00e8593003200e420b8bbb06962edc5da8067004a2ef405e872305da2ebc4e98651108a20b4521836d06d60da40758baf17762edc4e98151055e001c20a403f8e362a64022803f01660db41b5836902a2021420a40b3895a02ca075cbaf0be207dc305810d06ad02f601c801d1766164c20b834b1771019e05e8067177102f601c801d082e164c5d9834b1771019e00c8861175e2edc5da801d00722eec1e387a10296105c2c987230696019a059cbaf016a02f43254039803200745d78bb5108a164c5db8bbb0ca2274c0a580b3177a05b453680391416101c21488b708e62a6401f4039816600e400c801d176a03ac00c883b003903ae5dc8bb716ee2dfc5de8bbb175e274c2db80ef02962e1c62b88450b2603ac5db8bbb175e1944422825f170e164c0e2855f017503ae5d98ae107f22ebc5dd865113a62a640758baf177619444e98a9901fa237c545815081d72aac47880f501d6054207ac3f917760d7c4e98ab511e205445418a8b165a1f542118091128d03ae1138326817701640ac8a9b08a502ce01c8019003a2e0c2c98bb717762ed40128bb8814b2eec2ad810e807300645da87a1003a2ebc4228593176e20c441d803908522eec32889d30b6e2a6401f874b06ea11ec1b68be280732ee400e8019106220ec5d78bb7176a2eec4e985b7108a194454c814b07f200e41b6874905e61ccc0a886a91122245c1148bb28073007400c883110762ebc5db8bb50b262e0c5dd89d30b6e21143288a9900721c341fc80ef02961e845c38a6f078218dc29c840d16c20ba4177841f177a084c10f874b0e66246c18b820f043624f40918a79028e06c42ef403f97760d7c4e986510e66086c01f84c880732eec4e986510f4200e43b1821b0286049c2f187fd06da0c3201ccbbb13a619440dd8c6b15ed006600c801d0b262b3a00cc01d003200e40528bb916062c142c98aa115220ebc132807f0651029601c801d153e00e400e80190b262ed40b3824904c62c245838aff16f602ea01cc019003a2e047e88b031612392c2c98bb50e8e09fc13c8bb30e7e03ac0af8039019e11ac5db83b51da6160469c84ff1c42142c1c882790536143c27b8ba90a323d945d78bbb1e4a0294059857907ae3e9c09584511f6e3cec34f88c70d7a353c1f781eb1dba15343c8898915d6) (ReplayFast.packedGroup 6 0x9f41b080290096114c28e804280970d3c5c089590cfa1c940594029977624745d78651002e0b641fc8a23164e1f743d3800d0a7a01fc13683610bc625e41ef82cd06de102c0338b7116f605841e48367089e06dc0288a29144220143c987b30c39007e5d78b27123a2ef400b8b8311ea021426c81ad09f2027a00dc029175d006600b8bbd007e2ee405a8055003e3f440068e4b176a16045d78bbb0ca215e479d8ee91e4a13fc1fc82d90fba382c7108a2304ce0f0c1d18ba905ce12dc1eb80151766373414d8e1503d60b1c0258bbb0af23cec02a8e4b09fe005c5de803f016a382c1338bb50b021f7471083a317523ba47928bb9001a005414d8e1503d60b1c3c88dcd17660f0c17384b707ae1a7c16c83f9175e288c00f8fd10ca23edc48c80191f4e0ed403a82e10e8e1af428382d109ba14347e48aeb0b763d0c7978315164608d4571801b04fa09bc03a84d9082200340b083650ad210343f883d107b60bfc18287690b361f6405b844280370f246a78bb31a722ebc0ce83810a021c3c00d404b80ce2a2c103801900ee012a05bc17f0ba900665dd857909fe382c133858107462ea47748f25058e1e441e182e7096e0f5c34f8baf166a05d418d889b07be0c546dd84771e5e082c7a18b8d0b762b8c1fe8bcd0daa006200ac01502b214f42b64055976a16045d78bbb016a15e479d801717723ba4792803f1f6e2ef469c84ff00aa3d9405b83f905b23f4405d8bb30536143c017855d14462a2c1b4836b001a14f403389030226028c7d383b5026a388430184f70962382c70a852b1c520b9c25b83d70b7a0b1c1bc8d4f0339028e5d788451776194459a80a301721f6c2638a988177015405a8bb9007e2ef400b84f300b200540dc83c50266055c13c853d077e07542b340b997762cd43c7405597762ed43d08919175e0f845d98bbd17720fe400b8337056e0b4c38680b5007e06e402a8430803316ec7db82bf003102de5dc82d908420e840b5816301a102d62c8803e8167179430382c0803f108400f409797762cd449188c8812b2eec1af8b351136117c2324085908a22b42604083976a19444eb84f4804b382c6dd82e51c2a00945da407797762cd43868747081a09bc13e8043177101d6006853d0546065a033c00d06ca114a025c01709b200fc5de8411076a3e9c3a3827d04de2ed47db8baf1eca3cec2de8fd102ce012c1718249079213841f9825905e21da407340558372173c1b2404389b230c4021800d07b610641b2405182122b4a025c16709a9011e5d788451776194431485c305a608fc1674045802e2ebc4e9849280870b641e88384807f2eec42a8bb4806b0c24014c5e90e2d007e16d8270803717d45618494803301445e782f700e9005e5dc801f003230245d78bb7002e007c5dd8bb5108a19444e98019046e0804103876101ba006c30183e10052290c1b6836507f2015441a84b48053006400b801f1e763d945da82010c063b4c27f8e0b0786099c27b8397040e08245d78845177619445db89d30f521c6c54c8dbb008e0b9476e82250a3e146404a804b046a013403b401b975e005c5dd8019003e08041e38bb7176a052c00d8019002e007c5d98029175e2edc00b8019003e1d841038209048208ac5da88451776194433f839303fa097c3b980c903b61c141b2894f053d00a65da8baf176e2eec3b08207108a194412f80ba803f2eec5df8bb5176e037400bc019002e08045dd88551769005e5db8baf008a17c42e080b9016a02dc5dd8e4b1da6388427f8bb50b02142c1c880170ca2274c00c8855132a30241038e0b04ce13dc5d48519003e3d943b08f2502ea0f5c01a86ed16b6353c22980291e760da4297853506ca146c10e8055007e0fe45db887b05420abc5fc846108ae0cd201fcfb500862eec5da8855003200d45db816d16b601143b087a9075e00fc13f84de80873f44041808509f619744d08306806b2ebc5da8017008a2eec42a801f1c963b4c71084ff0b02142c1c880191c16099c27b8ba90a323c941eb87611eca081c6048995017219446a7845300523cec29a8076803f2ed45d78643006a2edc00b8045119e2eec0b6828500ce101c4e9865108a22b84075891910aa17c400c8761007e007c52d8b7d136a2ad401d403f976a2ebc5dd8651176e274c0b38073049e0abc131804280772ebc54c83d9109a1ab405240359776392c7108bb50b0201142e08baf003221547058bb713a6353c7698017119e00ec76e80970f5200fc27f826709ee2ea428f850b072214641c685f1051a3e9c1038c09132a15e45de8fb7076a00d47e88f2505961a8479784e705c21af428382d109ba14347e48aeb0b763cec7a14097893a3ba4778403f919e190c5c0803f142a256450983090e4a0a22022c0451eca392c7698e2109fe2ed42c0850b0722005c5d78bbb0ca22edc4e980190f5221544ca8c09040e1d84705826709ee2ea428c8f2507ae353c025845307f23cec11a853506ca0154014807716b60624067873280ef2ef47db83b5006a3f4404140298f5234e45d78047006216cc2be8028808b2eec48c8bb5175e190c00b8651176e274c00c87a9008a1bb45ad816d019e0a141798733079e241404b85eb0cfa0b0402d83f9051d01165dd8579175e00645da80171e76392c27f88551c16099c27b8ba9176e274c4678d4f0076)) (q (ReplayFast.packedGroup 6 0x2df40528ad914be294a02ac919175e270400b89e3136e0b641a880dc807700ec5df859100762efc0048bb302b22eec00b8bb905b2015c13c80591852151c035839d040e14f41b28bb3129e022415186f30671014e2d080bd12720afa01dcbbb004a12e400a402580122ecc00b8bb900762efc2c8802480772eec00a810b177624745938015140e2d445768bb900122ecc00b802585b205642b6820700cd002600a802503ae16440044035830e00544598b5b175e194400b84d903a2127c1578491022202ba008c01506fe2ebc4e0830900362542004cbbb004a24645d789c1002a075c004885115c200ec3d4820100aa0dfc5ad8643019e004401a403b975e2eec01289c1001200541bf8643002200541bf8baf0c86266409089c103ae21443878ae10ca2005c52d89e309b226d400d871712a2033439b8187055e04441784035802a0dfc4cc8baf1382214432889e3136a006c54c84db12a100965dd8855002e1644012836d0ac60fe45dc4025802e16440048bb905b2114c1b4836b177600a42c88baf0e1e00545708651002e0034481853d0492091c2b680770332067c2288295129e0d841af80528023282401a8406801300445df8591177615e479d8017012e13640128011177e2ee4014800d09fe36ec172850f1a9e00547928e4b175e02ac3d48201040e0824018853d1c420e7c2b8894f05ae382c00082a316b6190c5d48009019e0a1406381e901ea1c3459984eb089a047401d8bbf00ea005a01dc03b0cfa0c24203837c8077005457086ed16b629a423b803f175e190c2c080011776246403f818d002a2d6c3768ae1175e2eec32884a502f60e9c53085e5007501fe5dd85791f4e005c2c18bbf1b763c946e6838115c602dc20d879105c20d9403f40f581ea00445df8bbb177200a401289190156005c006853d00022ebc1008643050a03e45d78bbb0ca2178c00a8b5b0dda09fc4d084510eca256c32640f98f5200545ad80cf0ca206ec23b8f250af23cec69c84ff1c9636ec172839f0062143c2b88ba9018e07a404b82a30b021bb4705820704120b5c4a78e2109b23e9c2c18d4f06ca022415c8487094a142457180b708361e44170807f1b9a00545d7839d1046148a043cb5b0dda1ea413f84510ac901fe00b85831a722ebc0448487010e2dac7a185bb021a0afc36a8ee900fd03d60088bbf177202ac03a801681571d1c07c80251776005c04b84d900222efc5dc8029001a00545708baf0ca209fc13c86ed16b6190c4d0865b01561c345998b2d021e0abc0888187050a13f41b28986815700543768b5b1342196c012803f175e190c13c827f177624640088bbf177200a457086510bc606ec4bc897d12b6257c0558bbb04ea00543768baf004a24640088bbf177200a4427800904fa09bc13f80f9012e005c0068ae1177e104400b84d9002a0b641fc8365129229bc44083d107b611d422e8575068a0d042ea805b03f502ae0c3860f01ea0a14055856a82231c34073841108ba1132087c65b007e2eec48c8ae10bf625ec4bc895f0ad61c9438f84071332187a07cc0251776005c04b84d900222efc5dc8029083e0f3408b874702722eec48c801515c22ebc328801704fe09e45ad8643007e268432d810f0e1a2ccc59684eb0602111c157818714d217ec14280f8821f04e400a8b5b1342196c5708baf177619442f1884f12be110c23183a7030e0a1422840f992f215aa07ac27504fe2ebc5dd8651037619f400a8679080e1bb41848285163e03d4228813d0435025e0128bbb00222efc5dc8029175e194400a80971232190c14280f8804b2eec0088bbf177200a400b858309fe36ec172850f1a9e00545708baf0ca23c947258f650b221f7416c83f91e7638841cf857100ce114c00c857916b61bb42c08ba9044e081c0b083f500ee09246e68e0b110a082c1c0865d004a2b8c06380b703d2106c3c8898907fa043c05c89830eb226ec065835a821f04344998f4316d63ba45b9410d9f4e02f2008c01117760054085cb27123a09ca008cbbb177200a45dc8bbb123a2ebc2b980108053005c5d789c106161644618401197762c9c00a80170b220b6425c87a708a614d41b583690a3a14c4014801081f7077c21940f9971e0caa07ac6c3064902f62e985db01660b4426e80bb017a0ed47da806281572dd42548a7f0155039e208832e813f3d944c48f3b013d02d61fe80e68023164426c8903088a0474008409f95d63d0c05d8933013e018c1688fc7016903c604f80b505a103ae542841b0f220b8435e80b305a2137405d8aeb131216ec7b28f43170e2dac7258b9881c3106c07040e78d8204b2070c6bd0f2202cc4c482d115d602ec26e408783a6021c76f829081bb10040f640d589e209dc11940d189fe10d414d40c98a0a08e42a040bd9f96038205dcfc901c102de76f851e816b3f445c240b39fa2141a04fcfd10a49021613f81c3077901fe1568bb8809b1e8402640798f6e048a03bc86100fd015603c8bb4807f2df401f405195820352025c2df176d010e00684d906ba084a01fcae50b49007e2088bb905b20fe427980590c8a0e3c17e82f905f605c41908ab10a7a0efc22c843b0c59006648c8a8a802b2eec5dc8bb50032007c00b8baf001a1e9c593803f123a194405a8bbd07f20b643ee801514462ecc26b81970a7a01fc3a3826d04de) (ReplayFast.packedGroup 6 0x2ee403a8bb7164e01cc25c8bbd170223bc2148045000626f4467803317661d84174871500ee104c10f808b12b211bc2f3860700f204e403e851517f20abc03387d6802325241e9807f0a7a065c15787d707762a0455a8abf12fa004403d407f80de095c02c8bb900ea2edc593846700e612e45de8b8111de10a40228003119e00cc5d9803f037e1c54126807704fa09bc3ec807b032e2fe460184130a2a1394268808b076d01ee5db89bd17660abc3eb83bb020a2ad455f8a7703fd01e62198a7707d501d62718bb880e72ee4233836f0eb60f740328bb680e3016c0a9406f90aa2eea035cbb707ba00dc16c812880cf29dc3be82a080cb00cc5d981b3027d017603d809101ad016629a83e480af2e0c3d788ad128101463d38807045a00cc5d9826d16aa09fc48283f917d501265dd88090b4e0f8a023c8711a9e382c0e94045804a090c0d0404386460e92012c025177500f60718bba8077163c0198bb30a22021c4084039976e1ce40a8402b97721704290802b08d61d8c2474035853637345d988c3003900be2c7803903921442016cd4f0a0a37345d982bd003b007443c8b568013092c00440299576095c4f980c10051003e2358ed30e721024774879109060454007402980662ecc57089f30dda0ccc5ad82490032092c3d48176804f22141a4865f01b214dc0f28084804b26f404940198e4e30b2006cbb30dda2edc561837f0019005e5ad86ed0cb6033c4d080a0802b3e9c235891301c100365db88cf137a005444b854f048a003200ac21b08e217ca006cbb703c20eea004c7650491001e5dd8007176a2efc00a8a070f4e1652003c009002e163c0038173067e2ee2003cbb9002e00240068167177600a416d8bb30b1e2ebc5da8651002a0fe400c8007177600242c7801705b60fe400c816700522ebc3288015040207d461485b9042a0f5412c80250cfe16dc20b80731172130c1578345117e094c07981cd0bf500965dd80150012163c61483d502ce080410a81f5002e0b6c00684cd073211e4215871d117222fa003cb5b0dda001c3218073004a0abc427853d16662cb403b810f1109001e5dd80090b1e005c16d83f9003200340b384cd00522ebc1cc847900ce0dac1b4842b040e098438e821509da001c45f80f7109e0cbc08b808c804b002400b83f1175d007e068851280370324289401190be0d8a007c989179e02d2004cbb5002a2ebc007864300120dfc5dc801a80132ee45d78009001e1e841f08bb3003e190c00a8b5b0cfe21145dd86511382246454c80250e56149c008840711661e0441582b30605009600b8bb90012003c00f8b87175e19fc16c84a908022114328803d07c22ecc0ac84d9002a078c0ed8917008a0c3c154401f975e0f845d98643002a005c07e88cf11b2235c5dc895108fe01e413f811d09b205643778bbb00b22ebc42280170ca200f41fc805d0551006e00a80090e32003c5c3899903c62adc2e28baf0cfe21145dd865103fa270448c8313095217a420089e113be0fb40528bb30d62245a008c72317662ee4395801503ae00445368001003500465d780170e462ecc5dc82d90e521cac2cf801503ae19fc00d85910021003e0048015001e2efc1ea8bba80232eec1b4841d0021006e00b81c503720b0a008c4ad008d003e0078bb30b2200245d78845002a005c5dd86510f4200445dc82d907f200a402c8453151606241b58369003619ec0778a99012a0d7c1b085fb0e1a0abc021401b976622ac02c8bbb00520fe400b82d904f22ebc00483c70ca20054203801b003e00941a881db00c9009600b82d900122ebc4228003153220e441d81db122e16ac357860b076217bc154401f977600a45d78651002e0d7c1b085fb0e1a0abc0214011802e003c5d9859117720b642298010803706f405c82168023015c16a400f801e005c2c88bbb124200bc5dc400f975e00245dd83c7002a2d6c37687a110c20f54328872315c216444228017001e19ec00d840701fa2ee4618802908a60044051836b06d222dc0c388b3032a007c24f85fb0c1218840bc835e801f2ebc0048bbb078e005437688610ca21c8c5708591108a005c007802517720b640148453014603bc1b58369076200b44558321044e081c01380a70196136407d8c0e805b00243918baf078e0054376886115c21ddc31080cb080e026c5cb8615008a1cd414c4027802a101c01a8216804b2a640148bb8801f2eec3918baf108a06a45bf801516b61bb43d0886107aa19445708591002e03f45498025004e2ee4618802908a6003c051836b06d2007c0164027975e211400a8ae10e462eec328886103522dfc07e8b77078e1bb43bb862101da2ee401480110b6e085c0c98195004e17ea012c0150dda2ebc07f8a990ef21e343c58082803700545d7867b0cee101c062400f87f22eec48b80fd0b2201242298369115605240378baf002e30c41ed8275073a0ffc01483f3040200541ea85b701de0ec447381710642253c00788b9067a071c2678071062100462c88017044e019a004c015175e2eec0048bb3004a00ec48c801b0cf22d6c0088051177101562a884e880a326ac181865f06f5006e0128bbb123200540048bb304f200ec0288baf10a22704328801b0efe2a641bf8b5b0c86101c0088999115e22cc0cd821b045a1b945dc805901b6293435886b300aa))) (q (q (ReplayFast.packedGroup 6 0x8ec036809d016202b419d86bb023207c43b484d1035d002e3ad825707f2052413a845302c2002a001cbbd00de10445dc8265076a3edc00b875b07ba3b4c5db82431eca3c945dd800d000200cc6e68bb30af2000c71086030b021e84155802b003a24746358e0b059213dc1cb8d4f10e22f0425d84af0a0a13241ba87551e761c3406780810a3207a4007873b1f4e007a007c5050eaa2eec2bc8ed3176e3c9410d889715ee34ec0ce83790a2e15343c8898907fa005455d800e803b2ef40378411001a00cc5d980010006180c5dc80170eb60f745db87a1005637342c08e2105562eec2bc8265076a3edc7698f651e4a01947d3801d1c160b2427b83971e76353c2828755010214640f4801f918e1af405982d109ba02ec57589890f22106c7748a84803b2ee400b875b07ba2edc00180331766000430180651f4e2ef40378411001a1e840158dcd0b0238841558bbb0af209941da8fb71da63d947928723170623bc02b8d3b003e13dc1cb8d4f10e200d425f85191c1606741bc854d084a231c35e8f3b003300d40ce83790a9a1e444c48aeb017603c47e3806312663d0c5b58ee90905000e0378bb90005005e5dd8019137a005c0068033176600043918919003a00cc6e68bbb003200046a7801b047215745dc84e31da61414438801707aa15e448c8bb3170e1c8c4f38fa7119e2b84792806f04ae023c1178bd1029209a40d38f3b0ac202a4574875d068608f47da84ad121e36ec55f83e31c162d0c2948ee90b32126418f810109120e5c0408699150a07a420d879105c21af405982d109ba02ec57585bb1e862dac24181d307c234ea00ec6030306182432d89c880332ee42718bb6802f2eec5dc806f0002005c0198bb307c200645de841104ca373469d801f09ee0a6c2c08e2105561e847db8f25001a180c004802b1a9e0af443884e3003a3b4c04083970a32382c0ce83790a9a00960128fa7177615e41da8f251e7607a43c882e10d7a02cc16884dd01762bac2dd8f4316d63ba42414025977605f44de88cf0e46041c0d08683051100662718bb6802f01bc5dc8003840209d40014011976e0184035400d800200cc4308bb2801701743ea4003837e2f0412b814902c20d941fc822f011e2ef4097856101aa104410282190a861394111809101320ee4044400180de2ee4008820700022f041b2400180de00445dc876108a62ee40378011040e08243b08025001600cc6e68e0b059213dc2c08e210556392c5d482e70f522eec2bc80031e76095c5d98bc107f2138c29e894f1da63c9400080890a3207a40178ae1002e00a45ad86ed1a9e3e9c00c8505006215343c88039055e225c0cb82b908ee00ec252800d00e20622006c2e11a9e00cc5d98ae11e4a3b4c2c08dcd001a11ac6dd8529171a3ba45718b3700aa1b5401e402f80de2ee400887611e4a2eec2bc8f3b1c96002c0198dcd1c160b2427b8ba90b02388415582e709c63b4c28c81e904122f044a7853d011225241e983f9040e00944de89190f5206fc001825717662ef47db802f076a20843f882af077625fc6a78505006215343c88043045a201c19d826d177a208415782b7011209fc1258c4b008224d4027865f04321fec02f8b61129a05045fa859b069a0604149403d9e86014a01ccb5b00de2ee44de89190f5200cc5d983bb12f225f44bd8087007208b4108825a80732ecc01f88cf007200f455a8abf0c12217c5e5404388d60112012cbb700960f7401b81851206010c2e84011800601bc5dc825700662ecc38a8899049a0f94537807716c20144019800300162ecc38a8f25177601bc12b83e5002229bc5b08077049a14446e685811c420aac0df85791e76392c5dc891907f2138c1378ed307220164570801700521bb430487770a6e18846a78fa71342244c282801b0cbe197427b80d91752037c28c85990aee07a403380e514de10342ba870d09a208c4255802480cf3ed41108407130e3ba4074870d1c1600943aa814f01d625a45a140598066373400585811c420aac7258bb900de095c1f28bb31776000c53780770022138c7698391049a09bc48c8f25013a2d8428881bf0af23cec5de8fb7076a10342ab8e0b06aa0b2427b8ba90a3207a46a785050eaa29242a68791008a201c37087f90cbe0164386825707ca1bfc2208387032e176420940599f4e0b8435e80b305a2137405d8aeb0b763d0c5b58ee9090501463ad83f908a61f540288ae10dda14dc4d0865f0fc21762028c08b04de2ee41fc83d3013a2d840198bb30e2a01bc0df8bbd0822155c3ec859b0aea134402884810272268432f865b0bb202b406c831d010a15dc2ea405189a20ad418c85d5020607ca022c581006614143aa8a491da63c942bc80091f4e0b8435e80b305a2137405d8aeb0b763d0c5b58ee9090500465dc84e3176d002e614806e80132aec44e8b3504ae24644de88cf0db2019417a400380de2ee412b80331766016400180110f4e0144004826d02ca01dc29e87610a660222001c06f00662ecc001806f1851000e3d38b55019e2eec001800b085214cc208871500ee2ca2005cbb900de095c02c800b0ec2114a005c06f04ae016403a8bb70f4e119c0198bb300ee18dc005401180de30a2001c06f04ae016403a8bb7164e2ee4233803317662e0401f84b9119e23bc5de8bc1008a0044037825700b2) (ReplayFast.packedGroup 5 0x3c301836906d6240c5dd836d17722ef45e0853d06ca094410a827d037e045c00983d300ca0024386802101cd002600982a7001e01bc00180010f4200345dc8bc106ca0f3409c83cf100a089c0088bbb00662ecc391800918ce29c40d1865d087220ec412852d0b962d644a1400980de000c0198bb30002003c301801106da004c0328fa707663d941b4836b12062ee45e08bbd1b9a353c00d8505080a160471082ab00123b4c1cb8365079a04e4391800d002a258408d8813022e09941da822710e23edc5dd85791e4a3cec12b85f3002e36ec69d802d008e0204063854d03d21e4446386bd013e0154705863c802701bc001836906d6240c019800917722f041b283cd02722ecc0008723001a00544b0811b022e00441138bbb04ae115400b80191eca00cc5d980010e4600340378003177600445dc8bc106ca0f3409c8015001211540098ed306d20dac6e68d4f00361414202800f0b02388415583971026046c2f98dbb0a522d5c0408519177a0994301836d0f421bd429e804908d63edc79283e11a76011c2a6802480333edc5de83b500662ecc0008723001a01bc0018bbb00222ee45e08365079a04e400a800908aa004c7d385791e763c94769836906d637346a7801b0a0a101400785811c420aac1cb8813023617cc6dd852916ae020428c81e9118e1af4132860306da1e8437a853d009211ac4388d3b1c16006200bc84513a619442f8813b0b3a1a92009c11b157622742e4854b021218ba004c06f00062ee45e08365022e0da429e836b12062ef408986f5002200cc5d98001001e180c5dd825700d2136400483e10aa60cec009401580de000c5dc8bc106ca0f3409c8117177a09941b4853d06d6240c089836d001a0044000800f0f421bd4024825107f200cc5d9860317761c8c12b835f0436001444b833b02a2030c15389d11396005429f84550e1a039c23d845b004e112c5bf8ae5171100565dd835f04362294002833b01850046037800300662ecc000800f0c062eec1b6800d0e462ee412b8bb707ba00dc3cc8011030618243768b5b009a196c1af89571162129c00a899b002e1292008cbb9176e01bc0018033176600041b4836b1206095c5de8bc1034a129c29e811307c2004200bc1c10bf500565dc8bb705b213645d382af00de104412b83dd00062eec01b879906da14fc05f85fb0e1a10bc00883f90751003e037800306d20dac12b809880170bbc5d98ae1043a0d64431400380662ecc0018ae11772005c3ad83d317760034000872300de095c1ea800f1772005c037800a801f180c0c187770c121bb4026865f00b618840028bc107f212ec06980d914de)) (q (ReplayFast.packedGroup 2 0x2ecc12b8bb900de0004391800d00060db41b583691776240c00786030f4200440048ae10306080c3bb86090dda2d6c026816d0c42197c02d835f079e0014458889700160fe406c880502a20eec29e836506760a9c4e889cb09a6045c0f8811308aa06ac2528aa916fe008a004c01100de000c0198bb30002) (ReplayFast.packedGroup 0 0x2ed400380010b2221545dd40018066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000804000008000004000000000000020085000000810200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000804000008000004000000000000020085000000810200084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000804000008000004000000000000020085000000810200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 52, 59, 84, 86, 91, 101, 158, 183, 206, 215, 235] 0x80000804000008000004000000000000020085000000810200084000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
