import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea354698c5)) (.fork (leaf 0xd619431823) (leaf 0x133836))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b43584d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba56d236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc70881)) (.fork (leaf 0x19a2444688b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12c828)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x115623444))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1288a0)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xee1d439853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xca58d240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x19222424809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1005f93f0)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be3646b857)) (.fork (leaf 0xd219422825) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4e899) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ee1dc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdfdb836e)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc357f23c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x72064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfb5ef25c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a432829) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb255d2b8)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14624c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39863) (leaf 0x140850))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd259d338)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722844c889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x105e04406)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe61ac31843) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1161ed)) (.fork (leaf 0xfe1dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdcdb2362)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1101df)) (.fork (leaf 0xfa1b42682d) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbf57723a)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x4e01c)) (.fork (leaf 0x19a2744680d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12d8aa)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21a433865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe7dc8250)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61dc39863) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xce595242)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff260)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c48821) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144858))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x108a0f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc6d8623e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14224446889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12f8ae)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb6565234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1922a444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xeedd63aa)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d632c5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd5da4346)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10960b264)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd619c31843) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfa1b43284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbd5732e4)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x5)) (.fork (leaf 0x15a2744888d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf4de2258)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee39c6b8c7)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe6dc6250)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x121812)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xda1341680d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1025fd260)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x14227c4e821) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021e43a859) (leaf 0x145e84286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe0dba372)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e639c718a3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc4d82302)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x11318f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfc5f13e0)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21e434865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb4561234)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15224444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xed5d3254)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd45a1246)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x15a29416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10760740c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1b434865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x114a27)) (.fork (leaf 0xfe1dc33857) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdedb624c)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846f8d9)) (.fork (leaf 0xe21bc2782f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc157b2f4)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x5b036)) (.fork (leaf 0x11218d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf8dea25a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21a433849) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc738e3)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x20220438861) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23a473869)) (.fork (leaf 0xee1cc31833) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x122894)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xee15c1b817)) (.fork (leaf 0x114197) (leaf 0x150870))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x131832)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce1dc37867) (leaf 0x114621440))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x17a2ec568ab)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe3dc037e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021c437869) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc8589310)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2744a893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xff5f725e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe21b43584d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb8569236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19623c45883) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf0dda256)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd7da8248)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10a60d264)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe619431823) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xda19426845)) (.fork (leaf 0x1be2844f81f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21dc39857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b43284d) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbc5712e0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e470881)) (.fork (leaf 0x19a2744688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf3de0258)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ee3cc5b8b3)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf61cc3585b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5250)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de39c63867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcb58f240)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14e86c))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1308b0)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be35c63897)) (.fork (leaf 0xea1b432825) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844f89d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021e43b869) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe05b9370)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc3d802fe)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x10d18f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xfbdf025c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a432849) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb355f2bc)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x112a23)) (.fork (leaf 0x18628c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12a8a4)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1e61ec39853) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb214424809) (leaf 0x123816)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x14227c1081f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x106e06262)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1a432863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4781f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xee1cc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0xe21bc3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc05792f0)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x5702e)) (.fork (leaf 0x10e18d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf7de825a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xd219c32829) (leaf 0x1378be))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3cc6b8d3)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x129822)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61dc39833) (leaf 0x13766727e))) (.fork (.fork (leaf 0x109147) (leaf 0xcf597242)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x103e00260)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x17a2d4568a5)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3a473867)) (.fork (leaf 0x10c16f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc758730c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfedf625e)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11b806)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023fc778df)) (.fork (leaf 0x15623445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12b8a6)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124818)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4b88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x109e0c264)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe619c31823) (leaf 0x10d613424))) (.fork (.fork (leaf 0x720dc19817) (leaf 0xa213c2684b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xda1942682d) (leaf 0x13b846))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11d80a)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf5de4258)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1101d9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac668cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021f42e83d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe75c7250)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61d439853) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcd593242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x102dfe260)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13583a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c22844f899) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e434839) (leaf 0x146685286))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12789e)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11f88e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x640a813024043084)) (.fork (leaf 0x12223c46889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xfcdf23e2)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d21a432829) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb5563234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0x15226444809) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xee5d5254)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d638c6586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd55a3246)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1328b4)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1a432845) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4768e9)) (.fork (leaf 0xee19c2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b736c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11e88c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6604c)) (.fork (leaf 0x13e2444788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12e8ac)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21a433849) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea5cd252)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf61cc31853) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd159b244)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x105603262)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23646a899)) (.fork (leaf 0xee19c23827) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1722dc5a8b3)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c1380)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce38c53867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x107145) (leaf 0x120890)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1322240c809)) (.fork (leaf 0x16a2744c895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf825e)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13a844))) (.fork (.fork (leaf 0x10b13d) (leaf 0xb956b236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023fc7e881)) (.fork (leaf 0x13a2444688b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf1ddc256)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439865) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2844f88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10ae0e264)) (leaf 0x1ea3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa34c62895)) (.fork (leaf 0xe619431843) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20230440841)) (.fork (leaf 0x17e2844f81f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc39867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12589a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbbd702de)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc60881)) (.fork (leaf 0x15a2744688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12c8a8)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235464859)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13683c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17e2ec5b8b3)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe5dc4250)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de39c638a7)) (.fork (leaf 0xee1d439833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xcad8e240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x130830)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1b432845) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x14227c4e891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe05b924c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc357f2fc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x73066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xfb5ef3dc)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d21c434865) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb2d5e2ba)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x18624c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a824)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc29833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd2d9e33a)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1422741081d)) (.fork (leaf 0x1b22844c889) (leaf 0x151872))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x106605262)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe61ac31823) (leaf 0x10e615266))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b324a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1141df)) (.fork (leaf 0xe21bc3584f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbfd782ee)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x4f01e)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf75e725a)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0xd219c32849) (leaf 0x13783e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1be36c6b8d3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc838e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61dc39853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xced96242)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e27c4b817) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff3fc)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee35c5b897)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10a16f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc758723e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x1a224446889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746689d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb6d66234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x11e23445883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x12b826)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd65a5348)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10960b414)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235462895)) (.fork (leaf 0xe619c31843) (leaf 0x10d613266))) (.fork (.fork (leaf 0x720dc19827) (leaf 0xee19c2b847)) (.fork (leaf 0x13e25c4781f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21dc2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdc5b124a)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1b43282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbdd742e6)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x85)) (.fork (leaf 0x19a2744888d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf55e3258)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba36c668cb)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3545a875)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc638a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xea1cc29833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x121892)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3345688d)) (.fork (leaf 0x1822844f899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1021e434859) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12781e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x11f80e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x11518f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xfcdf225c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21a432849) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb4d62234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10ea1b)) (.fork (leaf 0x19224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xeddd4254)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d638c658ab)) (.fork (leaf 0x1e61cc31833) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd4da2246)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x132834)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1a432845) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4778ed)) (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b724c)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846f8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x13c848))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11e80c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x5d03a)) (.fork (leaf 0x11518d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf95eb25a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21a433829) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb0d5a2b2)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12622c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x4207c0e81b)) (.fork (leaf 0x115197) (leaf 0x1508f0))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1318b2)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1da3ac568ab)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23d4798d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c124e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021c437851) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x120810)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12222408809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f73ec)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b435865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xb8d6a236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf15db256)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c4b81f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x10a60d418)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3646a895)) (.fork (leaf 0xe61ac33863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbe15c27847)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21b43282d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbcd722e2)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c460881)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf45e1258)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646a859)) (.fork (leaf 0x398370680ce18823026) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba354668c5)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de39c53867)) (.fork (leaf 0xf61d439853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xcbd9031e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x10815d) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be35c63857)) (.fork (leaf 0xea19422825) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021e43a869) (leaf 0x145683504))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe0dba24c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc4581300)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2102202402803004)) (.fork (leaf 0x11018f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfbdf03de)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a432829) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11a804)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13224444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xecdd2254)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd216424809) (leaf 0x123896)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xda19416825)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10aa13) (leaf 0x107607262)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd219431825) (leaf 0x134838))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xd219c32863)) (.fork (leaf 0x1be27c4781f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac7386f)) (.fork (leaf 0xee1cc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12689c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0xe21bc3382f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x5a034)) (.fork (leaf 0x10f18d) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xf85e925a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21a433865) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de3ac738e3)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1298a2)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x122814)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d197) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e003fe)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce19c31827) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ee39c5b8a7)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf37c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c43786d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc7d8830e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x14620c11803)) (.fork (leaf 0x16a2744a893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfedf63ea)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b435865) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb7d68236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023fc778bf)) (.fork (leaf 0x15623c45883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf05d9256)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124898)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f897) (leaf 0x153876))) (.fork (.fork (leaf 0xce19431843) (leaf 0x109e0c416)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1c61cc33863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdcdb224a)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10d1df)) (.fork (leaf 0x1da1b43284d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11d88a)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x87)) (.fork (leaf 0x15a2744680d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12d82a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21a433865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe75c738c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61d439833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcdd94242)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4c821) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc658523e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224447889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12f82e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d61b435863) (leaf 0x139842))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb5d64234)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f4768bd)) (.fork (leaf 0x19226444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xee5d53a8)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xea1a432825) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c440871)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdfdb824c)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc2d7e23c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6704e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfadee25c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21a433829) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x18622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xeadce252)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc31833) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722644a889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x105e04262)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23646a859)) (.fork (leaf 0x1ce19c23827) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x17a2ec5a8b3)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x128820)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc9d8c240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x15222414809)) (.fork (leaf 0x1aa2744c895) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb9d6c236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc78881)) (.fork (leaf 0x15a2444688b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf25dd256)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1d439865) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd95ab248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f88f) (leaf 0x154878))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ae0e41a)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ca1cac29501f903de4c989d301ed022604485d313250dd66828d1886e735b40f48d6e86d737ec1b5437193260a3c07b436f880e13ba1b6c99f09420cca19fc33f1c090dae19f8e0286d30f744cf436792a625344d8413782be04da104c209132e0d9638186fe868b197438186f68687265425082fa868336a422b8daa867f37fc0fb8e00866f21bc4448336867b126c4d142f585ea24b219bc7ab10b10c963fa8324865b1b0c36081aa865717a44c84329933607f412e43258fe606aa0eac1d5132904c60988153036504de09b81aa864726443a083128643266c33e873084c309844cd425d84ba266a18ec4471416112218dc7f703550c663d588f6862f0cdc4cf426784ce266a18ac4f313490c4e4c8886f0bd10c464ac86f4861f06fc35b86510c990c360a884408617250c4974309837e194433c864c860f099c4fe826085f7073c4ca42f98e861d244d842f7926a269217ac8a7115206aa179c3f509f50bc62f6899085d720cc17542ef86c60d940cd42ed82ce2054175c83703650b9e2f8899085cb040408181b085c7145c27742e18fb61f7c0d542df89de0b761af835d0335059e408816710290b6e7108e30845b08b463d42d9845a31e216bc22d18ed0b561168c7485a708b4639420d841a2e32168c20d17150ae61068b88856f08345c342b5841a2e1210ec21d16fd0abe10e8b7c855b08745bd42ab843a2de2154c21d16ed087e10f8b60854f087c5af42a5843e2d72150c21f16b50a7e10f8b58852f002c5a84227844e2bfa146c22715f90a161138afa84ff089c57c4117822e2b7a110c221159d09ce1108acc8447088c560421384462afa107cab1041e084c5514259841e2a7a12ac98f0b45093e4c9808704930f6c079423b86b2066a11cc2cf065d08d60de85bb0fca16d2119c0f7132508c66468c8f045f0b444cf422d98de0004638422b83962652114c9950096267a112c8ab115a06aa10fcb55037e2d5a10ecb7316ea05564ca81550cc2268a10ccb6313d22d92108cb8f172206244ca420d9702079c5c1420b96822cfc58a89e3162d002e581800b0436089c59d820b15de2bfc587800b044e045c59d820b167a2c8c5928b15162e2c2c57e822915d9082e5968b2b15ca275c573400b845608b41138b0104362bcc1128ae304422b5410f820d0422086410e820b001638bc7168a648017002c539420b84162a0210ec21d1515086610c8a9884230844554420d841a2ae210fc21f158d08b65818b128457089c10d8117164e2ca458a8b1716062c3c57f8af104532b7c56b89d115b1083e1078a8d03762a3a107c20f1521089e57a81e315ed086e08b822515c1045e11382290436084c1078ab3156a2ab45508aa3153a2a4408b8a8e8453088c561422784422b42112c2250446087c562422584422b4a111cabb00062af2110cac9037a2b2a10fc20d04362ada106c211041a2a9a108c21904222a5a10cc21d04322a2210ec21d043e38b47158a62843f002c538421d841629fa10dc20d04262a92106c211041a2a52108c21904222a1a10cc219043638ac7148a608437002c5374219841629f2109c20d041e2a4a106c211041a2a12108c211042638a47138a5e8427002c5364211841629ea107c20d1506083c1088e251c46296a108c00b14d1083e1058a76841b08341078e271c4a2972107c00b14d5083653c820b931a29d2005c98914cd00260048a25001507fe0048a23001507de0048a21001507c60048a1f001507a60048a150015001e0048a030015001600289c1000d079e00289bf000d078e00289bd000d000e00289bb000d000600089b9000506fe00089b7000506f600089b5000506ee00089b3000506ce4c7898b135906c64c68989135506ae4c5898f1351066e4c4898d134d063e0058985001106364bc800a831725d400541839136002a0bcc899001505a63d1800682cf1e7c00341658f3a001a0b1c79b000d05863cb800682bf1dd4001415d8ee2000a0adc76d00150566339800682af19c400341538cde001a0a7c66b000d050e3348006826f192400141338bc6001a098c5e1000d04be2ee8006825b16cc003412b8b62001a094c5af000d049e2d68006823b15dc00141198aea000a08bc573000503c60038571000903be003856f000903ae003856b0009038e00385690009038600385670009037e00185650001037600185630001035e00185610001033e001855f00010336001855d0001032e001855b000103162a9800881871544004409f8a9a002204ec52b0011026e29480088133149c00440978a4a002204ac4b90011024e25b800881230fbc004408f87da0022046c3eb0011022e173800480ef0b94002407585c60012037c2e1000901b616f800480d70b6c002406985b20012033c2d7000901960b3800480c30574002405f82b2001202ec12d0001016e04f800480b302740024057812a001202ac0930009014e048800480a3023c002404f811a0012020c06b000100f603080048073017c002403780ba001201ac05b000900c602b8004805f01540024027809e0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12e4657422d845a0aac2728c5e8557130463642a185b20a842728c5c85431304635427f85ae09fc2728c5a84ff1304634427385aa09cc2728c5884e71304633425984b20ae41118b6b055909661088b968427084c15b82ab05422da2109c2111729073e13f81cf096609cc1098259098913866ab886d1aa90b7e4d2851305bd137e6988d3308fa138225ec9a30a26137a248c001092104d60df83f9027604d2244c1bd091112560df8181029a04d222cc1bd0b6908260fe820886c326941b082e2868f12540f88459068e12f224fc37d14160dfa1e9c6b10469002624f800907a615042ab459f870227541bd426393360e8c4fa826289ef265c36e8a310db505ae0f38455028e076409e816a89e7269427b8a1309e513e64d284f913fa13ca07bc0f701f5166e27b89a489df13bc4d2459989f22692220c4411345165e36c89968b2b1b5c4cb45938dba265a2c7c0010eed162646989a28b0707dc4b4457d9192268a2bdc8d11345153e0ff854e81d303a44c845798bd226422bbc5eb132115d6397899a8ae71cac4cd457183c6179a158c001056115be3e5899c8adb1f244ce442b885626822b5c1bf02690fc60f483f08ad3079c33a4071837a01c2076c0ed13210396072899081cf039c4c84029837600a20e8c1d113290ba600282e8886710cc4d0442f885e2682216c42d134110c621889a08887110c4d1444b8896268a224c449134507360e6899480c7000c0314567837e1932151c00705450cc6198899e8acb1f144ce456383fe25c219cc339133d0cbe197899e8ac324c44d2455f926a26922aec00912f5156e49689a48ab31cc44cd45558daa265a2a9c9371349154649989a48a9b24bc4d240f581ea264a079c0f3132513c627889a48a87098c4cd426584ca266a183c307133514e630f89928a6306f42da452f8e5a266a22ec72913350a960048556850b116422e89ae84470a941428b4916962d0459f820b0a5e0a145a4820b167e2d045a58629165a2cc458d8b03044514be4c8810916562cc458d8b0304450a16142852f0a620a145818223163a2c1413f81cf096609cc10984c504b22a6c4e38a9c8a630a1458b8b1b1606088a297cb1516362c0c111452d85fe0c140cd4479934a255c35f84788a5702e405a819a8a53264439d85c305e1149e42a8a4b10b514964ca814503b20752200c401033503e607c89928a4320f442289b08667267c1978333058600e40d8451b91f6293447944c5898a2aba1e0c3c11be914461e08df2850b0a1459b44b389662b6a0e7c1cf15d1142e3e3899c8a0f265c38286d88a03373c48b8dd089eb078c2e088490bcd13ae60b87091831050e4cb87030dba050c37e44e99a6220e469943e185260f8430c80f482bb215c0ae881089cf1ed4180885689cb31541498c5289c7309460b8c1913fd138641f89b089bf0b3c22544d78176152413441d383a6265226ac2930eae26544c984a7009608aa269c14d1329133e41a883113610c462e88310899b12840b9847489931ebc2c387c4853719e434081aa85270a4c264829b132913263ae89928527266c14987611325131e4cd826f0745097e4cd826f04be1116103820503350cd619a899e88771a0c34281aa852f11144d1421f894e10ea10ec1bb0af5086e32e87030df108663f287e1035503f64c9823313aa03f2106cce106a6338a08bc859149e2152005c219098e083410e822116e2087c0058b03022e2c2c14b820b163d002e14b820b04362c8c59c800b16a5131e1088b9a84332eb45d584c704322e72263c22116da0abc16882a784222e62110c2a7098e0a1459c822104362c92263cb4f050a2cd45958b2d169a2d044f28b3e850b08845908b030447083c5834221841e045c586420f850a131c26482210446131410744c989662b72263c1cf15d513164cf8995155a013455544c198c2001c63144bb9936001464e44b999521ed465544b79ac20da46b144679b8a0fbc6e343c1878237c42338dee87830f044d2428d9c2207fc70942279c32002470d421b822e2c4411381cf04362bba08bc28d096e12cc08b44b7839e2bb2259cad7132e171456c4211971e08444cd86871721125e4ca81dd007e0bea0e7cae501122b9a0e5cb3f168218f431b81b280bf26540e5805f039d124e0f181b089230b2417f82b0891f21d443889b0891b119c49084f888c736a42318daa89131fac2dc85b4890b265c4a186d6829f265c0a781430dad120e3698996890301fc0d8447d9a62211c6994479934a24b4528893484770d5411d44678a022682230c4f51349111e4d28955113e24b2035c37700d60df221dc2cf088110e631181b2885317bc4c8442588a611540d84413815202b40cd4411882610440cd44218fa21f5c0d9441b8c6a26c2204c843109206ca1fdc9a108120fec479440991e622944d143ef921626721f6c99b051e0fae0b7830687d3268c163845307cf112c4f6844486db26544cf836d09420d0c19781cb00d2017c0d8431b8ff20c6a1f2c99b0cee1b1439543dd8f4e06aa1e6c7f70f4e215a1e1c7f910ad0f066f789451be10ef646a88db13610eee45188a103550ede199899e875b2f245ef43a5932217e42f740fb81f6264a1d1c25f13350e8623489ae873f26540ea89ed05f50e766ec81f11bb50e6e4fc825e8653266c1448328873336a46d588e111c6)) (q (ReplayFast.packedGroup 6 0x19ce339856e8ec30d240d8475d88ee26ba36ac99b05121b523adcda30c3e1b043aacdb11b660d046cb8d9c8ea71dec2c7474f9b3a36b20f5cbc303d62f123a4c9a3028e115418e4743836a049239bc9970e0a170410947318d720f9a397cd111a4a34e2109c9970b2a28d42cb420f8b961bd2105c20f0416084a396c28d0076073a395c16f0e351c9e5e181e117891c8e69883931a651c6e0d88643089300cc092429793460a5c50484488e33264c04380f2857718ac4c482ba8e2f0a9c16847158a3e144c2a8471397da2fd2388c22f07011c3e14782608e1b22ac38544099a62102469942cd859a1102385c77d0b1d1bce18182fd033507ee0fc81fb03351bbe4cd826f02de0982376c9a31b320d0430b8da11b621b02375cc7d0c5631fa35cc4510d711b3e30385d30c16353430682d70d9d1ba604483768db71c0436d46e78dce268a339ca2b0ad90486381867282372d0459f811b024206c2373c2cd07cd1b7636e8992894b0a4425282a48dbb0a3c07946db8e0e26c2039cd291a7901c603980708db334f46a646d793360a3c36ac18704b91b4e0248656812b02544d746d1853623d2367c6171b021b04365cd8f0d9336846d844a99b9e12a46e846c18b6212dc19f8511054e0dac16846b58d6a266a35cc44f135d1ad613783ec8d471c140d946a1852226ba34dc30305fa111234cc9090a151a5e2dd85308d2b1c1437d4693800206aa348c5b70a61150e4cd825d13e6150a347c77d025916062c0821c825b1594096856e8d0f162c31184288cff0bac0d9877f102d19ee23f84cc8cef264443b858d1322170c3a3857884db266c1368281060d02be4c886210b7a0bc2055c0ab015e066a33ac7390cd61cca339c65d0df9148e0fe85228353240447e41258346279c0d44123824a048c4d7467188ba28e42ba466f8b0a0872336c3d1014e0ed2335c67b0cee06aa334c58704390fe61fc83f70335199e45789a5081f103c45289a28ccb26442df862105e10d9632e83648cc71ce4330c67d0e6519662e387050c5b1bfc51b86fa8a4702c431644018a2e148c2ad43ff87fe100232bc02d015e05c40144655827a069a326c9a50a2e13bc101c2030402066a325c7530e6a15d2324c16f02ea1172323c26f04f215d2322c19b02761014100814b829615aa206c40d0816066a0cfc19f13e20682321c1d903ba06c231ec0bb07a20ed2316c28904de05bc13443e787ce268a315c7811339174e69f8d251a123442284c9a308a2142422545b59b12366a16acd7d1ab20b522d7cd351a8d16b66868d268b57343469045a999ce33f22d3ccbd19a1130665e8cd68973130425c45a5983a30ca2d1cc1d187116862338c068aaf2fc4603454197e2303215ac2b517bd08461088bba89cb2e845dd44bb84222ed2169cba117690aae13985af1a6d09ce13985ad1a4509ce13985ab1a1d09ce11885a719fd08c611884e519d108c611884bb19a508c6118827305560b4c6424231846232fa139c4c504e6169462544c5898a168c61a44c58962168460f44b188ce155c604446788ce15045f94467856a13145f042b585520ad45e542a984220aa45db4211853e08445d143c186d2223216dc7f50b6e06f435c85cd0b6907fe3a481ff10ea24344a48970853b24642d4427d853a09f215ec4b10579083e10785d28427083c598821308ce2d1a14fc20f053e0b6c599439d873a0f022d9c39d0b6516c62d885b28c3f369c6db461d9b4a36da30dcda71b69185e6d28db48c2b360c6ca460d9b06364a305cd5105b1181e6978d428beb34b46a145f19a5e35022f7cd2d1a8117b66828d1a8bd7341c68c45e999ba33ca2f3ccdf19e5179666f8cf48bc70ae4664422d987e08b22f0cc410459177e60a8c288bbb304c61445db982a30aa2eccbe717f9175e5f48bfe8017002c5eb45d580162f522e9cb31053d083e2e9820f1611174e5828b1c844f382411342d19c0e089a157ce091c190a9e7038e0c844308845df425984422ef2005c22100162f02111c259174908862e982a705a20abc111822116dd174e12c8ba88b8b09645d342279c16089a19fcdfd067d0f066f683c08b6737ac1e045119bce14421cecdc3073916c66e0839c896736fc25944b79b7a12ca16ccd5f05b10b5e6ae82d686e7356c1b984b71acd0dce1b98d728b5f347c2d6cd0b0b5733ec2d3cce509cb333c25dc23119750ae664582b8856f322415b42ad990e0ab225ccc83055508c616984b9097632041188c90897712ec64f44b9897232b2116cc5104590a8662782a084ff313413f44c1989209ca169c5a505a6130462384e518ad13062608c648b4b30c42d1cc1b0b4330142abcbef0a832f74262cbc7056b2ecc154c211173d0a7e5a282128423119c10882b505522d9c5a1829e842308445c94467965e0b6e5828b18839f2a740e7428d9536073a113c2db044e0a3470b4227844e387a16dc2db08ce0a3470a4467844e38721cec39d1bae119c6e6439d873a3782259c4b31baa119c6e544b3873a377a16cc2d9096e35aa16cc3731aed0b5e16b84b71ad10b5e1b98d7485ab0b5425b8d6485ab0dcc6b842b985720b541188c9885ab12ec65342b9897232d215bc2b7057208c464b42b98976329215bc4b919650ab615682b70462325215bc4bb19450ab625c8cb085570aac156823119250ab625d8ca08557) (q (ReplayFast.packedGroup 6 0x1daa48dc9430aa12466359854c922f26942a384f0919f233c6c749119a9a0b5a0c2c185009200a2487c9a50fba250c355878492171f74485490d817e066a2b1c9490ac5242e11289068b27193c3818592920f250c388c6ab0e21240e06681aa8f13100c202819a8907265c241855489ab16ec26a40cd81ae0334353878891ff02cc05b819a91f3264c07c89cb01f5182e305860c91df1eac4ce4787814605c43c340ed805a03b2465c8c9119626ba15ac2a9056a0eb43938bae809b01344ca48eb9a7223a64148d4906e51d763ae84e68c53042c314899291cf264c025837091cb1d5c39946bb8d7a1aec0d5401f8042007c5a08b3f0236042c4c887ed132523563f3886b10ad234e3ab899291a314bc5218572919f209c36ccd290db20b5a466c3410732268a465cce10b5e338a464cce319c20d344cf4351869a0d444d745af86a2267a16ac5af05a923164c983db009603ea45ac99b0f621ecc45481ab0d7615ca457c9af0932077c17d48a98f6210ea1eec7ad07b9229e4d284f11422166a452c683114623ca44ec86b10c1226e0848637132122664a58996912f20e44c84149934611540a482968d231aa42e786908eb71d6c581820b165a2cac3f680a5162a0a7a3adc991162e2c0c3ad48958b6e1aa426a489185c21a5a241ca3d0905223e03b81b0911b30042758c0b184122264c88b170eb521ee25b86cb904e1b2a3f8cdb1096d1d76433899c89ab1fc42e7853089a7134c26a4285820a041c14282e488f711ec3ae44e3984e138c6008c0a8f93219c3f187c9079a06aa43cc26513ba097243ac0b700511f1e3f187c690e71f8c438c86b10ad0e86617825b18590bd635582f483eb36a46d584630741068e13781a283e707cc0fa89ae908b115c23589a3036223844224869904e363a431c2cf0b3d1e3e07989db01e91c464ac893886f70df4503837a86db1e3c3884343908e160a01ec99506da267c4ca804309420edc01e834290ab1cec2e1857890a71acc4a18938909f1afc4ab8938909b000c1c681b0909705342204845800606ca41ec78f0b1d20ee4ca81d11396074a41cc86f10ad0db6025836c804f009c07e4837811203ea338c99b05261afc338483585261bf2419c29504550c8e4c8858d06451cfe09f81a48adf1ce439f81a282d308cc02880f2827f04fc4d040e78ade04b40b481b281cb264c080807d01f1015e072805701cd0b8e4d281fd05c510e63108438906321bc42c4775820a041c4d7408b811606c2026c04d133d05ee0bd81a085eb26944ab82f48eb7082c14f879716551b3e0f381b28a03250c3ba428d93420a343ad44e1851a13842808cf11a0633ac367422389522ec44ca8b9d0e4e088c5dc8bcc8ddb0a3437646c1851a1b02305c4e10c150b5628084e105a90dce27083728b8b12a42e244b98dd612e2156c6eb05590ade37582b68bc71bac2f1425989520962416c4a9044508460e784a90421088625482208b4312a40e785a0896312a40e784b084e7073c37584a904e508c60e784a90dd608c467e44bb839e12a425d44c58952073c26242b58952073c15a42a98952073c154429f8952073c14f420b8952073c10544678952073c2338c0c8bb3002c2ec45d78016175a2d8c28d0b610e76146839c8b670a342d944b3851a12ca25bc28d096d185628086148c1b140430642d789c20b5a16cc4e11aa60b62414c5011afd209e2808d80904b06040c2819a9047266c13289e104cd20860d5880d0efa204240fc2cf06ed2076137817d0341204e4098a47102920363f487eb0355201e3fe806f0361201647785728ee721ac3b943218d7e0c823fec387071e26ba3fbc9a50d7e25642ad47ed968218a459f47d19336061c3e7c28904c91f360e784a917620ad23e5c86b10ad1f263d687c790ce215a2bfc59d0afe08723e2cccd19e21f0e66a8cb719811f0628084e11b0e26846668cc319aa33c46818d151a5234f46a682d71b02363c3dd8d8b1afe0dcc6a48d391a4a344468087bd99da32dc2d347bb851a368c3aa861f0b6612dc37bc33f0a220dac3d246f58dee28f437a47b78a921172107c7570d7a083a356c6ad132d1b4648486d08e5b1c142e386f88bab0da4197400b895217540058727175d002e12c800a8a0335e43338d7a895326845b1813f16c90a3628089a3095226520e7c99d039e1cb44c8859105191e9670782268f47172c29840e980a2013c07447a1814a05ec0234165933a161c26481650a150bde4d28957113e0bda3cfc17d093611d23cec17b0f0d087e10f89a28f37061c0c488f48cab076432a46b59336029435a479992ae227c49c47798ef21e2c2c747979682042459f40d193260da44cd8795051e00a41b880d104c1058e0b1857a8f2b01244cf47938162215a3c8c2cf079e0e023c4c1ab0776197c1844047808e1e1e01680288f0b26944ac85508f07256428f83808f032644311858b0d0e15de51685768d2b171c34a477b8c4a189c4d84777933a1f3c480856e8d0f1a1c4c847758c561dce2e188108ee3127423a476f933a15b42b7859107de068222cc5cb08b11db64c886250e8a0b9a3b5c50b02ca15923b4c59102f600a23b3c995009226542538151030a08aa3b2c99b0e9a05bc13041538aaa054c2cb457d85960ac2038c07900e1058e0b1857c8ec7141427e84fa8d9f340468b8d290d9d) (ReplayFast.packedGroup 6 0x1162130c99b04d60a041304717896616cc288833f06d61c5a248c2dd092125be6cb8d9d12dd2736288836a938313f427f89ae92b7226421547b38fb222143d949538b8619dc4f781a08bd7254c4e685ea8f4b27343d24045939a011215ac9c116060ad20e7c95313822c0c0e747bb939a1eea270c953139a13823e0c9cd12a61f023e6c9c116061f32376c9cd0dd91b064e686c08b53254c2d445ed92a617b21bac95306e9084658182108b432c0c4e085a089632c0c4e084b084e7254c4e08b0312b609ca25dcb030975131658189c109890aa658182a884172c0c10543ad93820eb2233c9c11606119a2ecc9c10bb1002e4e0800b17ce2ffa19fc9cd067d0dae4e6836a93ff254c68049fb93822f924fac9c117c527ce4a98d0293df21dc2c8857893d7268c2c5858503660eec0b149e9934a13f4282859893cb10e42f942ed82a60bb2098c16702611a8e38186a293c721ac42b407b80f603d22b5c13b0ad5278605d857492d7165c27b889912d502562178095013310ac04c842e812f26844d284fd0b32025c21942319382254c5818ccd04611bde4e685b30ded16062ce858093bf155c4eec5a304fd275e12d80b1015202b44d083f904a627744ce8799134a144c4eb49dd8f5626724edc3ef11e927663d589d68cc71d5c3528662911f016401c888e87b30f6415249d790ce1f1c42b87e709dd275620f844c93a726943f1891a93a309bc1f789a10caa1caa4e6c9cd134637dc4b18df8939b37dc28f8df88baf27045f285d689c7304427149cb82620b9a4e4c9a5113e157a173c2f114520b9a4e3c5490ae527160ba8994826315540988596829704ec0a549a78efe269a4e0cbd90d5a2f6a4dfc9a506ae145c4c5c9a5131613ba4dec11101e900de01b81b0937736b46928d9d126734e449945538a92154a4dcc8691b4126de2d284b88e9f12cc474874e936b16ac16a428b93360a2c05d85429367190c09e81a491132c0c4c98b2d0f2e0aa214fcb03053e22224b8cbf7181625c24d6c8671357086442b49a9905233624d3c8770b86203a4ccc91110f5263e3d487af035526360cd8085810a0dda4c5ca1908c1262635786b103550a7e14f820b0fda2cb2425c867103110364d1840d059e212a4c3c40d0929210e3418566872701f41c9417b805a05ea160c38d10860b024c2c715065915b601d856c893f09fc6108c3687270e4c24f493391d2362a375c9850ab512a609f81a086e7141c49942ab8b86261a0e7c95b06e612a437581cf0556352a13fc95b04fd12e64ad84b88543256c15045e192b61782116c95b045908c64ad8230930f250c40849859482154a367c86f10c10b0636781b0851b0b04158404592420a346c38d8a805302e4022802880c3268c16784bd00c211024c1c86f10ad1b564cd85470da926060a8844c80ab0e0402a837692ff144c28f855e92fb01243b4497b932221dc2c685788d9726944a187dd0ac117ae6608cdb12f2179468185eb1a2a17bc694860b1a7a185c48886cb0d8125e666d87c4861726943f1830a92ef264c02586dc92eb1cec39947a59a2234ac303860b0c2e16c419f87a506d6144425b8db11b4221a448889739a7a174c2748d1c8e27309427184eb0e2520d64c9804b01f90e6e130839b10691f4639184090006109236ac99b0fa2277436a497198462fac2ab496f9b5e361c2da496d9b5236ac471884490bb3384671820d0ec11eb60d587ad10b925ae09f842a92d3018422549678f56219c42b474f9b161d3a4b2cce10842338a4aec99f094e012c19747998f561f1a3b9c6ab0f3105fe4d184a702fd18e6453899711321dca319c6330c720e62383c9510e0e1be24adcc4504f2310a110c22117622ee219ec1bb060a11d41dd833c92a733e43f38cf6908b36a44228daa929f1d1c2aa44ad895a267a318c9970d66250c2e1813f0e761552317c62f0c6206ca4a6c3b5061b0efc1dc89ae82ff268c28a830c808f05fc023494b933e012c1ea832e928b077c0ed89ae928316e4298493f93621c1c49ec9470b2d110e4d1821f094e0b3c50b8442927711143c4856a926f2e742728bcd179e1c9c5d782d28737266c1cd826090e3086443849358fce21c22aec95f0ab924ce0a981b28b1f1df410c858e85eb000406e8445134a0bd2498c29305121bea330c7570cc124be21d87570e6524b669c8d3b09d234742d54927845208aa492c9910b7e1884214492393360e8c4ef82648bbf1d5c22e440f9346144c207821e8bb7177c2ed8c171832303c4ff8c00904f219c3f188608023004400b823b05920f3c1bb47d5934a153452285528c2b2cac581820a8c1b338467187d513390b6616c8614855b0b64306427f84fe0ab212cc25917a108861108bd28c2b209c30a4921904e364215cc3731a6a352a15bc2b70dd60ae4665490d856e331a414c2b719890dce1b9882885af353c16b474d817a2432256c4ad132909e64cb874d04f22642448c0d71121241e1e783690f65164e2c98996912f1f744834671817e02b444b4321851e19c2051c3211335011e05180468ecb1cec3b2470d8f521c32291c5490a45192e325899a923f1ac42dd8530899313244ce40cd81be03323c3c0450f0d2116236884490f321e44cd479d815a1e72272c5c509c924761498757060d1ece435885a89ab1aa426a47b18f661ec40d5476b9212)))) (q (q (ReplayFast.packedGroup 6 0x1cec2e18877156215ec4b186a51232264c05d87ab07a2268428d89950e4a0a3c09080b90ef2267c0d98637106902e62028403087602e40de87950f1118e61dd851a890b265c4c888770a52189431389970d4a1cec2e187ab0d9e23f444384848c03250c427457b89e222640984485920a240417141598cb204840d941578a9215344a189a4829f265c4a1814f0af6055c0ac84848a4326944a18820874b258c4ab8ab086cf265c2e1863f0c820b8a1a2c69b12fa2a32171c93f132d08de0b782370e8503464ca8aa5133a365c4d18beb132e034458a829f126e27d45fa8c2f0cce266c44f89a50a920d5c171888d186e09fc6008d870e4e26442e188771a3a28c41b4834514622e74416822113f62fe458a829f126e27d45fa84e318760a8448684eb113e37942eb85db0bc20adc4c885c310ee36e43c087ed0b7633341dd8cd90b0a2ec453a85e50f8a2494214855713e60e6430285a50bda2cac25c8a2f0f7a290a1a2c99301760a3c3b28a030776298c0448977133d03464ce87ab095a23f44d189a1133626540b789971322170c43b8aa5146203445188901120a266c4cb89910b8621dc443887f133e0d9c1a286ad06161a6c5048a8d0db626c405f897d12a20cac1d28930868b265c4cd8905120228c443f836712de265c4cd8905120228c443f8367146a28c44438901120a0fbc4cd816f132e26442e189630ef626fc4d28a3110fe221c4c888770f02240448283ef0f56170c33880bd0f12256c504863910261484554877f155606cc1d28601068925be5588a3481a3264c05d828f156625bc2a18765134a267c34d80d11519290e4ff8d170cda34a430385d314852ace4cd8549134a28d2498c9310ec92ac64d2835713151dee2a183a3036a09e44f782e70e7e1dec4a3848286cf15241b389a4955f079c42e4aad8d461bf22a9c77b05cd0d9e4a1855314120d9a127c24f13252aa64808aa8955726442e182e708521d14554c7bf1362251c4084a93952612e2249cda91b560e64236846b092518be002862e954f266c43c8307015a1112552ca8313392a8e3c482008f1f1e3c4c946938d261d32550c16d04012a7e14a80f2953b26940fe854913152a6e0c1818d0c020f02397c72f11d12a663dd8d871b151ca63ab8728952f27144ca8125036a09a254ac13b03350956026825484d709ac1344a9394d21692548c7a51a22174c6d48dab1a4a244423688e310d2213449987ba951b081c10284450f122a32547cdb10d812a3616e89529517368416b886891af235c3bd4a1d943a15e2544c13d012928264c885c30c4a1d1450446158c2a0a7c35a8b1494eb2e744ca8bb10e4e29d2543c99b0162131a469ca87014e234a543c0b108b92a1612d845c9507219c3d5885690370f4440d43919a6234cc1c48391135d1e8618187a0865b22ac19685b904492a0661d82a094ff1a9439d857494fb2f344fa498d84762632354c35f103502161af80848b7716ec3544a7b99d627fa127c295049d29e60f3862e94ef264c38d82e5147929d616983ac94e7195c3d5886710ad29c601d85648d531aa43d14a638d5208d20f9cd311a66282c1c8838903e51f066c387c513e6345468e8d290c0e182c6cb89a30f7a1f044ff8d311a661c8c531884912d9206e04183768d7b1af42dc41338266206a514ca291b5515a6381856894df27742f54a6d875a2fda535c8fd07de10aa534c3ad0aad1f4e6708ce30c1a1f4c4d842c19a6234cc39188490581299e2ab89b6869333841a48ce294cb1ef44ff4a4d90d237945264a639a3a345c5284a619a22362c69288ea89030e041be82c30901297e61b827e81170e0402a808a94bb0b241bb4a5b962a26444c98b2b0fda1682528cd290c0e174c30589110c2e21a4526cda11b6212dc37b4a4b822a26ba524c19b12a70b2415840798ffa01e41bf46bb93221cec4a940b98d0a1aec21d81bd128216e40cd8089132602e40794a4787de23f2262c4c50971291605a808301e5290e15682d70d93185c43486c90d8129062c1884706fd28a6235846d03611d3e675891113fe21a46888da11a4a36c469c874f0ded19b66898d251a1224b213ac9a106ae264c33683bf07720f440538787012e28a44a28775050e09d40d388f901ca195438d813b01060a340cd41f78e6a1cf42b789b103ee251251ec07d11f1210e14382328cb7193c32d8842840308040a54a398ca613da248c491033528d64a187728f1f021c3c74a33945616aa4adc89912b613c409d82ee9463219c3d58860929325244a389b08b9b173448f4a2f846232da516c9af077e153a429c89f12aa214a515c5a70b5120f63be883c94530d5c1e88097129921064208582944f1a9c35481aa944b1e3c4c94919934a250c48c496f92861dca3c5c99b0cfa1acc2b94459865a116238bcd971b1a25bc6ce87168ea71e2c3a946618d7e198238bcdb30e2d283635e8a0c9447266c33e857294430a4c43c493586ae24d250fc9950942267a50ec12b05e1285e22284ee942b21ac2bc4a0d8b9e2502505c72303620e36698838d1a651ef66668cc319aa1ef2426cd311a661c8c42684088b7316e422c4a0985ce2672410c6ab12ae15423b4c87710410996132899a81a3266c06887950ed215e240ec13b1039281e46c88df1361281609f81a6940716142bc426584d60a041324a018d52) (q (ReplayFast.packedGroup 6 0xd1447c822f1036141413d877484eb27a413a831f06060bf465b8ce1199a33042f3897919aa27cc67585ed13fe345c69486070ba60ab413b8993132e26840de819b027629ac27f8775118a02241e94277887609dc13782f504f909de61685a50972169c2d4866d05ae21a46d0861f072e1b046d881b709fe09da13ec28f04d109ee1df827784ee153a0fbc40504f502ae4ca89a3132e28d44ce809501262a941ab87ab095a031435289a10eae0344055866711420eec4f4843b0c92117432388f711a6267c1f781bb06ae1eac1e784ab0932273c05c83a504d206d414081a3034e253401d813b05fa08740cd859d00e2056400289d08157265c06287570d4a268c0688995095a267404a8093154a0d5c3d589a10a3623f421d834507de2414480877d045e267c1e7827d132a268c4ce80c5132e0344256851b133e273c55283cf068a08bc51a809501260d5c4d0840506d6024c55280c5132e0344256899d0a3610ec00089a3012a0d5c3d589a1080a28644cf83cf068a08bc47e8901120a2654282896309b207dc055849909560f3c1f789c504de2a5c134802d036a0a040cd81a7129a01c420b831f13a20ba41c28a2c86d72ac41bb804104f509f613e89cf093212ac4e28997146a1a941ab87ab016209bc05c871f04d213c40da8281034e270409f81e909ee1b6c433888710c109f613e896312a228dc4af848d06ee0e0404486ff0e021b6c247883f103109f61e781f7134509ee3c486f30cad07de11787570d4a219c430887f0c96221c36d89b10df61bf44a38089117229020a5c6a50bbd04be0b6814a810b0f3c28b832706060bf4042898d02da07da089c9a1020a041c54482e4813b1dd41194095895a265c4ce8093018a2a9404a89a3113e26942a489950d4a14d41ab89a11142199c061899f079e12644e787ab0226234c47b83ef0bbe264c0978997154a03144d180951142227c4d286a5133a024c06186670a9226544cf8499139e044c2ef809c825f0eec0dd83af12a611741498835148a04ba0adc73b138d044e4cf843b01a202764c980a7037a0f3c29a835713420ebc1e98a7312a602240cd88f902760414083877513821414216809d06f5025606289970d4a2a944cb80c5133a024c04a8401132a12b428d89a10022267a04ac113133a12b40628997154a024c48c851b0f5623f41f789950a6a030c1d7827b0526267c4c98787014e0f444d08357139e056c41a8a4508760414083878900022a5404a427b973a20b411085d713f62fac5fc85db154a265c06289190a9230b411689a3133a088c4fa8bf509c630ec15082b7111a30dc13f890d09d630040898b2d041629d42ab85a50972330c66d85e512f227cc2f687bd13fe345c68e8d290c0e12b404983570a3618046f287ab1b0e174c1568995133e273c4c98797014e0f4447e83ef13421c9c5d885350186365c6dc83af14e6056c1a28a7f162e28bc33682d710d2368430f85b1067e0abc113836b0a2212dc6d88da91b5611b423588b711720b9441b86f48023271448c89cf04f606f448f81f7011229cc008864484f70f3c4e2843b068a0004117808503ee29cc32241f786062a8c37941b79326265c6d48dab08c6238c234846b08da1dd453b88f904f2270c03e88450c861c1439f84f682b7264c4d081bd07a61e24044895311f204be0cd8105020e04ec04a4113933a12b40628997154a024c4d1891906ae146c2a487ab11fa240448283ef132a271429a80c301a210ec1a2877d133e273c4cf83cf045e1d5c32c8867075e0c5c430864b0aea221c43f86db1362251c4a881210dfa1bec21088b9011215b42c1837f071207da068c5cb123d03164d180c5113e266c55289a50a92024c13780b1132a098c37781c90172267a062c093133609bc55280b1132e031435680d1133615244d286aa81a3098c4ca40c58126266c1378aa50162268c4cb8157132a098c37781c90a42267c05cc69b0cae2a344d04093954a26744d18997132221dc2e180d10e7602e40ad8667113e22844d08d870a5215e42c5858507762624298857505561bc44cb899110ee14a439d85750bee2cb44c985c30af2162c4d1812f07320a4c04489ef134a0d5c6f28b9d105a08842eb89fb17d62fe42ed8b15053e24dc4fa8bf509c617846168c3b05420adc6cb8d1d1b72300444684eb0dc630dc4b58995176229d413f809309161c9c2ab890d196e169466084b912f2336c4f985e50bda1ef44ff8d171a52181c2e982ad0c2e03144c983d10186271c4e283b3132612b407980f9036e273c0898125095e09ec13e84b4818b27a42cc86c1018a36c46d0886905ae19b4242823082b702e44cb80d1133a1a944cb899110ee14a425689970e76170c53f815b0eb21eac47e890512020b8c0c18a30890b2cfc0898a4a868b1a0c21d898f0e150aae44c8130848f1a8c37286e102c502e64cb899101a21cec2e1899d10ee2a944d1852913de15e42c58585134202e4333889f11420eec4d289890a620d5c2a480890af60944123823d04a60494500899307a203cc0db89948173265c4ce899101a221dc39d85c30af2268455284ad123215243d588fd0f7e02e40fe82ab137d02e64cb899101a21cec2e1899d10ee15e42568aa5123212144c980bb0a52162c4d080b9132a0d144cf40b9932e268c30086a5095a24642a483571342) (ReplayFast.packedGroup 6 0x223452f4741932221dc2c280b88b9317042e485708e7f286c278427d84de05bc13e472984160b4a392ccef0c891bb61ab86ec8e3f266c0b787ce8e1b342453741239682048c59f470b8d8234e45458db08e031a944ba46ed8a2613ba372c99717d613ac533457d88e215f2367ccb709151b2e04180fa8227044c4d0467f8c9a2942338cd2b1a79198601f8424891713042458ccd0b4d15f64cf8099094e2652206c8ff0826264c3d9899086c70d8c2be40138026003c2064459802e004c49d40dd81ba032c22c465b840a004c4c3458f8f4e037c2c746578e821982049c0cb0125178645186af0cb50ade2f082b6845b08b415b45e38bc2178a19fc22d0bc50abe19f82ae854f0cfc15345ed93e617b2326c9f31a2d19164f98d1484b309644fd4221844227ea150cc3d054119065e789f48c7f147c4d189628c6f272c4c845df8bbe266a0a5c14b133518be53f899a867b199c19e42f5819e0bd2300ca7f133517de52289928bcf1ca44cd45d794fe266a2e7c821134916ee50189908b4b27bc4c84593819622422a7c3f302e611fc3b8446b88d6266a290c7e50b7511962028aa084ef14d413b42e785ce264218ec31d134509ee3f4870c848f00cc08181dd007e018a057c3bb0a9d02764c98775108626ba04cc997133e265424c84ab139e268c290889f134a268445088a30cce02bc4ce8a83048e004425686a504f609dc2b18993014e0f542d2859308760eec2bd88f703760fbc23282ef02da04ec0d38099036a0272232c99307aa025c13f427b815e1a944cf8995093212ac4e789a30a42227c4d289a11142228c333899d1506091c00884ad0a9214d413d8993014e0f542d2859308761edc47b829307de08cc089c105020e1dd408989c108ca02122c9c0cb0b2516963d78593131d168e5a08b3f0c5e046a290c4ad0022268c057899d0a3614842d186b1132d168e2568011134602bc4ce851b0d0a14844cb85939122173a290c6830d0a153a15fca071b55091e4ce80af1346004425687ab132e264443b873b0b8602e42c28247114a153c50642b1857e0ac2106cce119c608342908db08b130b94119457b84f209bc2b9453982e205b40cd441b945236a2194c8d91b5501ee4c9862900f508066168a5e83931a943994163984227720a7cda91b56237c6d583990c66236420d40b990aa2642057c011015e243c4cb40af933a004405789950d6a264c4cd816f018a152454380b10dde072405c899e818b219c442885a815f268c0088163002226544ce80c5095a02bc1458a82815f266c0fe8289132221dc0b789a313261ecc2a488230652265c13c80bd017e1e0405789a10f1208041778539029e227c4df414f9322265c2e187b3134615ec4aa86ab029d15ee28b8a9c8a73170c43b867e82c726944aa889f134a265c36586aa818b00442c489a3002226744c88877133626542bd8549018a265c2e18163051e02ec3b285388b13243c4cb453993221a4450183ba848f264434885790b0a0eea0b1c9910cce265c2e1899b10ee05bc4c98a010f020eec0dd8585133e0cac13c816313260a4c442853882c7208c10284450d360bbc4a940c5933615ec4ce899502de00442568997018a12b44cd80bb02de1524147825d1322265c3b286ad02c503164c885c3132628042e889a312c221dc4cd8781018a0a4c123859d0a9e06ec2c2899f065609e44d088230d362a32062c99110ee264c3c085c3140217444d189610dea14e432f865d111622042a7858506561db4062874b0b11058e4c889970b86268c4b088770d220b9c2bc85850a9e197c2c9816313d6267c21c889b1069167632f86a70df116263c683bd0b1114e64c985d112c21bd429c865d08720bac3c6882e8af72a0c4ce4563910a28c22a7c98f107a06aa288c877120a1442298c5a919c2338c10685218fae124a1d6c3ad0a8114463a585628973219c3d5885e8517266c2a4828a896b042407e428b83fa0a2a257c8bd11761bd220fc419083e06960d389c30349123e13c81248447088c4fa448d926e27d2245cced13fd11ae3ab8a7e88670a4c2ac442d85ca23e2210c9a5044a2462200c8690dd90efe33383f512310ece1b48116872f13ac610409b813626ba1b5c99517621c9c118427584de05bc1f4871a818b10e421440118022267a055cb41167e29e408d40118022129c4ca409587b61aa2042c0851341024e06b8870810b10cc4f3842c8023265c4d180c50022269444f8918802302ac4d1899d018a02540498aa5132e267c1ab89950a2e26844e7808514e60044333889f04e9004625680110a350ba644c881084f7034421d814a84eb254c32640ab932e03143528aa5012602544d18357134209dc51a8995015609d44c9866707a227a413d899f04ff264c05384ab0932273c3ba823306e20a4c22e427b932e02ac04a8aa506ae268c0628093134228d413a866713d222844ca82770876267c4c980a7095612643ba88c501120f4a13bc48b09fe09ea13acb9d105a08842eb89fb17d62fe42ed8c01181e265c2758c250bc202ac596820b126e27d45fa888d187a0a8415b899514ea155c2d1827f121a267c256899d012a024c55283570f56031447e83ef0a361a144e28993014e0f444d18997146a379435284eb1b0e26846cb8d1d1b7212ac24c89cf04ea264c05383d106ae28640fb81bd0106))) (q (ReplayFast.packedGroup 6 0x1f1403e80830dca17b40cd876d12a619fc18f8615083506de5f589950e4e2e7425685310132267c2508079094e268c3bd8b2d0416139453e8bf5111a004409b8a4f10b20da43f087e5087623dc1f781c70742297c2758c01105a08845fc8c0f184a0a846668cb71052336466087c509d630045ce882d04422fac5fc8c0f184a265439384ad0a6202644cf84a100f2129c4d1877b165a082c2728a7d17ea223415087d91342293c008885906d21f843f2843b064e379468e8d87038e1a942bd8cb71052002c2ee82b7199a33642f285ed0c3e264c6a28d971b72273c66a81b70a6e30b422e857d05261b94512848b00fa106c33f41b7932a267c25389a3094212b429880791342004404c87e10fca10ec2bd861f11ee0fbc32a8993149e21641b48d870fb2347409b8d45064e37946cb8db90932273c06181130692264c1b481b70bd6106a1a4c67f14f60d2442e85eb14ed1856019810300c50e864c98499018630b41d085370226239a2f5ca8500fa0f822bec20b14e90fee1b48858813301e43f189a480f315f4008c011143e26544cf84a70fb20262008c0110f562672008ca1f002201e41f784ad0a6223f40af899d04ff1f9421d87ce841b33642f2837519823354270820d0bd6338467181e70fae1022106ccd90bca0dd466085eb19aa1c8c42e84e0838f26442e1873b114a208209bc7e10fca10ec1fd4097826e120a03cc0790f56267203cc995133e129c4d184ad0a6218543f08a1f0fca10ec03c88f30776265c3a0899c80f326744ca8079094e267a03cc4ad0a6218543f28a1f0fc210ec4ca879d132e1a9410687d9038e0f444d082770f560fec3f38665012e268c03c827f133d08364ca820d094e267a106cd45132a1e744cb84eb18022e744168221143e1eac25685310c2a1f943f0843b17d62fe46078c250a361f6468e8a4f0cca37940e38797001617743528d87134236e439389a31b2e1dec1dd8b2d022e15ec105836909ca29f45fa888d05420adc65b8829133e273c36084eb18022e74416822117d62fe46078c250e4e2cb410584e514fa2fd444682a11052002c2ee82b7199a33642f28797176229d42ab89dd19821f142f6820d0dca13146168b17014a1c742e1858506e204242f946c188ba1efc32480a5051e2c5c30f865502d20ad4505841b0aae1c320e3c995038e129c4cf43278fd61fa421d86c0838f265c4ce86150fb2264c4d180798f3a18543f38a1f0f5612b429886a50cca26843bd82770eae26543f087e50876146c46986470c920fec22e83bb0caa025c0dd8581133e126425583cf108611141d2826902b2071c14080050ad62534395819b064e01e2332c7eb0fd210ec332477b8eae1f843f28a4f0ef61eac21d851b10b21f3c1dd887f120a24042c089970db61a9439987351362251c4a886fd02b222c44204615932a1854253899e8f7b1ef44cb4821932221dc410479d932e1e744cb89a5128614c44ca849d1346269435f8957139120de4c88b1711111e764d2890f0fc60042377c3cb12891b0649588f28ccb24ac28d461f8036006400e871a8b5333bc2f645a794b626dc2758996841b365c4d1848b0b4e193469486070ba6182c488804510d223a46d0866d0c3e16a410686c08c2b287c04c45a1932e16843774531933a32dc33284711b7230bc4cd89950e4e30045ce882d0442002c4cb8beb09d615f45fc85dd0fb21f8c607833f1a3a26946f28c251762152430a8a81177229d44148a7d12e21b9452f8cc312f2336c24585e50bda193469485d30c0e351448882d91342361c43487bb1b1623a4336899f094e268c6cb867f199a169c29846ef89d626da332c9950cca129c4cf4665985e26543938b9d0dde139453e8c01105a08845fd8c0f0e262a0442a8a7512e2297c48686e5198625e400585db056e336c2f285ed132e13ac5f58bb10fc637944d287d91a3a293c50f8db9133605bc4d18d97133a32dc245864d1a52181c2e989a11b0e0ab442f8d45133e273c3ce89910b86199405d828f106e1a6c2a14665962a26444cd816f185e1c9c5ce899316561a1c3f682310cda0b5c4348da10c3e1b046d883990926249433281dd0b22123a3cec99b150e1a6c3ce485f996e122c32687d91a3a34a430385d3055a365c4d187e31bca244443480451b4223a430f8a8f0fb234746d48dab11c611b44268d391a4a3424688485b81760fb242aca1f132a0264253899e8ddf266c10586ef051e2caa427c01f08351f063e089a0908b151c3f189a48f3b1e74546464f84f209bc32785ba90870bf44a948379336150c1838a8d04f209bc43a89910b861692410c5bb0431206e020837683c721740f1896490332fd4446474f8bee066a1b1c2fd06c51b9660086e4855f34f430b8cd50e9d089e15782268f9f1eac47b47bf8e761cca07dc07d01f513ee28b82dd09f51a9e222827c8c9f170c4c84595932e1c0c353864f0b29124624889968e170ab469286170e151ef62e1873b12d5112650581f3089112162428b408f6f34e416b427d814a09f23d9c66d05ad1e9e4868cd88f2b2abc4b244918b861cec0a94411882212423bdc8870ab91dc651982b88edb330c2458cb68e97111413782688d971a942a0c6a309ed0e5e2e1873b0905026e2a083968123024404d42d19326028436542a7854e0b42377c99b053e1d6c3778b148e87) (q (ReplayFast.packedGroup 6 0x1963d588e4806f019401b41d3932a074c4e781d491cb19f43eb46bf8d7e239248dc53f0651244e0fe8819932e2fac40c4597932e250c2e1859689731f6425c48fd840a15aa47ac99717d6236660084eb13bd1cfe01f80fc899b14b426643ff83360ffc2b5430f8ace0c3c5024461933e0f6c167895c8293268c28a83f5029110de21b822a88bb0a4c147845c81eb269439f846080b3264c28b8087052a01ac07a8059036121b631982be82632644435873b0b8604c4294411f8a0a047a429c517090120f609e81d903491dbe2b98575132a0a4c02581750455096612c8bc3044220b45ce89f717890f1643683c483d71d5c0f5466987ba19a23b0c6bf125d1b2e1da876e8cdf1d844cd40eb81c603aa327c8670c9d15f636589968ac71f642b140cb819619ba09cc4a70af9003e007813882bf057c4cd46ed8dda2692380c7570e0110363a6840c8fb71f6c41e47f98fba214a2afc9a50abe29542a6445d88ba266a038c35f040e02a403847a38ff21e8a307c2930c1d2346468899a8da70c0c3694047860a011a1b1c40b06c51f7e3ef8a0c8b9b1f7c2e6465b801e196a2c7c0cf0b1d079600e801903c906a648981a8880326846c3840091a70ce4017832e918b18a40d84131943a04c234bc697134919ae3d5899c862f267c18b89cf06710c9e4cd866b064d22f61fe867a9117222c4cb48bb80860bea45bc995051e125a451c99307aa012c0b44891829a066a1f2c3f30a960c041f2488b8b7a141a337c7af087619ba297c7d90ac50b1616289a288bb14bc51f845c8faf1f5c47b43a1874222264f881cc8a4f0da41e785268daf266c22288ff0dad2156333889f10a922064d2835715390b16162817e90eb1b6c352862c90bf0da41e8885890ab25a422047a38d861e8a421c99110de1e02350c2e5050a1a82360c9a30d8206c2418c7ab10711dee4ca86430362051c41d46158a5a185207dc993020203ea163c9a303b2077432182c70ef520be3ab86f4903b15143cc899c86330c643ebca5711e915e623f881c86fb09e4137857880b30164028837c8f9f1ec44d543eb933609bc1f547c997ea304438947c58f5620c23cfc9910b8621ac17846698cd206aa0d3c3ef1212069a3cec3cf0f1f0b3c02a478d884a26823bdc08b07cd1db66d886f7896e1bda3b0c43b11a11d3e4d287e30a991c764c983d5017625da2dfc84d126504ce4c885bf02660bc2075c0eb0b162792089c11305411c5e4c9810114790afe15f8da88e1b264c0408a9e8dcb1f9c3f185130b3107ae352864883cb2f0c5e2899503d60792307c0890c1e03ca34bc6bf0ab51a2e0b281b2888f26943f784468cff268c1fc83e6821b264c21286b9007e0a1c086823287cb11fc3cf4321932e0f943458321060226743da88670cfe215a345c9a50fc605aa344c68b0d12159233fc3210fca1f84335899d132e14c439c82ff060a1a940b988d103921ccc2a3844513260a4c052826f04d10f961908301133a1ed43e383e48a3f144c16780950a590f964d28321133a0c0443387b510ae268c4cb8739064212843ec87e10fca19ac0098513059e14b404a81c913250c8633f89970642199c2ef43218cfe26944cb83210fc605aa190c99d134619fc4d289970d661ce44d084a10cee0c844cb86628643264c025832107b6289404487e308b21a5c28f827f0dca029405383e50f911b964c989a302d208cc08182e50d831094350c2c5089501261e78043009208ec045467f8cfe265c352435386a61d82170c86707ba215a057c2e1015d050636e81408867264c02588e7086608ca034c3b700d20cba33fc67d132e1ce433f85470ae519fe4d083fd0cf50e8614983a08ce726d438b41c98eae0722332c355108519561b483d5022d18e614c82a48c2b011c0cd45eb85021a822efc9a50d660c2a0b5c9a50d66250c0b5457d8a3a15f22c4ca93091515f616789808adf061c2a5847483cb07940d84459934a1acc48d4141886603ca09cc13902821162298c9910b860c8a24cc07d14490ed6339899c8743055411540619346144c03041c79326012c14a81c6872f1744175878d12c220ba1a4c57f0355047e28789ae80c7047c03143298a1e0f62193c739131215ca18fc99300be1622009c9a30a26004a036c06700da0cea13fc9a3028e115414b41c793260f6c3c741b7865236a20b8c3cf0769026e5f58bf50136265a0b5c55114b215320afc73b0ae504de1cb8996822729d44b840c398420a8204cc43b0c71004600887ab133901e60b581b08023265c4ce84ad0a6226544cf84a10132004409b85490d4a01e43f380c3079e273c25084ad038205c40ba816d11e6199c42185df0e9d030e06183ef11fa057c13f40c3895a14c44ca899f094e268c2508079038e04dc4cf83cf095a14c44ca84a7134612844d080110132152429a86a5114a01e424c89cf0fce030c0db88f311a6199c42185df1326044c1688835052606d42ac856f04f200b454a81a6836f1a1410c4137933a265425685310022026403c87e7133e12841938de517d61f843f28a4f026e129c4d188a504321f6468e89a11b0e333421d88f707de21641b481bb1a8a13ac6008b9d105a08845fc8c0f184a002c2ee8d971b72273c39381c70ef6264c596820b09ca29f45fa888d05420adc1d08a5f036e24340e0816d13e23364512857d0bca) (ReplayFast.packedGroup 6 0x129c2aa4661894e08e231bc7dd0a0105fe4d182cb02fd05c62f281708aef26942ef8a5913a510a62bb842888b72644312874508b518c6698883f1a6508ae444822a8c5f080465b8828865f21a43b64239933e0f3c11c4257933e0f5412b4283933e0b2417f832e84f726540b7827a81cb264c229845505ca0f4407e80e50cc109ae141826a878721bc1e145e5804a26822e5c4ab0651172613d8994891b148443587ce840317946668cd881370804595820b091a29d404d45b9827a069a100c201165a082c2468a75013516de3ef80ae8407012c250832e8403080458b829f091a29d404d4201933e265c111809b14ea0a7c58a85310eae1ab42db862f0d061a1410080010876172c11a420184021e8410188708b6f1ab43df457983360b7452e42d3853e0b4a2b5c04b07aa2892080c10100fa03fa2aac99502a220ca298c99b185e244c52f42038f6a082c14f8b2b162a1e1c4ca420184461114101820080df1f6444e406780ce01bc1c0420384062062283cbb914f9026e4cb8beb0136297c46c81fd185913ee3f3835710ad13c60fe871e892b28544c84479933a16343b5446f93361d5c2ba40139346129c009445f981e309221bc8d3011504ae0958a530f8910d62e1894e87ff247c43943f9916e1dea1d8c7510e650dbe1588992863700944d042b590d60ace2e185f285631cec3b085b70f450a8621a8436842f0dbc4d2420f8c7e055410b820e84f705140ec81d284b700944d041d7808607740eb420d8e76083212bc99f05962572120c995094e08aa098c66708de276a06bc85914a6215a05bc4ad124d009601286a5132d009605b80bf004a02f43c480b101ae269205bc131132602dc01280b30f120fe44d1866708f104c60128131134a100c20284130232265a098c0250cce265c06b80ad01521e242ef40d7932e1f8c4a18130804b267406b83b1004a267a106c5bd05cd054e4c9803f1379009606b87b5004a219c42b87e10fca10ea012c0d70f6a096c12b8253048200944c980a5132221bc3e388a7132e226435281370e76170c0a9813f143a18dc22f888b0efe269c1f780e6834306cc3158776804b035c0d082ff056200943da825b04ae094c3e3875d06c21f843f287e7132e1a9427787570e0219d431f89910152104c1ff81bf0af2055410c803b0b92182410e41a18562333443f888704f61d6c2e28221001635140d080d70f6a096c1298db90fae01944808905173a12345fd85db1a121e645418de506c208344ec899717d63004352863f17ea1f243ab81190e0213ac0908695111a21d40528b1712ca0a842fc8b2b132a2ec453a82b716821c9c46c85e9098a24341ba8cc319b61f02158c0d70f6a045a032c90900c909ee15880d70f6a029413d8990856314bc4c9427b90de04ac5298858849b0c6c41c41a18342035c1d889a30f6a083406b83b113461ed44eb899110de0f341e1843b0e02265a0d0c99301ae0ec44d187b504b6094c052899102561f9c0d0851310e613ba106c9a504b6094c4eb85131322235427741a181ae0ec405289910f6a21cc4d2412b8f5620e206fc99503ba22ea06bc25704a6093412082b501ae264c26b899d1506096c1068991056a094c12b824d0482035c4c984d7133a1e6443587e709e2265c44c86a50e76170c29885550b4a04fc09581a081af0ad4106825b04ae094c1208507017e035c06f8997132a04bc3a68991132a04bc31884fb0562108c13d42b18d76267213dc665133d067e321814385660ac206fc25b01ae141c12989be81af141c12d82b5041a264412989970e76035c31f83a51562268c31886bf1252125434286830d7a1a4a06bc20d1322096c4cb85c30e76095c12982410286035c06f8761114e267444c8877090604ac09f86ba82871d5c106899104b6265c352873b0b86050c34a825704a609040cf813b0ad60554107827b1339067e106899104b6141c4cb86a50e76170c12982410e9a00044ce88770cee1d042d281ab0b721fac45388990906265409f812b033d125624a899484f726442e1873b10ee1d043c0845f131e06ac0d983ef0efa1b2c073816104f6229c44c880e8a0f08344cb8119932221ac39d80b90392148408c84918d061f3a22fc5a512f60682146c2b305190ad64d282b50d66265a15ac9a5041a264443587e30cd6218415a8993133a265c4c88741084214a42fc8940856b269405d879913390836106825b04a60fbc4cf82b50fce1f8c3f087e509e210ec21189d712a6268c20981bf0f6211fc3eb42b581622a0c4ce420d816202944c9825b04ae090412980ad01522cac3ad85c50442002c6a2899d196e1e6454187ab0a5e26946f287e70fc21f9408b8d1d13b2267c66684f10876221c43f85170a26265c5f58c011346365c5fc8d090cc607243808c0f0bb62e7424687350e7a2c5c3898bf5057e178c44682a11052117c0d080c1167e361c15a88f5041a36e433d899488bf04ec2138a488257265c29480b9025626442e1873b11320fbc4ce86a509220dcc283877f134e1eac073445b8b860bc2142c28508b6117c3ba42cd859a268a48fc7b508c11db66d0861b0ed923961ee88588937268c24d840709790bce28982f286df144c1b747db93420fd435c84308b9320bc51086f48ad3194c2b442eb8d460bac2e481b28ae317042b8403d807a267a0eac8a10fb5))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc415866707c20b1c1cf42a1944a14a2120c99f047209020c7c86b1326217c2fb85f310c21f643f087e5043210ec0df815f063603f40b4818f00bf017c452418f93460e7c28983f5058d044e4ce803d0a2221ac09385c30c76095414e88931326217c2f9873b009a3514541809310b221cc06b87e108760c9c0c683e11bca057c18980ff1342361c65b81130a7e090c29b8125070a077c0ed8643133e0f0416181e90e7d044e02682931326217c0128719022613ac111872717622cb43ad8bb914fa2e743948a6d1802302c061820101fa1d4468e818d1b722fac534816319821adc1b0899f199a0f0454d85cb19aa07a40c785290fa615ec1aa810514f6049420d81df09c21ddc4e08d9705421b9201ec9a10f1e21ac4c9885f009a0a4c4ce85c30c7617cc39d87a107c200f23d0c47f07fa1514435899310be17dc4308219037e13344cf478f933a21ac2e1863b1326217c149804d150621c40df868302be21144d083fd08fe00940798083099a267a31dc73b023a1614189815e864f1cec2c68313064d18a63f38860825321ac39d863b0171049e094812705650f864c9829300fa28941f086290f3d083644d820c8be705d40b7815e862721bc149804d062617cc2fe89930212029407e478b8112264c30786dd0bad017e4cf86f300bd1c8621d872112811e1e3ac875112911e160128a228f031f8c49c402f82d200ba31dc109056918ce31988cd0c760afa322c7c30c891dde3868776865f182c488832e8eff143428189ae8d2716b43498d3f05ae0ab4197477b88fe20f23b6c9a307ea0fa239fc11f0b3d1c3e22f8bed0f9100f64cf830100791bee2f288e688672344012843285671cec159437986f228441bf46c393260a3c41a469f9336152412e442d93260f4421646418ad21a7c1cf45ed894e1db22aec9150ab9173e4cd80a50e1d0e8637d83a10df1164668e866c8adf144c3c7447592ca267222cc85d133d10a64cf830108c10e564d287f30fed0d8612b85ec866b191412bcccd19a9028619a8a0f066102064c9808100960b94050839482d7095c1b08547108a05ac4cb436186c2095c4cb86ad03fa15da1b0c9950852199c1b0875d0cf510a64cb85df07fa0d844ca875d0cf50f761ee875303550ea618084a10add0d664d285171101095e4d1851d0e26265200bc54707fa11d200ac99f002e0054379825686ab264c081873e80bf12b402f8332805710a4356802b06aa0d644cd882507520972015c3570056268c4d2889f06b624644cb442986ae269401589a3113e0c2c4cb40ff8b222672015c9a101fe0d5c4d2835b0852265c4a18459028e00aa22cc4430b9d10a622c835706b618fc214899688b303fc2538357134a199c44f87490056012c07f899b051e0d541ac8825048100ae25382cf06b2012c1ed814d00561bcc19d40ff81fe0d5c1ad864106ae26941ad8667113e087c31f8459132d190648c899681ff0d6402582388057053411d83550a561bcc4cd818500560a3c0dd8357134a0d6c25382cf00960f6c07f8357134a250c4cb40ff8faa199c11288ab113e1b0c4c286c10f0a01f41bc888f01fd0a7e14f864117620b4a12ec99b01760a3c12e40638c86018c0d847779a1236643d2422b8456265224fc49f132d1dd65348bb10e51127e24f84ea8edb2654025828f00bd1dae4c98b2b0fda12ea3b0c72714f91cd64908a991341154e2a989908d5321fc43288608cab1c9c534450b933e14b4230438f8eba11821c2c643070a0e2c4a24031907600c41c78642812b144c1678094887f1ed43ae86550fce1f64289881e870f053421f86a9033500c64ca883b00620e141c386428493012c12443b9933a1634437850a813b0ee404e471f9816030a389c7131345082e105864117621ca2116c00b0b8a176c22f822c8d431a844d142118eb60842322ccf10c891936678864c8bdb33c42f6470d99de193235bc90d19b508064148200844308845fc45c584422fea005c2210015155e3e6855689cb1f345fb429f853e13921efc29f0b89082e10584e4861f1adc187423993da267c11c814d0de50a961ef82a48dd71f8c51a456b8ad6264a278c4f113350836106899082db101447e413582da04d235ec6bd133510a637589a484b310a44c841d58f520752065c0cf0195003e0c0800e8447088c5d882590e3e1cd453a4157901a055a089cbb104b2088c5fd870d1802117c39a8113056d09363d5824c8d231fd4348422d950208b23adc20b0b891cd6105829f165a1c0458b471f97f62fdc271471382a2110a22fcc0109d6117a246c68509191c360058bfb0bb507ce19287f683df266c3ab85d683db07cc0f681ef072100be01781b08db309e41378572826b053409a437d90ee16141be44019b0e17c430586d908011b2e43780d68d7b1ce43c546bb93260f5435d41cd8e46106a05bc229095a26540e689f1016d0e864ca829302aa0e82218c4650de501d603a84308407080c4cf46bb9326012c386469987de20f2152c2990a1e14f41524695907a0b92349c5ad1259093e4c9804b049d0d863f183608ceb265425381510aaa0a54025888885e70d5c179466b942e26921d8c6a50e6a0ec2251c9a5044a0c2a07bc6a50eae196201cc99d131e1a62017c02f007203da018c995128a05cc41d40278062009a1f1c3e309460a922aac9950096) (q (ReplayFast.packedGroup 6 0x20dc53687430f4e32dc6608361132626443cb8b1709d630040118de51b7234746a28bb10b4229943078d290bea174c48882d91b0e21a43dd8d8b11d219b45f58a2e822326844d18023134a0d044c981791a8a26446cc8ccd173a20b4596820b0b8a117c6168a810e4e20dc53687430f4e1e5c58b822d0c5e30046f28db91a3a361c14e8bb10b4103c64d2853509fe0632077c6af0d06057a02bc15f0d06015a055c3a502b1008607780210155039668e8d110ba61c2a01fc993007e044425a40d19a3a34a42fa860b1a122a42051c18d1b2d015e0af89e30d0a0862020c539107500f601f839e8047063c011899f021e2682015c46505b9008e0c789a300461ce44cf802b0cae00f44c9804b0146044c4ce402b9342198c4c8894313460b3c25387390d66264c02583db0146289403e86bd0bca0d5421282cd0e9e274c33386068047063c011899f0082000e35985f3079e268c16784a71286170c43587e3102a1c54001866711560f9c4d082b108a6264c015839307f206e2001c9a30d66250c3f18715079e0b3c08e80551342268c35989430fc61c5443585c302ce129c39d83bf0e921b0400183728083268c011803d9286170c43587e307fe05741b740238046063a01dc16f13261b0c02583db051e1a540e0831e804726844cf824d007a083c011899104de05bc2f286d313460b3c25386b31286034407280410cce22b445582250a121d244ce843b0f5e087407881c300761464092830d00ad010635986d312860394068826f02de187c2f283cf13460b3c253878112fe1e0c3ce8377088610940aa8147059a0f9c33f872b0a9a010403b87e906720cc421d87b5035e0714098812504d20c3c01d821d02ad0c360ef81db0619083e4d1899300960a3c120403d849a00f407189a0807b09344c8899f1326012c1e780a701f605e401e89a083871d24137816f0c3e1d5c4d1842504ea0c7431f820f038616040d543d18f322672166c9a307ea12f2126c7991339070e3a4826f02de187c4d184250e560c740028155155903964d1835b04761c540a68442807b250c4d182cf094e1acc3f1830b077e1c5401e885501ca1b020dcc73b0d66175c33784890dc6165a08ec35706b61f52068c7eb01a1038e35980e30bcd00f64c980a707a21c5c4a189a30d661c541df81b907d200fc01e40e59326029c359861f06aa09e41498574807b070c3a481b08047008c072873b0d6600f408e89750d0626744a185c3101a03443b440e581ca063a0bac8530ffa0e12072c02301ca1ce433e86be81cb03944d040f193461e7413a40e58d66008c4c8804d0cc2038c36c89a312861f8c38a83bf07d2179c364872b133e13841d3879c81c71a140ba89a30d66250c3f18715077e26443ab85210c8e108430f8357133e1e74253878d0979008e3f186b301ca00f439d80230e661acc01e873b023a0134341899d1286170c4c983d107ae0f4c3b440238e761acc01e811d049a2672010c02300421162070c0e101c611d2077c0ef01e211d200cc01900361162072c18f132219841668993014e1ce405189a11346039435989a31342250c1df871507ce0b3c4cf42cd809a264433089a10372264433086bb134107062568a4681470a4c05141b99346264c05386b312860efc38a83e9085a14e437380e5038206e4166442d93260f4405380830bee10b40e087488d9309fc4cf46bb9326013405383d101f6268c35989430e2a0efc1f48643073e0a4c3238a7704fe267a07ec9a307ea1db407e46618f322672051c28f0145183e65b86cf09821932218c4310c1e086a2c8c59111d103f64c9867d0f0a1d2417284b501fa0a4c2ac463b803e1e5231ccbeb098902ae05585568c53267c4d1851306ae13841e78013059e206c3794179933e268c04a81788c0f18fc1f345df9222159e6f286c88a17267c4d180950026142a292c041112101a60348642823b047439944e18cc2267a25ac993051e009407e43dd84320f7224fc219146109361db824c875b0eb424f4145834e29c2017c99f13260f5414a8145005d10ce5dc87608863258409043d793261a9439d89e10f150f0627580c2876f1abc34187be87570c042a288bc833700f435240f3932614ac35d819a816b264c1ea86f3016a03ca12dca7b14c103ce02080f2828b1aec21840b784b615ca017c993095a02dc03483b7028a00ba19ac7ab0d950cbe3708566864f08940f9431b84fe1b02093cdb11982368409388ce862714341eb8638858f1e9c32242b39982049a150c00108750a766668cc314ca0d8466a864d1a52181c4b9832e821f268c28e8712821b264c212810f021909560a884a7045501664c980870a4a054c02c424193260f442fb8241002a14e20bcc99f02f2268a0c7c7e31469063628983f50b3105e623080130de5049e35b8334822716344c988770cee0acc05384b480bf37942008d09066900f64ce87ab133a21ac2e1804d0c7600f43f38629126a215c1b486130756264c3078235094500f63ab85f3133a21ac149873b009a264c42f82c7134221ac4c9885f009a0a4c08985f7007a049c2e1899d0c76095414e88930be61cec0c7818d10a20f840bc899f0bee264c0df86830de610cc230805f134505e612089a302f20a4c53184d501122a6c1504179835602bc3be83c102f2205a163c9a50aee274c2ef88271346) (ReplayFast.packedGroup 6 0x11408b87e11342361c5d8827b110e21fc21d861f01560b4c24081c907620c641118a6d1a121cf415f89010bc6252436d89b112a2211c2c188dd11be168c0f185e906ea17bc30580950512012c043810100d61caa04acb2b08ce030c4d487251a5234f448888690c361bdc6d88da11b2e0fd409c4059934a145c08c88811341009e00f85210d4a008c4d285e7006e1a0c10c802706ae0b844ce4027933e006402c80271339016608789a0808b0da41e78116804f007c290803707761a942f3843b0d060864454846f0e7a192c01189a50032145c4cf849f068a1df429386a90352221c1b689491362211c425401f933e00640e389910e76093c3cf85e513260a541ed804b0046269435285d70be61bc402c83d3116a24d200cc9a1133e008c4d2801f1346144c1fa827f0eda129c16682cf00321d5c3528649008a26743d580190eae1a94324899f0046269400f89a30a260fd413f876d094e0b34167886709f6009c323861f0e36022c3ce83fa808b0114323899d0c3e1c6c3d5886709f6022c3ce83b2808b008c4d1899f134a144c1fa827f094e0b34167801302321bb401dc0490c51009e4c881190a9211aa00fc9a1003e00644ce85210eae1a943d588671506045c3f0888710fe10ec0e483b106321cf448086db129226c44a886fd0cbe1f3c2c08159077a210200fc02701a209bc0b7899f003203dc2758c010e4e2e740118de5134a36e42a486d3133a32dc29080a30f56219c5f5801f133a1eac3698357079e09bc0b785e500960a3c08084d70d4e1a6c0008403051a10ec39586430b721f5a00fc0ab17622cac684801f134a15241ab83cf0eae144c1fa8095007619ac150851a803f33346c38d1d105a002c2ee8221053e1f242f18bf51816030c10083750bde0b4c5348163056634a469e82ad1b2e330466a801f053e2fd460582d314d2058c660848b14f618ec262401f9a220394692896d073234e400f80e105ae13143b8804481a3026c00c40a38eae2c5c1db8b150a4202743d885490da6028c4ce40ab8c3e1c8c1c68a0b0c8604f409281a70fae29c43be843a8147219c29087570d4a1cec38083b70b8603ac342843b04320eec3a982f5015502763ab8701076e123204dc9910e021a143ab83b70e761a94290879f043221ac454843b0776188c43087530d4617e431640418ba6010469440859a3a17d46948d090565015e15486548083095c326403b86ae0f3c1678513118e23041bb8089105d00de342814a804f267400c86a50bce11bc39e864b133e008c4d287ab0d0a1a0c3ab86a50a42086424f83bb0d520d142938887035225244d886db045e21d44a880890dfa0de445c83428033267c01189a513260f6c00c85e50df600ec4d08993051e268c253891b0a260f6c025816902de0b343b68041084a00dc1388027024901064d184a713260f6c08682cc807726844c9899f07b600642f286fb004601044c8899d00ae021401d87e7150500ee011899f132600641ed86fb0bca26940208991133a015c0428d871a8a2e744168b2d0416171422f800b09d630042ee8727106e29b460583c1056e32dc100827d0136330435b83610f56041c0828b17134a264c0b7804b196e09f404d8cc1051e172c3cb8b2d0e4e2e746f28db9176200ec31c88af0c1e1b3c27f80a301a102164c9827d134a0a3c2e5810707b6012c36e808302de0d5c0fb82770d3627a431e809d128a034c24381a280af008c4cf899300320f6c37d804b0bca1eac4d285370a9214fc0208991020e0414147816f115e00ec3f38a828077269427e8505132613e4333803b05860e2c2cf4041933a008c4d28019133e17944c9805707b6012c36e80890d4a08d437d81290f56162c2c2893507760214084803b008209f406d869b02e1010600282c310e21a8c02085e109ea06ca042c7ab0d4a08d40948585077606a42c585110e761e7c1068367122a257c452821b07ba06ca02bc993133e0f6c00c86fb025203fc02585e50dba0224147816902de008c4d2853f0a9214dc1218125070a190c00282c3133a01063d5858b0b0a24d435188710b3e18fc2ce40198d4a264c00c8041199a2e744168b2d0416171422f8c2d15021c9c5d8872914da1d0c3d385c30e7608b4317899f07b6012c2758c01004637944d28db91a3a03bc0af85f30c0221ac34282930eb208644ce8cb7134214443d5849f1506330449a83e1048233541b08d9700ae0a4c4cf899300960f6c54185f70d0a21ac2e18023134a15ac053827703ee022441a8355046a1c8406c810501aa041c1dd83450efa049411782e903b2077c321811f00ce022c0424057892a1e7c50e814f0306361c02b8ce30c1a1e543dc87870265015e53d870d1a5217d42e982ad0c2e1bdc6d88da110d20b5c3368a2b136e2fac5344041804626944d1817908c21ed402b4019934226444cf899300960f6c08980a701f6008c4d282770da62e744168b2d041630b411685c508be2a043178ccd0e4e20dc53687430f4e32dc660836102221e5c58b84eb180237946dc8d1d17621684532860f1a5217d46c380411b2e34243938b9d17d6006204ac2cf0a261ba425740199a2234742e982ad046219b434982d708361cd400c81ce80830d5c1ed84a70a2602543c88015054a0e1c1c2804082272e744168b2d041630b411685c508be2a043178ccd0e4e))) (q (ReplayFast.packedGroup 6 0xec42b58949099e26c404485830e0e22c445988f28037000c3ec8a30802b264c00187d91342268c1df8015052a054428a899f094e01dc0a482c50d82020429c81d6802b000c3ec899d1506268c4cf84a70006135435289a10fb20efc4c98277014e005436983d501b201e4143815d121601f400d801d0066091c081834f003e23e44e086b90efe13cc292829680fb264c4d0899f014e046203cc9a31326129c06c83d5009609dc2b582330112040c082810700fa18fc281877f074225142438709068e01e20aec68508b90566149828f0ab1007e0d88043003d049e09384b68233268c2538993059a0f6c38b8424820304043aa84b701ca046411341578e4e141a0a7c0e512da1fc2098c0f70261052e07282a6827f03ec692860b01fa04fa041c727010504fe30b8911149904766c5811c827b17bc039860b0bbd04c609882a6825303dc4888129054d04de0848a4c826736c41138131896e039208fc11f044d04a643d80e4823f2664072411d9b0e26840808755096e03941538119873a187408483411b2d044e1398d3b039d044669c82b8821b16d46d7410b9242368a084c8690c3504064348da281fb34ac69f40fb9a5217d2005c00b0bb903e600585da81ef37942d840ef9bca16ca072cde51399038e457899480d71a0403540db8d62164a06cc53d062503560c689a481a709544ca40d18bda2652061c0ef133502e60bb816c81570a7c27240a38d9e1cba02bcde509d6300400585dd0b8a117c2f185e906ea100439289a900ae2fac5fa409d9346129c18d409b92c210c2041c21114f901f64d18285094e1a840a3829680ef268c205817e80eb1a1419240658a1a0a641f14063840a04d202bcc0109d61c7a01fc2fd060603ca018c99110d602e200cc86d0c6a18ca001c019000600c420389a50d66199c1854031800600644d180310d6615dc1fe89a08063000c00c89a507fa2682002c0830491000e01880050d6615dc1e889a10032000c4d183e5133d00c600c80050fc600c43ae899e80630064002881d1342153c0c789a2800b000c4d08019000a05ac4cf4025830e12841828016800b001400c8321133d0016001801913422fac5ce882d0442117c0c380050ef609bc30f8a0b134a151c01185d909d630042ee86a51bca00946c38d1d00621d5c290803f003226941d5899e807f351408b888710fe267c666867b05fe0c1465b875d013a1114353874b0bc61f9c3f08b17122e085c4c5876316560a44140843b053e13fc4d18d971a1218fc465873307622fd409085e90e7a302c2d18375057e030c02b85ef1352058c3058725198234a41574031934200640018005134a151c4c9827d040e11fc10284cd133d001600280190642267a011c7ab1339001600c89a108fe264439d85c310d6287400289910e76170c24a80ff00060064435879f134a151c477847f030e24d401185131346026c0128993007e0a3c42f8031136606c2002c5c30e761a94002857d06e61a8c09f889900ea1ef2018c99300fa042c07c402389f213bc44c823d095204da001c00300320c844cf4003800626743cc8003004611ac01880e31341008e00c80230852264a01bc14d043d00c6001818e8047000c0c789a28007000c00c8321133d000e4cf89a1000600c400c89a500460b3c4ce84070a2612740b9847f0a9e0eac43380371326147c0a6813b089a0694229864300fa10fa018c031133d011e4e087da8063269401180190a8a00c44ce8867006d00c64c9801900621f9c1c740318a26218c1ed80030032011c02582cf0a6614ec289849d02e6142c1988283070e01dc01840239342008c4ce806310ce00de29086a50bce00dc2484063803226941d5899e8047267c4d08c2d173a20b40058b2d041617142ed8cb7067e000c0e3845f15020804600899307b60064025899d00c61a9427580231a8a1e5c6cb81730e4e379468e877b150601945d887e50fc21d0c394843b17d63304534815f0af6117435b8361136e2c5c30f8a25010a1b3c1b58a0b00fa0104336841b122223a416c89210c2e3684684867280c7018c4d04095962e1682043cbeb075901961058a6d17621ca2031c99d0046006423984710006264c03183db133d018e54187e50fc210ec22e8993133e018c025849880c705cc3bd847f1326267c10182c900960b0c199864305a2069409d86148047268400c89a50756267a001c99d1342008c4c880630006267a031c02313222694031899e80071acc0af886f0f56000c1e683c30875018e4d18513003212741f9874910de05cc24d82cf07561eac49a885908d618041b489930526125c0454023933e008c4d286b30aed008e4c880ef0e7623444d08991003223c434283ab10e100660318023134a267c03286a51346144c25380190e72198c4c9804b01fa2682031c0190046267c0318065134226944d1851308861db40a389910bca1ce4331879f0d8600fc462406b933a24242bf868a80cb0064032899c80c7006435287391445016643f886510b1010668e8040804f109409c401f8696018a00cc01f0032008c4d2802700b2148c03587e715062672035c019133e01ac08789a080d72e74416800b003e00640138023134a267c02c8523013a2c5c14f85c50bb633346a287570d4a191c0f582890bca148427585170e4e37946dc8d1d133a32dc3d588671506) (q (ReplayFast.packedGroup 6 0x268c28982cf01aa087c1f381ad083d033e137816f002208dc0da862b084e0512066c5f111d6182c6c5861d1b3a36cc09840a784162fd43a18cc119aa29ec688867100ee244447580958212362c07b810b02650236105872914da33346a28c010e860b1c2f8860b0c2e03dc11380e5096e36c44dc891100e619c468e8d110256025453240818be2182c30b820b17ea1d0c3938073122226e465b8db1198203bc66a8dad14f636746888d8b11d601de2758c010b5a28ac3ba89b6809b051c22a844c8077268c289826f02de187c03184250dce104a011c41304bd00264ce87ab133a242401d80cd002a266c00481fd0daa0a2408288790a92029a004c03b13421bac00a803b019a04044cf80770a42267443380090046033c3e74023802a267c03b80091a8a040401d899b0a8e061c4ce8ccd196e30bc0a48beb0442117c54089a909d63004005833f0c5e219c484811b07fa008c0358521120602040b081bb0992161c0b28879114e361c68e808d17620a3c14882811a12226427f84fd1b2e2cac1ba88cb08661c945fa80fb0e86182c6608cd514f6010468889111a4a26e430e804d1a6611f431884090722202c32981f105f2120a026c8cb09d630044758d8b0eaa36740778dad021a36a46d58463036e0e6424981f505aa238c46f81230b8207940f485ab05f227945158b17009a26da004c3fd1336151c0c380b106ae0c041d4826d13d204b42878291001101de01d80cd002a04044cd80770a9214843d8899d014f029c34089ac80ef267c03b803b019a040429087b1002a266c09487e1133a219c3c98015133609bc13141298076040429080cd0f622674484829b0fad047644287d9072d01de01d8101002a266c102811b010201dc000841280ef267443389091336081c35680cd0a421ec404080010fc222843be858f0ef220942b286a300ee26744338659123a09e427b868911f6230c45f872c80ef06cc32e807704f21a341cd88bf11f5046e4ce88671212033429087b10d1e0472040c99d10ce242410386ad019a14843d8829b120619a40dd84c902ca11143c4862b0d46199404081b30cba04a43d688011006084a040c5c70cb21cdc2fe8080811b144c25382cf07ea0b7c32d814d13aa166a02bc4ab00ad020e6d88d11137603ba035c75f110e157201dc06b0fc600544cd803b0a92259c4ce403b80d600ec00a899b010602c43cc899c810700544cd826f04c501ae035899f021e2682035c06b133a1eac43384fa80d700540a48c0109d6002c08085211a1200ec4d18513185e266c035866709de0c542a385490a7e14dc44c8db91a8a26846c3876d17d6088422f8a81056e267c253840f00c212f40aa811b08ae113c4ce89090f5604644338d1d10ae1f8414d88f7199a18bc1ba808303fe34cc42683910ffe15a400385950d3a137c0c588e4810717bc305801b122201cc163874317ea020c58b85c30e8e1f142c68483056a19442ff8668810704dc041406b8202148401d89a30a2600544cd89a11316151c2a4899d0f56219c36887e110ad015e14883d8807700544cd8207040a268c289810113420fd401d899f094e0b3c10f8061059a267402b892b12ce158c024823880af26743d5886709f6333400a89a3133e26841fa82cf094e1424166844f020205244cd89fd133a1eac0a5815d1a8a342443381fd0a42242422b85130eda018408d821f02aa00ec10382050d5a166444c841d0832215c3ec87e11a3a015c19e841080af36e413785cf011a2cac122804500ae022c2b4804303c20bea02bc737196e26744d089a303c61f4403580570356020c3288435162d05863ec80c482bb266c103820513fa144c0588357079e1bcc13684a51299052e0b7899a825b11dc23d83c9129903a61c881f109bd013625d8a6880771ab40808521007628ec33c829b0f622674433858f0efa1a2409683b50aca05843468540807700544cd81010a42268c4d083f5040a1ab4289899f094e0b3c10f8061059a055418487b1133a219c02687e312861c4401d8856809b040400a899b0a42267c35689a313420fd4289821f02aa0c243d8899d1212219c25382cd08ae0814026899b133a242429086ad02aa0c243d8879a809b03a444c84cb0e6e09bc0468245082600040d5866900d6013432040e99342268c00a899b13fa0404290899f0d5a0fd4289821f02aa0c243d8899d10ce13ec06a408d89fe268c25382cd089e0fd416785090a26087c4cd826d060e0a440e285eb07960cc41a5834d011a024404e83b901d20e0a0a4c75b026f1ad459541298c12184c37f411d819a1ec414d83488233152444284b8820f266c2a48a86820b061c0c487d681df12cc07741038a5a19ea010ca6514f600844db40ef81de052a080c0150d6a264a06cc99b0302081443c40a792121eac18c4033922200ca040c8090ae101f63d38cc1010a33543058a7b0c2e010409440798222007a03bc703147100ce530801c803f361c08e401d9b0e04044d0401580061f6400a8a8313390056001890f002a26841d5899e802b000c00a852f1339005600187d9002a2a0c4ce4015932600544cf80a707aa1c5a00dcd871342268c6cc8341026d0056001890f002a071c4cf4015800600544ce87d91505005600a899f133a000c4b084d50d4a264c3d581d508761f5c4828901003621f444186db08ba) (ReplayFast.packedGroup 6 0x18c3fd80e11762342469984930119009e65b80151336003c2a4899d10ce151c0808ccd185e05240048b9d0d6a2cac10585c50a2e117c54089a901f20cfc100850510ae046468e816f04de351429b853f0e4e04940ed81ed119616a42f78d870c16361c3f18d1d196e36e41058bb10e5229b40438cc119aa29ec02089110075008627c8d0909fa2fac6c387c917ea2a041008375010217bc3058021025e104c2bc82c900fe0e0420d8027070a365c09286170192030407b8b17167e089c15480e5010e049a010c015133615246a28d87029200245ce86b51656082c2e280f9185e0cfc3e48a8104020dd42f7860b17ea33342a38db90a6e14fc137816f020230043a184eb19820acc66a8073004200ca040cd311a66112442487fb03ce20f41f780e680bf040400a899b001e15244ce886710ae1f8c27d8547023234740a48009173a1ad4595820b0b8a03e46178cb7067e35146dc85370a7e09bc0b7872704da0fac1448c0108be13ac5408201010200544cd800f0a9235142a3899d10ce017c6c381010232347429f800902de09b429b8505119605245ce86b51656082c2e280f9185e32dc19f83eb0512117c5408201199a26a42d4826f0e4e215c03183ef107a11242f7860b0fc636e45f58bf50e86330466a8a7b0082244400e8d8b11d634946848d10810313e468484fd06ea2fac6c388cb17ea1d0c660808505661adc30580811b0e1c9c0f6807317622444394801d14d2362c4db80a28103107c0928da9199a029c0318699089101f61a883f080ef361c2758c011a3a082c5fa87431982335453d8041122200744dc8d8b0c3a23ac07b8d25044e344c0728a2b096e26dc6d8884f0aad018e6c387e310ce36e41058a710ff62ec46848d330e521c942f78a6d010e01cc3058cc11222335412d801c80bf00544cd800f0a7e00240b7826d0a6e14144658149173a1ad4595820b0b8a03e46178cb7067e0fac144845f150208044ce8ccd135216a408085490a8e046468e826f1a8a1c9c09281ed0bde2ec43948a6d010e330466a8a7b0082244416c899d10ce215c3f18d451b72361c01dc01d1b1623ac6928d091a21008e00a899b001e152401187e312ce2672011c0151336003c0048101133e26844d182cf094e018425e85130a6e14fc137816f0c3e11444ce811910ce13ec27c808b0dde107a007c00f0f562672009c0231335003e4ce89a1001e0054004899b04de13c4080816f0fc6259c058891d0d560d5c37589a3020e136c30f899f08860f3c04e8155062215ba007c9a1002a30bc0a48009173a1ad4595820b133609bc278822d0b8a117c5408cb70402004c684837502de0d74553828105220d5c6a281010c3e2fac5fa8743056600ec2098245001e018c05c8161114e33345058d97035a347427f84fd083e232c6c38da9010100ee65b8015185e05240048b9d0d6a2cac10585c5133609bc278845f1502004c6848beb17ea1d0c1598cc102de187c116820106ea0d741ab8d4506be13ac60087270202097c016812503b2282c5d885f10e5229a44db86cf1a2219c448882d9133e00ec6dc801f11d634940628d1c802726844cf8015185e05240048b9d0d6a2cac105899b04de13c411685c508be2a0465b820109d630040b781010c3e27a45f58bf50e86330435b8361019e02c405680a91a8a058468e8085002613fc684803b1b72333466a8d8700be182c02b866b059200840208d111222349400f88eb0e460b04505841b01c220f403e84231b2e00440264021973a29ec01088c9162e2514064812480bf361c617820b17ea1d0c6608cd51a1213fc04286b7133605bc39385130a1e130c6cb8265119629ec0208d11122201dc16c801f00fa0734475403b933605bc23f810301b202e409d81ad0349004e00a899b0012267c65b8c2f04de13c45ce86b51656082c5f58bf50e8633040a485c508be2a0435b822d04020d8406781010162058468e80131a8a02a40b7861f114e03541028d97020636e46668cd51b0e00ec68486448077017c6988d330e46212420d803a80bf03546cb8073027a244424989b901c2033453d8d251a12344201dc79500f9004e0588d450152004c01d81030e4636e402f40cf802a30bc0a48009173a1ad4595820b133609bc278822d0b8a117c5408cb704022fac5fa874319821adc1b089e9133e05bc393810104da0fac263891d05221ab4102820710ce040c6dc80fb0cb2333466a81091a8a042c27f88cb1a1229ec3928d111b0e01dc07e8911020a0054004899f13d2266c0b784c710ce04246a28c2f04de13c45ce86b51656082c5f58bf50e8605242e2845f150232dc66086b707d60a44136810b09fe232c6848725199a335453d8d110e4e01dc07e89110986361c0678205040e040c6dc822d04020d8430f82cf009a282c2f888eb0c16007a082cd970209042e00a8009133e27a44cd816f098e219c0848d45199a1ab4080826f09e224741f580fb0cb2081410381031b7230bc0a48b9d0d6a2cac105822d0b8a117c5408cb704022fac5fa874319821adc1b087270b3218fc09084751b0e082c5fa874319821adc66a8a7b0e1a03546cb8d091a2201dc07e8911020904264cd83eb052205bc263826d04de1a6c36983cf129a097c0ef86650592049431583170b5e15b2082c9b9019a1c8c274896d00f903163ec80c481f7)))) (q (q (ReplayFast.packedGroup 6 0x1c6c38b1507be0a7c2e2870f1502265c4ca872717620b4c5368743196e3004275800b067e080466086b706c20214305816f1a3a26841a0856f094e2fac6848a69056626dc36780411a222444692801d011a362c1c6859107f200ca003cd97000e02a43d5899100d6016430282590b0a289c1dd80a7014502a659680a9091626dc5f58a68815326546c38b1507be267433b8b9d053e17143878a810e4e2ec41698a6d0e8632dc60084eb00160cfc1008cc10d6e0d84042860b1b7226840208911003a26e46c5861d0b2203dc11380e5096e36c46d48dab08c611a42428beb06d5001e4ce87ab01ae35146c389a1180232dc4c985a700d601643678ccd0082244400e89b91b1618742c880f71456089c46480e5000e1fc200dccb7003624445f585890081029e0d486da80f334746c389a1008234444888d25027e00746d48dab11c611b42df405f933626743d5899110ee017c2b180d7132602ec2a1828f1329017e02f8d45134226444ce87ab126a262c2898c01162a0f7c4cb84eb001632dc617833f0cee2e7414f85c50e1e2a041008db91b0e26545d8872705a629b43a18cc10d6e0d84042860b17d629a44db8d090d9e183c01b405f934226444ce87ab126a262c28989a30a1e34746008b1507be265c275800b196e30bc19f8677173a0a7c2e2870f150208044cd85111b72361c43b8995176205bc39382d304ba09942d38a6d13262cac3a187ed00d6330435b83610d9e021402082ad00be02f405f845b1a121e246888beb114e34941b584ff0f6616ac074807880bf30bc58a83df133a265c33b8b9d053e17143878a81132a1c9c5d882d314da1d0c65b8c0109d6002c19f820119821adc1b080851b0e010415689a113221eac49a898b0fda266c0b782650a1e141468e8db904c609c45f588cb06d6344c3d98d25003e333402f40a580820ab43d9856680cb0d9c37d40479326265403284a700960f544d0816f0bca1bec14782fb04d6045426b81970322077c1388046806f347401b400f8f56003a051c6190c2218b204ec4790395025621e895c811b17c4475860b0129010e4ca81dd00860742041c8db0105001e0fa8007057d020e21c88dd010500ee01d86548107235c21c40818d8e1fd42ad407f83aa10ec3eb40379a220104692803680fb1b143418572806f365c4d18d87134224444dc861d006e033203bc143036101c616785130899018e3fa80dc80bf3424089405b9222007a029c195005100164c9828f01660012028c7e3130500e66cb8d87098201446cb89a31b0e268458a8991098229ec6888d2511d6362c6ce875501de36b40868dab05aa238c47080390b55014653d8da90105013e3f188ed0f9500f608e843880672c544c88993165600ca01dcb150ed6264201cc1cb046100de6988d330e4603dc424814f054d00ce3f68230802b1884173400f9256260a004c009134a003c44f8012801f26844cf89a30012243c4d286ab002a266c0198443028e0c2c33388ad07d2003c29084a30f62011401b81bb002a266c4d18443028e199c16783e700122694456814d094e08ec024805504ea26742c3886701420d4c01c40378f322672019c009134a1aac31f89d2805b264c14788a2804f0774147803c8047152c2a7401392861aac4ab8780801f264c05282e50d8500364d1835b04761c5401b400980121eac4ce4009801e00544cd826f02de00241448307015a02a43c489a0801326844ce8867002a05240048b9d0d6a2cac10585c501f230bc65b833f08be2a0410084eb1802003c333899b04de05bc39381010c3e0ff41fa8405080636e44d18d9708261bac035826d07d624740118291001a077c0ec8a0b17621ca4536874319821adc1b080271a8a267c0628d1d0026021429b84dd0352215c3f08d870c16333466a803300e21ff43c4837b037602240278051144e18b407685110075004e4cd840508060fd46cb83fd1b7209bc0b78727185e004c5f58a691b0e26dc307813d005a36a201dc0590db500ce20d84590c2e29ec07b8041023d00b620a841702f5009e00a899b001e1014201816f0a92004c369899e801b00544cd8009001e1014201841307d60a441fa89a30dd6365c1fe8db902de09bc30f8101133a219c0a48b9d0d6a2cac10585c501f230bc65b833f08be2a0410084eb18021c9c013800d040e01c412f8107083614dc08c8d451b0e215c68e808117621ca4536874319821adc1b080850c16185c07b822701ca12dc6d889b9122201cc30789b717d629a2013c125005a1e22011c4d909a2098a007c00f0f562672010c1dd03b2077c0ed8174801f268400a899b001e15246a285471b7214dc29f89fd029200245ce86b51656082c2e280f904de05bc3938101185e187c4cf899d196e0464433833f1a3a13ec42b87e300be02b40548045004200544cd800f0a92267443385470202017c666899f008a092c42b87e309f6046468e814900122e7435a8b2b0416171407c8c2f196e0cfc0b7826f0c3e008c6a28db90a6e14fc39384bf0a26141428b8d9708be2a0410089a9004e031c06480c1162e2cfc6c380ab0e8633041b080850c1600cc1f7883d0076076c0ef8945032610ac315880700fa15b201dc26f08922e740d3813b17d6104c03b82c911961164151805300b60dfa019cd8701822cfc66689a90fc6219c6a28db914e2) (q (ReplayFast.packedGroup 6 0xf3c4d28943132a1ab418582f70fc6199c4d184a7059e1c5451887490882112c02e80490baa08e41d3881a802f2654253816f132600b41fc4013932a12844cd816f132e001435689910026081c102852d134211fc00b4013934a268400983e50039004e4d1889f002500364ca816f0d36012c147800d073e014c2224025962a264416984bb013a2e72011c9f90ece07ea010cbb100762652006c4a70596252a002c99d132200140068021132e008c001899480471eac365899f132a2694359873b0046264c1ea804b004a26944ca802313262564359873b0abe02041ca843b02b202dc0a0851b011212b41158155042a1be437a86cd0336032c36f832f03e5009645688ab0d2206ac21d80cb03361cca011c9a50e020b6c3418685064d00860108995001a00144d289970d66111c0014021932a26440068005134a26744cb80030fde20c44ca800d132e000c0028991134a26744cf89a30d6621bc3f784e713421cec01188d1134a256440289a50d2e01f403a400d932e001400689a512b21aac4e940199322006412c858b1322096407f88cd092616f40ee848f05e100764d2804f061500364cf8005134a1aac0068957134a1f8c4a1889f0ac100364ca801d0096266c0b7828f13460e7c00289a5133a00340cc88230f3100360028995003a266c0b789a3000e03444d0899d13221eac4d184a713360a3c4d286ab0fc6250c006830b0e2a199c4c186c10176228a00ec99d0cee00144ce8991132a264c4d0800d934a266c0b786ab0fc6250c18586eb0f32274c483832d0cce268c31f81bb0c9e0b3c253821f04fe003441180550d8206b40e28125006a028200dc9910fda13ac6008cb7133a2c542c88677173a0daa00ac9910b7a0052007c29106510016002899e801726443a087df1215001e0b78026800b001c4cb800b000a26744c8800f0ff21d044d185c30cea264c031890a801f000c4ca400b933a265c0038991004226444ce8997000a001c3a0800f1342006c39d88770b8600940ea8989003a264c1ea89bf1426151400581bd01b6056c29485a50aea02244e28995052611940a9803f009600a42e4807b0f1201dc0794025932e26744c88005000e1d044d0801b0e7621dc2e189a30a2a0fd427988990fb220443be898905da03ac33a89928043265419a80028017075421d80b7001500762e6843b0ae5006e0018994801f26744cb80071322003c4d080050a9226fa007c33500062652005c99303aa02644ca8229005d001e003899d0f32001c4cb899d000a266c2a4899110ee1f8c4d08501001602f405f87890cca1d3423289948017266c2a182891329001e4ce800700161f64541400b800e00144ce828b0ac6264a003c99b132200144ce87ab000e268400585471b7214dc29f8d871a8a265c2758517185e32dc58a83df132a2ec4393816f0512043c23281570b8a03e419f800f1b2e19dc0228b9d05a629b42718a81040200743d58991132a011433b8465021e266c144816f0a6e14fc2a385110a2e21dc33384dd080606a401081d3042a0dec00d823f11fe04944c980ff00b201ac22d82590db626c44a48951108e020c2c1401d926a008404384f903a633046848beb1132085435b836105660ddc04282c90c1601e424589b7003a23fc4c98b2b0fda12c200ec9911506266c144816f0f56024c2e18267003609e432780970351006e4c88a830fc2266c144816f0f5614442e1824f04ce016403582790c9e154c36d8a271279003e4ca816f0512172428b855502a21d9c16784a707ea264c021802b00e20cdc045400b8a2e24d44c54007800a266c1ac89a0800b26444ce8997000a001c3a0800b0fbe242a005c0031329001e4cb80051322267400389951336225c4d0800f0a92250c3f18773134621dc2e1816f0d3e04d44c9832d06fa0e8c206863706c5001e00287e31322266c4cb8943133a170c3b989a30a261eac4d083f50f3224d42a4879105e613fc4098389132a268c167899b02de099402b8730800b265c4c8899d1342001c002899500060eac19a40059342001c1fe8991133a21dc4cd847f0f56001406b83a913290016003899b1342006c6c38c2f162a0f7c4ce89970cee2e7414f85c50e1e2a0460084eb001632dc19f82011342001c1fe899b0a8e34241ba8beb17ea1d0c04289910f56229c49a89e91316143c00e8d450c16330435b82171b2e268c27f88991a3a14440be85c3132a2ec4393826505a629a446589b70d9e010448889b90c3a011c2758c2f18022fac4ce8677173a2c54169872714d226dc4d083fd1336151c33d82ff08fe009465b829f17ea1d0c66089910b8606fc2ca84cd0dae00145958843081200e2023c8711042193c3a2892313262cac03580e90071006e3ae801a803b266c23f83fd0752265200dc17d08fe287c00b40079322267443b89970b8614443d580070e761d04352879f143a265400187d9112a158c06b806f0556264c1ea88830036264c1ea899513420fd425384f3003a129c1ea8549075e02543b7401d808e03d43b783a70129006e4d185b700fe030c4808064800f300458a83df132e13ac0058cb7185e0cfc4ce8677173a0a7c2e2870f150208043d5899b00be15244c8887701ae215c3f087e7022e0da40498d450a7e14dc2888db91b0e26545d8872705a629b43a18cc10d6e0d84042860b0036) (ReplayFast.packedGroup 5 0x1cc488801f11d63494688848b136e29a41698677173900564cb84eb1802264c5958021136e1b3c020801b00b500464d186eb1b0e182c0088b9d05a629a44db86cf0c1e342401b4011932e19dc4ce400d9336001400e8c2f132a2c541ef8bb102ae17143878a810a6232dc66086b701f20cfc100836117d627f44d0899709d630040098db90e4e26442e1899d10ee1ab43d5800d1346365c375801109d222544b080291b0e264c596871d051e02ec1ea804b013602243b288a3004a16ec53480af136e1674367860f199a1c142f8896d0f2a28ac6898671055a185c07b82a701ca12dc6d889b90f6e34242d64011932e004c00689a30dd6365c4cd801d133a26843d580050d3630bc4ca8b1507be2ec40ab85c50e1e2a042988cb719821adc07c833f04020d845f5820713fa30046dc816f010a0f3c1ab8d87002e0a3c05d804b0c7a172c13083ed013e00444cb800513fa02ec4c8828f0eca267428885c310ee1ab4035832b0d0e00543cf800f0c06189c2fd862508060d9417181a10cc900461b8808f078a038c1e389e90a0a0af43c48403030a06540ce82fb0022019c15d40179a3a26444ce89970a221bac27589950e4e2ec443b8cb71326008433b806b136e2e7400c86cf00660292007c69b040a1d344be8444801b266c00e89a1000a1a6c4ca816f094e0fd4006800f0052264c14780bb07aa012c00383ed1146005c1cf842500da06440cb842e801f00344c8899d000a265c4d0801d004e0fd44ca84a7133627f40b783cf06ae144c167800f1a1203c42b78791009a0ddc1c2808900560a3c025839e8057361c6178995162a0f7c5d881570b8a1c3c5408005003a14c465b8cc10d6e03e419f820106c2021468e899b17d627f44cb84eb1802004c6dc816f0e4e26442e1899d10ee264c0108677136e2e7434386cf0066010468887b30b5a16ac156801f0222282c20480df0cba0a4c104402992c2265c4c885c3133a21dc00286ad0ba2086c343803d023a0baa006c991133a00144cb801313420074013899b0d3630bc4ca8b1507be2ec40ab85c50e1e2a042988cb719821adc07c833f04020d845f5820513fa13ac6008db90e4e366401484e90cee2e741698a69136e1b3c30785f11b0e00ac01980bb001a0fb2015c3411a2619c4156861701ee0a9c07284b71b6226e43db8d090b5900a61fa8995094e05bc16683cf06ae144c167800f00c2113c024808b01e203543c8833b01be0a04048402793361a6c4ca84db09da1bac01388950ac6242c4c9864f10b5009e4ca83f504fe129c16683cf059e10da00ec99d132226940138997133a268400e8004804f1eac028401d921e))) (q (ReplayFast.packedGroup 3 0x26944a1800d0fba154431f89551346008c2538151059611041fb89a0801b001c4cd800503fa26944cb86ad001a268c44f830a801b27e413d81fd134a07e44ca899d0046034c28e82cf0f32012409c83f71341001e0068991133a04ac4cd801d001a35146178995162a0f7c5d881570b8a1c3c54080050a6232dc66086b701f20cfc100836117d627f44cb84eb1802004c6dc8727010a00446178995162a0f7c5d881570b8a1c3c5408005003a14c465b8cc10d6e03e419f820106c2021468e899b133a26840068d4517d627f44cb84eb1802004c6dc8727094e0fd428982cf009a1e6468482b31b0e182c00a80071416) (q (ReplayFast.packedGroup 2 0x57c06185f3087602bc00089a3094e134c1cf852b016a228c034400b934226544c8899d000e000c19a800500161a6c102820704a208f412989970e76170c19180310a5e16944be800f005a04941778789033d002e00189a5132e2674003800a8007265c00380031329001e4cd8997000a1ab44ca800703fa) (ReplayFast.packedGroup 1 0x997000200244ca4001933e26444ce8005132e001c3a0800300161cec3568575052607bc4c9899500960cd41ea87df0d5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008204000008040000400000000000000009010000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008204000008040000400000000000000009010000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008204000008040000400000000000000009010000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 76, 84, 87, 154, 174, 183, 206, 213, 219, 228, 235, 250] 0x400081008204000008040000400000000000000009010000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
