import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da374668c5)) (.fork (leaf 0xee19c23827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2844e88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x1722d452835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x79072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x125643274))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbdd742e6)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d639c71863)) (.fork (leaf 0x13e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc4c839) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1942a835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x121892)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1be2844f897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023846e8d1)) (.fork (leaf 0x19224444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11f80e)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c718c7)) (.fork (leaf 0x11518f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e43b839) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd45a1246)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xd219c32829) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11e80c)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13783e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17e2ec5589b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1762744d893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd0d9a244)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19623c45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc32855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x120810)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c436869) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2cc52835) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd7da8248)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc31833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x640a813024043084)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0xda1ac3282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x112a23)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1d239c728e3)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc39837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xced96242)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0x12789e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d439835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d638c5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc758723e)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6d66234)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e638c69873)) (.fork (leaf 0x10d19b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd5da4346)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1141df)) (.fork (leaf 0x18624c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc357f2fc)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c48821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3b472865)) (.fork (leaf 0x10d18f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb2d5e2ba)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c6585b)) (.fork (leaf 0x10c177) (leaf 0x105603262))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x114a27)) (.fork (leaf 0x1762744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd259d338)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45b839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d432835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcad8e240)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5d03a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16626c49883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbbd702de)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43d875) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744d81d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xd9dac248)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba35469855)) (.fork (leaf 0xee1cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744a893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11d88a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b43582d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1722d454839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1d432835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xda19416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xcdd94242)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x10f1f5)) (.fork (leaf 0x14227c4781f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x202384688a1)) (.fork (leaf 0x19226444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d439865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5588b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc658523e)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c470881)) (.fork (leaf 0x14227448821) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5d64234)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd55a3246)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc53897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc2d7e23c)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc35867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x110a1f)) (.fork (leaf 0x1822844f891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239462865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x131832))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1622b41882d)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de39c678af)) (.fork (leaf 0x1762744d88b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd1d9c244)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422644b889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc9d8c240)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x5702e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd219c32863)) (.fork (leaf 0x16a2cc4a835) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xd8daa248)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c6789f)) (.fork (leaf 0x20220438861) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1111a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa25449815) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xc0d7a2f2)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea39471865)) (.fork (leaf 0x15e27c4780f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1de3ac738e3)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xde19c17827)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd219422825) (leaf 0x122814)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b43584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc7d8830e)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7)) (.fork (leaf 0x1151a1) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c53867)) (.fork (leaf 0x16224446889) (leaf 0x139842))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb7d68236)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744d88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x124818)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21a432849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846f8d9)) (.fork (leaf 0x13224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e29c4b837) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13e2644b893) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc4581300)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11218f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11a804)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43b869) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x123816)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec35863) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722dc54839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xcbd9031e)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1d239434865)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744a88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12589a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11d80a)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1f22e45b839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xcd593242)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x10e1f5)) (.fork (leaf 0x17e2844f88f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023846c8a1)) (.fork (leaf 0x15226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x12c651278))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11f88e)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb5563234)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd4da2246)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a433865) (leaf 0x12689c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x14622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2cc53837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14620c11803)) (.fork (leaf 0x1722a453889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11e88c)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4c821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3a472865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb155b2b4)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd159b244)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3184b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da394668c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212422809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x120890)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13625449883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb956b236)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20238440861)) (.fork (leaf 0x1ea2d459895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xd85a9248)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043c841) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec39863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10d1a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a25449815) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc05792f0)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da39471865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x118629450))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x17a2ec598ab) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac738af)) (.fork (leaf 0x17627c4e89b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcf597242)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4d897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e639c728e3)) (.fork (leaf 0x13623445883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba1540e815)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc758730c)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x85)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de39c638a7)) (.fork (leaf 0x14224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec59893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c59873)) (.fork (leaf 0x1422744d895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd65a5348)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21a433829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x116a2b)) (.fork (leaf 0x18628c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x10e1e9)) (.fork (leaf 0x115195) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc3d802fe)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844e899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39462865)) (.fork (leaf 0x11018f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43b875) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4768e9)) (.fork (leaf 0x17627c4d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd2d9e33a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2744680d) (leaf 0x13683c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d42a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422644a889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xcb58f240)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbc5712e0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43d86d) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2e45a895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12581a)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744a88d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f871) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2944a835) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc53827) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744a893) (leaf 0x125e44486))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbf57723a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1722d44c839) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xce595242)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21e434865) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1161f5)) (.fork (leaf 0x17e2844f81f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc6d8623e)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x20238460881)) (.fork (leaf 0x1822844e821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb6565234)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e434839) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1408d0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd5da4246)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x14624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12222408809)) (.fork (leaf 0x1d22e454889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc357f23c)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c22844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb255d2b8)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d459893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd1d9c336)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45b899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1cc2a835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722644b889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xca58d240)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61d439833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x5b036)) (.fork (leaf 0x10e1a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d459835) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd95ab248)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c32849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x20220438841) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc53837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235462855)) (.fork (leaf 0x1e61ec39833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1161a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2744c895) (leaf 0x13b846))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc157b2f4)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b43282d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3a472865)) (.fork (leaf 0x19e27c4780f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde14427847) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x122894)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc5a899) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1541a815)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc8589310)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437831) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x87)) (.fork (leaf 0x14e29451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a224446889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2cc52895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x124898)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a432829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x14227c4d897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023846e8d9)) (.fork (leaf 0x15224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e2644b893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc4d82302)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233448851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744c821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x11318f) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb4561234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x123896)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d639c718a3)) (.fork (leaf 0x10f18d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45b899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda19431845) (leaf 0x121812)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635c69853)) (.fork (leaf 0xf61dc39863) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x6a054)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbd5732e4)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c440871)) (.fork (leaf 0x17a2e45a835) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2844e895) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdb5af24a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c3728190844724ec11142d391d60b4a16ec87b0321071e0e38a7485b720f441f8a8c85b3047c0cd42d587ba2b8c1ef42d391ea23ec53f830106c10b460b3819a859f20bc59e882c859729dc3708a370e3d0b0e440819085731b8454042b78b6629da15ac49b15010ace1ec83e100de103c0cb4163915a058c45942b194ee28e438f42af8f7222b2156c1c114e90aae4188b3910690aa64a1894503210a9e420883b03350a963f789c910590a8630b8a70853f23f44828a8c852b22f414a429786160c340bf42959182066a148c61b14e10a3e2688724851b048409181968517218c433819085130c0c17f817e850f0c24183817e84ff3d047a8421b843635e213ec21b1aed09e610d8d7484af086c6b94255843635c20efc1df1915094e0ef8c8884a3077c643424f83be3212126c1df190507ae0f58c7c849707ac63d424983d631e2123c1eb18ed09160f58c7483eb07d462f424383ea3172120c1f518b508fe0fa8c58847b07d462b423b8016313a11cc20f17ed08de1078bf4846b083c5f94233841e2fc2118c1ed17a907ee0fd8bc4845f07ec5e141fd83fa2eda109c1fd176907965d3821303ca2e62116c213172908ae53587a4845329ac3d1422794d61662112ca6f0aad088e51a82218f7625c210fca3513d9045e08b8a72843b363c3de8d90843735b40008d6e84331cac396872f0e62066c42b885b1519085e0de8a74842301ec0384209928e25240c841f9979a2f3c045c597011629fa0facc53034231520f5cc7118e6078e3438a7683c331845638c6283bf31fc0d28c8083af176453c40fd987e30f46088abf1825035e61380fd1851002e0058c39184e30a4084800b041a083c61c80d717ce2fdc604800b041e07b461c80d71876307c6108c11182630145fa821717c904265fd8abd17f9035e6148c2717ba2acc5ef400b8432035c1078bf9041a2fac1048bdb03f62f2c08481df03c2078c0f581d700163d3c7a68b5a8017002c5b441d783ae2dda0f5c1f51701078e0f58b8e83c3078c5cf41df83be2eba084c1f91779035e107820d03da07ec0fe8c0d181e2fec5fe8bf717ce2fa45ee8bdf17ae2f145db810903ca07845cb8b9917262e1c06b8b8482132e9c5d08ba30212084210cc20f041a07b46118c251822304c10a8c0917ee2fa410bcbd5179a2ab45e74215982630445fd8ab917f9084e1098b83033a2e12109c1e1170d08463148a72841f2fb40d18bee841b07b41048bd883db083410781ed03ca07845d48bab17462e5c5cc8b93170e03545c2420f83fa2ee2106c1fb178d082610481fd03f22eea104c1fb179107f65d88003176507ee5df819f178107e60ef81ed1759077e0f181df1739078e0f581e3171907ae0fa81eb16fd07d60fa81f91e9a3d2c5ac41f980162d9a0fac1d716e907b60ef81e51735077e0f181df1715078e0f581e316f907ae0f581ed1e963d245ab41ed80162d920f5c1d716e507960ef81e11711077e0f181df16f5078e0f181e51e923d1c5aa41e580162d8a0f1c1d716e107860ef8b7903c2078c7a28f4316a1078e0058b5e83c3075c5b641df83be07847a38f4516a507860058b6083bf2dbc0ebca6d16d5002e5348b5c80130024582800a83930024581800a83770024580800a8373002457f800a836f0024579800a800f0024570800a800b001454e8006834b001454d80068347001454c80068007001454b80068003000454a8002834300045498002833f00045488002833b00045478002833729bc5358a88832f29b45348a86832329ac5378a8482ff29a45368a8282fb002c533800882f7002c532800882f3002c531800882ef002c530800882eb002c52f800882e7295c00541719496002a0b7c9db001505b648e800a82d71f3400341698f92001a0b3c7c7000d058e3e0800682bf1efc00341478f1a000a0a2c78b0005050e3c4800282831a5c003413f8d2a001a09dc693000d04c63488006825f19c4001412b8b8a001a08fc5c3000d04562e08006822316fc003410f8b76001a086c5b9000d042e2db8006820b16d400340e98aea000a073c569000d03962b3800681c7159400340e18ac6001a06fc53300050376298800281b714bc00140d98a5a000a06bc52b00050356294800281a7001c293800481a3001c2928004819f001c2918004819b001c29080048197001c28f80048193000c28d8000818b000c28c8000815f000c28b8000815b000c28a80008157000c28980008153000c2888000814f140c00440a589d20022051c4e10011028626f8008813f1374004409d89b6002204dc2b900090256159800481270ac40024091851e0002047c2870011020e0bf800480e705f4002406f82f20012036c173000901ae0b8800480d305bc002406782da0012031c145000101860a0800080bf04fc000405d815a001202dc0ab00090166054800480af029c0024055814a0012029c0a3000901460508004809f027c002404d813a001201fc09b000900ee0378000807301b4000403780d60002017c05f000900ae02d800480530154002402780a60012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x29da281c72114ed1406003878486330c6453f44ff80021e3a27ec0050f9d13ee0e484fc81e303c453844f98c2629c227ac61114e113b630a8a7089d71d5453c44e9913a29fa273c89914fd025e15b8a6d012d0a4e000829289cb226c53f44e3836e249a270c80f14f5137e4068a7a89bb06840a4431b863629fa18ec31d14fd0c861908a7e833b067c03840f581ea29c2076c0ed14e103be0778a7081e703cc538402d833a00b20e1c1c314e911ce0d28180837306e423941bf837e29d2032c00300c9136e4028a7a89ab201c53d44d383922962268c80b14f5133e4f88a80899b27d454044c98012297225dc9ed150112d64f98a80893327bc5404113822629ca243c499150110663208a72882b067c2be42418c8a29ca11ac63b14e507f600485048213105420c8a8a816f090405b8c47189230fc61e80fd021202dc62380fd187a30fc6248651185230b460b81fd17f6075c5fe410994e204a46138c2d182e07f45fd80bd17f902de24382351852309c0848235184e12d424380b703fa30645ff8233086e07e4117821308e208b45c88aa1172512d611a8c27090e29c46098c17016e07f2084cc11182e04240fe40b797f602dc5fe44af9c6e0d7471c42c594f22c943aa42bd857a0b140bf43ff950228dc37083fe8953030405f817e894732fc3638cc087530ea40bf4119823229ca238c471174908d611a8c3085d70bac78a449d85d63c4a243c235186507e60fc8bd0886f10dc5f04485901229ea181ceef139a3bc20dec19f060606f2241cd110e66344a240ce37118638e223fc005032d11ee6a9820d1aa111d66f288431bcd10be38f8a76870b0d7c55b836881d729c40768ab501d50cb614b84a28097012c2a78a7285f70a9c217819a838b071453a4283841a1db43b78a7514e6119402482168477059453b876d14e908de50289ff151908c64f9886514fd085653b85af0561083e22e81870885083653c820d05061dd453a420d8ef229ca0fac383070a29cc0f6c5af0c7507ae17d8a8083c30cb44618a7e83bf1abc358819081f3103416a40d794f61f544da880e818729dc33e872d0e45002e0f0847503be07ac0fd8c6f03ea08dc118800b03da08341078c4f187a31445fd821501ae2ff45fd8c3f187a2f345e780c30bd629c206bcbd517d2035c5fe8bfb187e30f45ee8bdf01f2187c53940d797ee2f945fa8c0b183e035c61a42318462301411d80fd183508de11d80fd046e307c61b800b18a111d622a8c9683c332a4653847503c2326223ac1fb18d6092c129824388aa32520fdc24308ea08d461b81fb046e308223acc4d046a30c46138c29189630fc5608c3c846b07ec60e8c1b042a07f60f28c0083f707941188c0683cb08d423a847b03f607f423881e488f707e45e94475886e2f8a238c47114e62e842a78ba288e32e840258ba288df357c0038d6088db36740028d9e88d736ac53d87d91b5911a62348a731ce20e2473944699ce2244c739445f9dca0e5c77342eb85d63c4425a8f0e85d70bac54044579e62072479942399e72002479d42378462302c11c8437041a2f9a118c23708ae07e41184457886e2f920fccbcd03f229c40448bce88ab32343598a7885670e74159444194ee1a0c3b68726887b05840e581c4887734441338d12886f2f7415b8bde886730f461f86650cbe066a0e0cddf1be637d46f28de71bb22bac6e741bd80fa01c2034ca75037a01a40e044318346065a217c799101d10b6397872d054d10262c285890b1629c453f84b106e60a6418c44079d8a10847634403908629ea200c89514fd0ffe54089ed168627d21fcc03f009e080a1fbc49d15010fce5408a35127627b21f7c933126a06421e5ca730c7e0f2c1f6c64b03350fae3dd88b687d3186453843e78fd21fb40c843e5816a29ca025c551009629d21f1c449074e0f621eac40f0822065a1e9c3b9076e05fa1e8c91314e50f3e53f879f11ca21b450383c6879729cc31f81050c750f1e44b8a7e878b021c07643c18cc2198c54643bd930a26044bf89830336196c32e8a8c87773b144c38ec68737080c55482068733130c14e895b07b50e5e4dd8a7a872b055416a4393882205541ef43918cce19a4546438f8b0e184a161c88305850e363ed819085d73c3c78882eb141a29fa1beca7b054e066c3c8880c86f329e43b786e10ea90d7646788c903350d6e39f8a8c86b30b744f64357927e24f40c843558fba201a1a9c2a710110d466628cda869f2424470434b8b461c921a3cb0d0c89046e08d8a72868b227c53f42fd873e0bf21a1c8b7162a22d21a0c42715150cfe53a81c7159a0ab219ec975167225e219dc2db10110ce677c81b91df50cd61d284a086633b14763898f1322066a179c7bb146a0bca197c11d14e50cae3b18a78864b0d8c576835e8647382470f431f9cfe06dc74043119e360c4217bc2f714f50c5e577849e862b1ca453b4313874a12620ddc1bb1e490c460dd8f2285df0bbc53f4309930225fc5464307946228a454642fd8962128217dc4a115b6125a17cc93b146e19f44b842f7903e205440442e985d229ea179c2dd11590bc625b849c85df0c74571831e85db3b142098ec685d73c3c2618f1085d3204440d880885cf29ec4038b3d100906ee78f81bb1e410b9637586e903210b7643e82dc85c729cc2fb86030c810b86095819a85bf)) (q (ReplayFast.packedGroup 6 0x29dc39685ce827330fc61e8139027a065a31ec731151918ee7178e448c6f391472c4633870629ca023c0470b3918c63d788b702d220da303c607052a22ca313c2a703361ebc41b4607962a169c303462586e60d82310cebd1d9d187e1c183848c371eec4e488368c3307840cb46178a3611a40dd851d04860c44129461588162a2a309c72f033518461b28ae706c118366778d048a8f183459b854713a220ca307c48516621342306c54713a220c216cc5890829058e53985af1166058c16c84188c1729ec153819b0f36035a304c72f0b4e1412303c29503361ebc45b46058b0a1052301c141027e14222d2ca730c92169420c45ff896e121a107c449041d17e653d8539137e13522fbc5ab0829177653b86830b5e290421745b38b6629da2ecc0b9017605fa2e7c67d0a1117264e784c88b8f270c1d4c9b1135906c625883a8835706ac56281b08ae70a9c39d85728b8b2c8427545c383d2079c2bc45c184e213aa1e2c031078916fe0a685bd82ca13722ddc14d030613722dcc19b054e1ec441b45b7925a24bc0c845b58f2a13fa17dc2fb14f516ce2d1872f0b630c5458f85048987260c4c2819a8117022c53843a9898612621d3c3a707510f16538826d0789167601880bb030a00b217ec2fd1501166e0aa81ae8b332a0425b81e907ed165e54084b303ce121a13bc27709d516460d38acf035116360d8858b8396073c0cb4583810e0c622bec27106f115ee2ed841486f70dec47b8a7e8af30b1c164817e8aef2c2453880350ada2394076808714fd15d649b8939032115ce16d8735054d15c649b856f8f6a13fa2b6c8ed14f515ae3d08a7a8ad31a6453c40f594e203d455580ee8acf020407845659d423aea2b1cea11d69095e7498e6704ad158671e8e508abf384c716455b9c26389a291cdeb1c0114666df8dd488df36fc6ed446b88de11aa28bcd171a55145668b8d308a27115c680451199d63402287cceb1a0d115622a8cda847b08f465b450d993a32da23dc23d196111b664e8cb084ab095428c8e3e84ab091c28b8e28848f091c28a8e14848f08bc2898e02845f087423d8dec843b08742368dd6843b0874117824704aa360a10ec21d1b8108be286822f0a22350a286c4710a1e34b2238c45f0a1a346222fc45708e2340a22bc45708be33b222bc45508ae337222ac24d08aa331a126c23d049a32ca108c19f00260a1c108423d848a08f464f443792361ea2204c91b0b350ce652a855a850b294c3d34099850a02620f2c1e50a45084e0f28c2d042610dc622424583ca09142048c2e85d70ce4175451f8672147a28dc51b0a3d15767618ed48ab33b0476a45579d863b4a2aacec11da5154e74d8eae8aa33a6c756454f9cba09f22a6ce351c95152e7198e4a8a8738d472445419c66392229fce091c4114f66f08df68a67378c6fb45319bc637e2297c2511b95086e69b821a8a5b34e410d452b9a1a348a294cd0f1a49149e6718cf68017002c669452580163342291cc2d0489079629181e51805148e5ff8c1884733ca411c42539e4e08e2125cf291e59090e7938f2c816f02dc65d422d816e32e2005c0b7001632f20fdc22d194102de291824304a6092c05b81fb18d9148e1168ca48a4308b465142399e5608e20ddcf1d03750bae78682ea8a3f3c2c175449d9e12127228ecf0709390ce677183388a373b8419c43d19dbe0f42234cedd07a10f0676c83c084fb39bc13e42799cda09e218fce6b063e11a473c431f863e3a1a28cce250a2f384428acdff0a2737a423dcdd308db08746de42519b160942127cd89049d09266c2824888d73604123421d84aa11ac2368d7f043a364a236c46d1b4111ae2358dae8437353410d423f9a9208fa119cd45046511be6a0822e84ab144412a846f1a7e11ec6aa446f88de358a288cd290a1f3454286ccff08e333a422fccd908af330c22accaf049b08f464d42459886084a11ec43708aa09341228c65188208f222ac455191d10de615840997fe30520fccb9303f109fe5c881f8847309fc11c84571e6d08e611c8f3e84ff09fc20484571e69102611c8f3c86730ce477b845f1dd90ce619c8f0087a30f4477a845f1dd50f4619c8efe87830f04779845f1dd10f0619c8efc84fb09f42348e7c84fb0c7c745427984f211a473d4279863e3a2212bc25708d239da12bc31f1d0909461288257043a366a12bc46d1b5109462358db6849f093c128821d1b3109462368da6849f11ac6da42498492093c10e8d96849f11b46d2424988d636ca123c247049208746ca424988da368a123c46b1b61086e10d824708f63572123c46f1ad508fe13e823f08f6356a11fc46f1ad108ce13c823308f63562119c46f1acd08be12b822f08f6355a117c46f1ac908b61168251016e31a4124422d88aa324a109c213049e091c11f8c668427115464841f9846610dc0fc822f042608b42384231896613142608230874700043f387b70f1d07260e48a5880e3067c03c807087130e8c1c483d0874723541b2414983420e8c0a78148877b0c2c2044335950212c419a439588220e521c7c97f13020f041de40098012297208eca710ba20e3a014ca73005e00a408e449f94e218545888290830306942088161039605540c0449b9502127c578849a8a17127c5404497892e2a02250c4a1150114263938a768a0f1c8c53b45058e4a) (q (ReplayFast.packedGroup 6 0x162414141d787060daa05ec0bd03ae29c208cca7302322a8c08d427f84fe15423e4cdbb1b851f1e3ef8a7a8d6702cc0c286b28f8b093422a835103a632aa096c12d090229fa3e1c03f009e081238ece41063f1c7472a831e8f8329c41508b0707d11b7636f86dd032104b671b83331c710166010801f187e30f409c812d14e21944539405380a601623dfc76f14e518de38d8e2f0c6e09e23dec47514f51ebe6f28aeb1bcd15862b082568f5b1fc40ef438d8fc20e3202cc05904051eae2f285e306ad1ea653c87690eb213aa3d3c7d5072e26b2152c7bb0549197e094865f14e11e962828b1b0a0d181636885ad0c0908864e482208ba7174c2c286d1050503ce0798a708f470a2c16c42078fb229ea02ac20100aa081a3d0ca7719f6120c6828d1a8f371304043820a8e4329c46098720887b10f453a41b38066073c0d946e784121fc427f43c594e20dcc53880bb0789058e53b86ab0276058a158ca770b5a1b9c15842b390ea21e40c8428390f216b420a423b84760a0a092c4c105360aca084c125024e042414647999a4233ec6824791869619740cd43419d8a3b1c20383408e1334443848d1285c304ec28282e111611c9e1548726816302c4059817e8eab10a40cb898f0ea91e3e7228ecf1cb23af413c878d8e363aa23afc75f137a134a1e7c087079d1e2e043831c8f1317942f181908f0f29fc14d87788f0b0adc45645bd831e16f23c1c56d11ca0c723c0c90311591dfe370877d947227e23bcca7f06422aac18d4777812a065a3bac76f085d022e3ae859509f10226044808a8ee71b6450589f88ec31b8451b89f88eb71e4c53d47558006066a3a6c7b909fd1d2e01e86fe8e8f28244fc47458d7a066a3a1ca7503862a8c0e2473f829a1cee13682008b6b1f6c2da43eb92060faa39cc56d11ca0c6239ac7db09fd1ca64958727946a27e2324c92b0c911c9616284eb041a071a077ca710ec200cc077404d822e01340894649946a0b744fc41dd946e12ea0edccbf1982076c0ee819687db19241f64723824a049c5454313950212c4189459980b2014c0ff450b9502142c1dc859907a5142e54084b70a1612840f382868b330a1c2cc472181fa091435c8c2685130a243124689896e0c620b0ca7502c2072c0e145758aea16d2322c8f111f22a3230bc29d0cf213fa181c3030d1107ee0ad8cad14ea32640e981fb196a33222a7c3030c2d09fe322854e84af09fc322825687830c0c1e0431f8c8a0c7a290c15b0a4111ae321846a8493190c124424f8c86093a297c6430a5d08b60ad822c8e3f056c0fd423d83f2056c11e40b782b602da123c1f90c86056c1238e26843b056c32181f90439144e0ad81f90a25117e0ad81f908bd08be0fc815b0c8608bc700447b83f2056c23d447183f2056c2388d2a88ab056c0fc8454849b056c0fc824c848b056c0fc824481fb056c0fc80fc88af056c0fc84571a0d149e00585268a370c0c28d42eb86060baa28fc3030a3d0f4618183d088d30c0c234455384fe154a2a8c27f0aa109e6322827884fb191472f827c8e3b09fc74b471b84fe3a6238cc5d10baa0642389c8f909a515ae53880b506de03c214ec56b053a29fa387c5d10baa0822015c1a9005606ba384c7470e8a066a383c19b09861ec44bb40f381e62a7c07844e78f6e196a272c4e716621392382c45902ca085a267ca07099d1c0604981968dff06fc56981c68df734441328d128df32a043708a3909751bde2d388b08deb29fc1b982ee8ca330fc3288c3c86f329e459083788de7240c470468589821a12378cdd91b72370a377c3031d7e1a1c2ae851f08d21b2e0dd851d06221b2a376c503165210ba372c90f07120da405c85788cf31f443eb81908c9f26d44d64525921e240c192400b82b6149400581d31955002e116800a84ff3a344a08e8e83f329ec0fc867914e214ec13f46438c86193c53f46459cc6398436d864514f51b6e34a8a708d973cbc11c46c980621124363c1590351166e0e5859a8d8b28dc49d89f88d7b1e443d684fe8d7330fc0948c3c8d6f0dcc1b546098c1229da022c0450d651ad651c8a470941057e0b4815f116d1ace018802c8d57106407182348d4b2c3c27643cb94e6066c2a283ca8d4729cc32485a308311a8622c84428cdb26d4336469b94f6137c270853b072e06a234cc9a909751a5e3dd897c839326dc0e442a385320a4e15182928d2b23ec53d469381360ccc0cb46918f6e0642347c073032d1a3653d82a703361e6c270463f8c7e29da267c92b099d18fe51b813c8c6318fc270400994660022086c8ad0c6222dc086819a8d1716bc45646899d7e157430b86879d9e3b441768eb11d711a1604386668cff3ae4765434b9a221cf468942139c2e38ac72041e594ee0a9c216834a81fb079407e82128cf309fc01a81f88cef370c6ec41d3997e074c6604675832e162c01981aa8a8f21042a346718b5606420adcc6302b63182337cea51d7119b61cb83c68cd7090c129466999ce33ba333c159040119864a3865a8cbb34443a08d12878f05641ef413b8a0a04ec2174009939e00221a2c34502220f1a32dc79309fd195e16082bb02fd19564188b371065193632681908c9f35ec14e8d7c8c9b00040bf46459cc20dec73146439af615ac6be4615881a1852320c8b7021a22b231ec72b0c7918fe58584de827b) (ReplayFast.packedGroup 6 0x139646084e491db0f9c47648bd9a2222f4689492394e624342d78418924328dc388491f82a2137248ec2b7101d246e53c865110d910063cf84008def230437b47978dbe1e5a351cb1f0d451e5e2d688108adf1e5c2b745518aaa1e342a8491987a21b2a48bc51d14ed158e175849d0ac523ee0f388ee9097219442546a3819a034419e4345868a0a9a2a8cebd1d4a3b3c75c85510d95033e06580cf0679090606880cf07da090458686a28f63344445d8d12867b130c4bd833d0f6219f40cd48ef829a1372468ca41044122d633e833c8bff2a0418085fe85f7183c29b82fa84ab056412a47c18f820fa429d81a8911b23ec0cd47c581c613d238dc989131a2a32388c8ef03211c364c7819a8a3b1eec28e466b92520882252ca81094a131c25046438e221c344b8456383760c44335451d921a16bc520880e860b3ac475c856284af14741884255898a281c1ec404391a2010a0fcc8b5111a1f120adc305111a22d438d82570c8607e40ad82551ca1086e18288d104351bbe46886ee8a9f23442a74523860a148a29fc3050a7d0c8e1828322847b223411e4247860a223445a871b048d144e44688b50a25117e44688b508bd11ee446847a88e3223445a847088ab223445a845481fb223407e4351916a0d4222bc8b5111a115a293c8b50a4d002e45a800b19c633e20ddc8d103750c464688310922b0c147024913916a3382488c8b519bd24161828e0684d309a40e681ae92031bac0ef48fd91ea14ec27c48fb8f6216e45868832868f29cc3b783ed068e1062479c90d0a8a189a477c3570d0225c2476c90d0a9220b2474ca411252239e3dd897a91c70d8455d83688c271cb430948db829e13722fcca410bf116960ac84b307b10f2e254835e845f29cc2e5890d0b4a0f2a10ec8b5060a223410e85230f5e08ba365c8d10a3e1b2a46ccd1d19ce144246bca07010e29fa469c25d1515145628a823287ff24ec1ff402f8136020c0cb4027804e00bc19f47af9b9e1eba468cf1714863c62182cdfb060a37ec4348dfc860b29fc1828dfc8f33342c3cc48cb94e60f54026837f070e1852462c20d09d512d6540893b099906c62588a81098a06c45a784b491870a8458482908c6702f42e58633064922f63998a769177099413081968d5b1ab40c48a74916b33543718cd691572a042588301090d1b8e53c86e314ed0c4e54084f706020c4a1fbca8107ee125a452c78d1d79228e28b846a9143156c2b0489f874a12cc1e3489d86ce2ba41b24363870602d41b1489b870602d41b3424d911a29cc61486b9049922664588b45115d225e0c882b309fd22561f386548e4323ac34a8368848b22341228720911b2fec05e8bfc91131b4c6ee473590ea1cd21e3c449078d220e1b980b506c91f8e27b83128dab1f743f1819087ef2bdc1fb46518daa1b5c0c84245848a03f43288c2890e716bc45c418d831a062c14b45dd94ee1dec2ee486f806a137a436ca790eba0b12405c2331a3634ba11fc14f07b1015e18c8057064108ce38d823284371c6c2948d0b0436347c2978d330a7a08fc19186d30a82377413f8df30aaa381c405854e88d71c6c235486b8e3608fa296c71b0a59217e38d821a843b1c6c10e422f8e3608ba42ec4c102b20f5c57a83d8860724ec4e489ac80873ac41288ebd06061574752854f1d3a0eec767402d8182010c01644a7894e12b440a485b895a13ea07aca71006603d2334ca8110ee12ea04fcd1f0f32120c334409d813e02741ef4859872e252c4a083d890ab29042d6880e909f37944278de6909b25c45a489728ac73b2c76683bb1d3a158a425ca070e51211e002819a908b077c53c48318bc6077a417c4c50962133238dcd3d04e234ea05bc71b016e209465a40b7816e3332412ccbf198232b456b8caa904313dc32cc3010c49194e32986590335023e100808f0405207e14d83d6903b16bc355478391ca15b43c18093063101160c680449037176c2ef8190902b07440e68a8a9023161c20a480f915a2d04457480d921e240c1b4480b9c363b3c7178ebd1c8a1f943c64809993214346648ccb03a632ac2364807947a1322402c87b055d1e8e18f8755890239022fcc683139625c22a9ca7b0f2a17e22a8cecb07a114a62948d0919f5043e276810f09f109f613e8552849309f42a8423384660922116c22d19991c6e05b8cce8aa71c6c2a942518e363aaa127c24f0c8609446e64705849e3722369c24f1b8d09e672d8278815f02bc3d145758192251c30b8a7a85ff03142ba42a385760bfc151458390ca1b4a077ca7f0982160a059c75d01dd0116059804489cf1f4427346ff831e1c12330c7dd0cc115c643d85708b131b5c2c4857a8b7f060c2df4211801a0842368c4c5143d1ace02186b28b7b10ac3aa43b1876216f2272c4e514fd167e37f8a748b031b442c0859f0829002648580088c1f183c53d45c58b8a29e2113c089044d08ae14e822a84530a74114450d8a4214322b3c56714e11f2e36887ca8ddb1bb453b47f38fe61fc40c84803941612d2400ca3909691fde54083d3090d1fd629b84de8fdf05640ff47ed8f3e29ea267ca8110ca28d426746378c6e3aa23f2ce5904f11f8653d89b90a7213523ecc865147222ca3bec8650ef91f5e4328a808f9f24ec54044d39432134a3bec2090da7282c369877c8f9b0eac1d6817e8f97)))) (q (q (ReplayFast.packedGroup 6 0x29860e989b28a07140c2838b2d14ed01c60f480708c3f0afc30f41ed8ede07b252fc2a90e99055e0ab839b01060f7a48fc18f03ce059448f43cb87060f2a0ecc9310efd07560ea81d9032d29764a184e6828f051c0a289ac94b7346c43548478e7a211c45d495f94e23b1c4af89630a0e10bc3a488c309f2045429b833094b303f41228c29118a304a4bbc97b163e25da133ca771482099a509c6d3142511ce12c84728e17032c339870a94af26d43ea89ac94ab24a4068408b94e217540454a538b9627da2d8c5b114ed29463b48508949f16bc2824a4d8a6e13b2126ca7118260932525c01b0032007433a449d9be614fa16fc7d50939085645184830f2d04be16f812f0429291e3cb8513148d292623a8dba948f120c4514a3d8f3e16923f6c7ed09a9148e6e784750a4528ce39785bc94631c644fb492f86de0dfc1b2453594f623d429a82e685270aec14946c784da1b1a25ec79100061ec211cc4bd125d06ee0dd8238916722cc59b88b0945b210451640cf9482033c19e82a7145b1954515c0e109bd08d62d48234826b04d461f44e59436164c272434f8bc20d3a2dcc2a70b72151415542799c8209e2514c34b0865075e05a81d694471c146ee49a5934a06a218acb15062916d62db85b503210e4661f839118791c2e36686130e15239e2628a07090d094e51a88e68487090c12946a38d062132068c6a301a1288633d8972943f22fc16d47a18f4225aa045ca7111ea14d40454a1d966e1bda178c5ff15f20bc250cc941115524ce499856e942b03f42364a139bba283e6f98912941b388c2ad42f186020bc234bc4c30d2d081625b80870409213e4d78915109e146438488a2941736e446947a38abe1e8a426ca410f762132330c7b50cc1280e7188e44920b1954070860e91a711bc4d784748f2f339c67d846a8b9328fc2e446e78f762152135c26b0c2910ee2e8879686173444689843b11a5087667d821c85270c2c1494241848229ca296c0ad018a1b9a127c52d049d217e42f824e8a5f14b4297424b90be14ba0ddc1bb0495090e0dd82428a7f241429f49fd920a3872489c9051c3508b61168912816f02dc489486b9a6a21aa488cccb1221097612e8a708f831f0453842fb85f629ea3f1c865061e1f8a4ddc9bb14f127de4dd8a788adf218c2b746338bae18ca47ec8fd14e102be05480ae8aeb03142ba4125804200740924617818a032430b42ff815a0bfa4ecc39d030e112435048c593b229e21bac4ef06e9230e4618a70874302f446242a387420a8a37fc6ff14e919864388660805f017401740658066048c0e7803d00c9010e2a1827f008510962118425051927d61ab879c8087385c7188e450abe010a4a2c3011105194e47286f28ad729cc39189451515099e3408774827330fc61e865302710976133825d0e4615aa4f9c30106e618424f8c0b50f7e13aa38dc71b1d8d1dd653b85af0ee9215e42b84e293df12cc24349ed8caa186c025890f022527ae34088d0845f29cc3b7822e80eb023403a4471830a060c0bf446b88e211aa4f4caf106c50c263b28759061126764ce8ec493b729dc520876d13b5279e2d683568a2b346c28a44fd9c4638aa14ac295098613f40cd408b811629c226dc4df167e136a367ca770d021b3c28349e189661f3424346219c8a18824efc9030c3523b63dd88ec8ccf12cc33349dd8682086a3cec6d5124a0642269c8f5136e134a287c7cd0b490d461a8850e8ecf38ac722804289a71d9c269456388d20f042b1431188d20c4227ec7b30f3a13f23bdca77148216bc3bd89db8d061bb20d6c1af153e06b20fdc1fb122120264048910922b37c448a49c5936a1abc35886d5138927662e5876f1375275e53a8cad03a60872327c9b70ece1c4a099cc3f026630f224ec9310c9d0c4617583c103761274125831104711dae1f08ac507b512ae3b584ea86eb113c255837504ea13ea09bc3ad0f9a195c2ce4135987a04d409b47078d5e077c36a865a87bb0f7423544319d8a3b1c198842b085210c2329c0050ca5034606980cd01a21c1a4e9c42907c1259675e86ef0aba3a9474e83bb12c927463f2878d0ddd145e1288ebc844b012c11243dd8b46145a1ebc3dd15ee0f5a2dec9910b7926ae64c8a75195a074c4d549cd9bb226ba2b5c56b1515080624784790401272e2c581aa938b0fbc4d649bf84c211ca4decd3310d526ee366875d09d526ce6648910935f37bc48a49ab88da0d424d3c1e703d205fa4d2c03509a90bee47a82fa934707a432b49498faa25224cec9531d8d010e3f28e41008518863f286208407080c5618204814b0294239499b86a233c24ccc58b038d265632789ad072e0f62021c31f0085168e1a8851087ff0ffc54042418b4609024c6c49d062126266f789151c2d0c1e18389f8930f1ec4002879091b333c446c49838d4e29e24bcc0050865259e3c68f0512cd08ce1198cf11a5e236667d87a11a0a23624b7ce2b0e3925ae697823280eb01d40ce49679d7a259676784690d9504de09b8a8a92c324a432746218aaa1e34310854e92a710a4215819685f70a9c17d494b8a6e12124a4c9291392193a493c79f136a249a4a2c27b022d24e633e899112e524de762842b1d8d24d614b835e8b5706442c4c5ab0b1124be1ba84fa8ee724ec51a8772924f19cc4ae45238a32148a492c7930e99) (q (ReplayFast.packedGroup 6 0x28d41fb4615873e18541ef48b993222882266c93d099922362d388c1117107962d9813d03ca22320e2ca75038a2a9c0e347f1927a1fc44d6441994e616bc483876f0bc21062212c4250e451266498849895db12bc001812c95d70b743bf4ae98c120a9a572ca4314720c5a571c2b310e11266504849895c30dcc15e43a785920b1c1d3857895bf0e5434743a782ca0e9a359c2c90d651146228845b15152b761bf836d11390aae42082aa95b30ee414b43a782fe0e9c46d47ed812a0f1a354ca7b11ca1fb2129c9c904a5196e33c865a8a9f385c718854d04fe1554354854e909f02b405481de909326bc42788491bc92b5e15384c30cfa25f256ac9af1c2e299a564c31f141b28347214a1d8dc61b6434247d98b4e230451c8865143a1f62499c7e912652ae61cf868f832e0f543474a918a76137a51ec29d14792a3e18081d6857b29c414682bd032d29be2c288c294bf29ec56484e08d0b09b43424a5d82aa072c0d64a4595020b741f946a1830e1a82162c2c509d629d410680490312085a4f7c9ef150128c632e8a76846312cc1188a80845b08b465f80b70e3e326456a8cc089af29dc52284d68bcf02f42f340cf819e29ea07ac41101e91c063808a708f3b0a2c3ce469b8d4e29e222ac6310d3503ee1c1890f0f760b3a014c0fb00510f0622a83c0945b077c53c49f194de2a024f0ca3114f11c2e4f08a8081a7034c38549c1818a297a493ca2d14f5249605e89f0923f286c49343e592060f92476c0a911d91cde05481de82ef05dc39b488183d22a42438c92d1451072647c81c88feb1fd453d4141827e0502139c86104e507b60f68a72908f0ed448f42f185e22a02272c4e514fd1dce3538a78899b218c492449790ca1dca18bca81062e125a24cca81099a2d1c24c47a58f4a29da18aca77062a142231ac20d0c69011e16080468e831d04423464f90e229721d9ca050c9d0a4e1d982928877219c21d458990ce1622296c8810a590e261bb8388825b04b471b4359815a03245408a3506b1076e00e801903b50ea64e083a88f830a8413887c081db00d40764403880606e22d0c58b035913c61ef84f1035d0c1e11b83068aff15fc2d04a0b941629ea45bca8f15011a2e520868a834b069425746ab934e2ae2207c6ab03350f8e51a88b684eb2a044d385fe84d7130414c83e281eb29c4207828d01ea09d41354ad38af2208248cc3a5041d0c167588ea7060a3ae4768891895a329e443e887b03bd2b3e1b8836d1029207e1b8836d0c290f96487890d07ca2272347c29b0ed518663ff82a70ffa043a2b3c953103e065a096ce39025a186227dc6d914121332278c02b0d1d010602082ac820f077c53c40f581ea159c1ea410394e60e0c024804c820313c427d402982420404083810301fe00a2380ca7f06e601ec56580f3063a016c3804acd8242159a565ca7f06e601ec18c460b94f60a9c3ea894b0c152b2658484d091db27244764ac785320f6a529ca5314f129ae1c18a6a834f09b40ac86c7159e069a561c6bf037f2b3c0df4ac19482169c407460f8caa035430744ed8eba13b415085370b1e130a55fc37311352af64da8a7a90032a0443b880116961be255cc1dd14ed2a7e53b863d0d9a16c2533ce310a9a09fc2aa851b0376095c23486a99d9e3af43c687e5093f13f47234291893e0a44276808906ee0c62034c6a914f100a603482ad0052065a466c8c7119a2a32514c7950e9926365238a291145091e123856102b6120470743c1953e25aa188c98d0622159453383c0956f1e141974ab59c860c7a3a3c6d90e8d2ace53a81970b1601ac3a143a3821e0a9a161c5e50bc60aa40c882c307452ac653881cb0b160a3415ec08101e5011615e8044955f112411f4aad80f603ca428c20d04ed1d5e50488770e51111e53c87570ed213aa1f1c15907c50c467588ea71d720c1476883108433111c42882189557148453a8cad196a29824eaccef14ee342c04f46a393aa1a8a554c9030fd61eec4164aa5817a0d7a551c44902b2162c0c381ac9543243c483836491ef23dc53d4a69872e26e40d744b9897229a254fc2450a4232d44d988d88d9711a436541d786e6075a54eca8109660e7c2434a9b8cf215ba3fac8410fe911ae67e846a8e371c6c762473b80f21cea54cc38706fe205254bc29b0b152a5653888f502392a4e1ce83d5078d1cde39b85728db736e429145a18b4210521bbc3770db52a46006828700fa067231ac2b70c6a044a3f7c75d0982021413887ee83bb2a0437081dc951f1b8425d4a89950221dc1f94a018faa27245444669950228d433446c984da1b220e4c76514020722544c7bb121a20b2429ca7b0faa0e5c22483028fcf0afc31947978fce1e22329cc1314e229cc61486b90f2d171637185c4888f18f4429821884e71f4c3294239888e13c413982388e77056439d4a878d2a238a4fac4f70c3d108e14589f4883b1074211872280eb05fc4d380b100e90cee53d87d506751afe10686be950b0c8c2a04a8383c625d2301c28103f90116022817e8283050418a860294fb17641b04a6f934e27ba536ca410ded200654086e1100129ae254836690072a0436c880280df01bc0ff4a6984c607fa533c2ed1d951f2e2f187ca8b570a2c2d54a6580da01cc3a146318c6229ea35fc1e30d7e085a131c26304be065a531c1e70b7d) (ReplayFast.packedGroup 6 0x39043f2831f0f1a3a9475f855d062215842ad87d5098a32b407a833704da292c0e98c9914e61ae461480950f62087219bc66d060503d612a8852805f0a2435780df05ba1a7c35686a70ea21d4c142815f1276003451a80bd0bc6175c3d6878907b61ee4296829d127627e42628891005e03d45398049026d03d63b5846b14e624ec04d84791276243c19b838b07020f8c32080f5066616f44bd89c888f311e44e489ad072e18c408c860908ca25ec02885bc88f3026c5398a65051a046431f82b7097e22c2235c3010ef10f6e53f879d14f500be342826d02b2021c249849514960f6c0ff802f0ef10a2649d8a350ea61abc06f82dd13f213140af8a73001a212c3a388d714fe06d432385e30f5a1e244388a7a836b079c39f41ad94e6012409b864713e6060c0a7892d091e236c0d681b502050a1e262882f160229fa10ac21508d50a163538a7482bf29ec2ef85db0d5e064421186d514fe24141808373053a03ba006c15f14fe005400684b3134e12320adc15b0621057e0068013050e11e451a80bd050a057c23e828908f2243c4a2890288fb29cc2ef85e113e60dcc44e89c90f7618a440282f305ca099a144c00d00260a1c05e8289056e01c2144c19f146a20140ef428588f2067c05e82070f5a19620afc00d00260a1c23c819f146a02f4144893b001a004c23c8a770dc20a140af849716021314114415f833e057c2f2847d001a004c14384b1053a2b2a23ec90503bd0a2653985e113e60dcc55089c903be1edc3148804850b02f42f0862f0c5a0a244f982a48453005400689a70e75057e53b847d127611e40cf8a35017a27cc4a2890f03be0c0c3db884f0c36241443d84e10bce057c3fc8229050a17a223ec07b001a004c1438479033e28d405e85d70b9617541448a73040e25140ef87b7121e241443d83e30d4a0a74447847d1595136e26d8a7a891b125c39d447988f2123c39d849708f212340cf8a7b0c561abc36a462b81be2b2c14e819f120a077a314c62b0c5220b2496c14f030608fc54b81ac8e7313bc1b8836488ff0164099847f08650c4674e8ea50d0e11a4175831103750fe602983f9023118c652e828c89ff12c458189d312ed138627f89570ec1104e4e48412884b18c4270441392fa25c420983e0882310ac20889c912ed0e662128398890b29ec2688485053a1ce248ac5cf09e11d562af87548b9f02541ec44dd854e05dc2e74401943610020a5c14b02ba0ee426e490581920b744e0456f9c1e157c50644e794e217645564145925a15bc0a284e6881f103c416410f94e214e408745b394ee1b343b785b290e7078c0b288d114ed215e53d88411209146643f8a8088c326bc48a87af0a3107f61c5846103f9200e53d87d48f0b1a7c53c46e5948221ca1bbc37711ea1b9453846a5817e1e140ce46938b5e22ba25fc35d00061a4a1f4c31d06360ddc14e84de82fb29dc0bb8a5105b5040625f826f06e204020bdc3b911dd05e635283e882eb05ec0bc817502fa191442b473d8e7a29da10bca8110ca200a0dfc1bf042d29f6091803301ed293e51c8a4e894729d465584a31611298e4ea89bc86ab26d43ca8354937f1f744384935815a02a40ef4897853a2a423e0c7b9112d06960d2812c8f031f0471b47118f761e021dac3b514c51bee0e58153137d14ce1b98a7c8a6314c429987af1bb908ce68f8cfb1a1107be0f78c2901fa202411989ab0d4e29e22eec7d50f76133438843ed8876108a1a5c383016a24d20f7c1ef18260914404823313561b8c2ee41ef960a29d40c48b0503f608cc4d58245182229dc53c876f0b9629d46938cfb12d6294c6738cef1a0a346c1a581ef003a001437d83ed0a8a15ca0f7c26d0f6200cc0f74b058dc61772236c24508d9191e1808b048ae716bc486864686b71b8c2754177907e20f40bb835b0ae51a363468a7a8cbb29ec1a5865d0d192b7e09a844d15bd24d632b80471269252e3ea8626879b0f241e681ac8d1b0a9c4a5868c96170c0417e4aef84ce0aca4c3c7f5108214dc57746fb99ce33bc6938a7719f634144b589871a3507de0f981f7035116362bc838483df344437d81ef0b192c2665a89b2846b29cc40d823503212c1e69389bc8467349c11942278222089a582c657157d2c0e0108023003a12c455c43cf81120f3a580ca3510ca27e257fca790ede13aa466c5011199265e6848d1e9327264c4cb8a8c95fb04cc4c349cd9b9e11d44e6461d8b2a187257dc4c312ed2be64e487eb13592a0e2df8a8311dd0aae2a282aa95ef047c457441b8eba106a20cc8d31c2d045653985af0ede0452207c0e7106d045620c8907022a103a09dca770ede16bc09d49758cfa2614494897495eb29d40248ae394ea05942328216871b06441c68ae2928738dc1948e388e23290421d87108933126454047c1919a38e22fbc9430f6e185a20dc58f118501ce43e85f680db01cc03681c4808329d40e78040882f29dc370877484c7072c0d5425b8f8229ea084c109082e106c391425984c6096c131825908a1096e228825b032d254e258895313a60b540aa819693a70a6c4e94af38d3e29e2577cb33090922f645e88a2909326bc4248de6921329644d5489d921e242444e4aa7872a2b7c01082bc802f054400b89a7096601522c8ca73121a07b2270c86f09c20e5c2c8410b8a12042c2174a219486))) (q (ReplayFast.packedGroup 6 0x15c63aa856e81071dbc40e406f810601ba0c9c7950ae101a60c9806914e9133e14b84ce8c5714143d280530a0d18a669389bc8c0b2a0443d86f88bd312742ef848c8957172c3ac84aa864f29fc40a8acf064e0c72251c2450946326226eccab09b9179e50784c50bbf1ebc6ec45db8a0a1afc281453b8a7629ea2dec97311721c32122c24513662444412846c8a4316bc29041bf837e29d22ddc903021916d61a8841b09f515ee717854d04fe127c7158a670fca3b14763853113220c7c5768e4081df0dcc077453f83a626ca298c25112c914b650388650ec105a60b3816909a1149e16287bf09d51486486880e8a2311b42d1450d90f21c4227dccfb0b4513b61b7856a89cf341452d44e19536064207ec0fd136624444128a1489bb0a1465a89110946326450a44cd9852078460942878a4e0a1a11ec285047913166fa8912892337d44fe448d9bea14fa23ecdf313f911e6382853088d71c146ef445f8da614c2214c6d31bbd108668e886a883734744b5422d845a33ca209c22d19e9002e116800a816f02dc6794401816e33d21f3c0b7001507e60fc851087c707e46784245848a14321edc2450a4103f607e850c87af13b4538437791aa0dda1d3c187074d0e6600a84e68717243c34943818192196a06fc93d01bd063e2008a7e8297063c0a5417b831605ea1b1c4fb15010d5620d8a70866f2b3453842ff942e1d7a0eec1dd150105260c1814885c302b448242cb86aa29ea0bac66302e905e60bc8a70858716a436f857a802f003c00b42b18fba1332055c0ab11d90aa605687368283050453b4255920e0acc47041c18fa61bca04fcd27195a08b453b8cfb0382296442f8aab013d0876656822d03f60874693885f137a29dc4848254851321f430242878a52298c42f409f813e26f2142c0fd0a41095667a8cf10f3108fe53b8cfb0906265a10ec00b19ea14a210ac2dd0df1077649d81dc813f33d4684809e841f29cc61486b9047903de14680f6840729e40f0c76f14a5070667d8a77001614ac294848319ce33ca0c6c09509e105ce4e48960829305940a4416f88be0852074c6db14f501166e78dd91b722122006c2bf06c5001e05e8a35001a29c42eb85cb0ba2175415480450f761d4c3a886af05ba06444fc80e9000e06f417f8a7a800f1244245819105ba1eec15483a5073e088412989c90d4e00241f3857501be078c0b8813f14ea0c0c086818910a605cc0b7890f11fe2a341b2800714f6193c3fc8a7f112a1ce41b6804b031a05641eb40e9801a29c42e885d50d5e0b740c88a7b0cf217dc3dd82ff01d106f633c8a7a831b29d453984210852109c5458281009a2662085c013110103a642985a481bf1fa43a640d981c21f12029ca75041a078c5614045808a003453885d10baa0aa40ef86af10f6122c53d86d5137e1d3414e85a510a501160068a710ba2011443d81de808b003453885d10baa0aa42eb85cb14e60e0c05e81df008a000424a835f05821aaa022c753146a003453885d10baa0aa43a885d70b9602f453986a714ea01240ef87b90d5a27e42628383008a077c3dc870714f5011653f83250602081c1608a7b0d7a1d34438829d02b2011453f84c5037a01f415b831b0b620b8445887030006078445d8202808b195c3e685bb15061dac0f182cb062a042c15b87030b7a014c08d402f8bc61e243f9874c801b1a7c357802f09ee03640178449074a13dc006804501d2243c4868a73128a29fc0c680df0966125c0e087ed0b49036643f887710f6219416e881b14fe03644e48a73110603ec53d40e98d5e1eec51a88ad01d20f9c3dd8a35115a00bc1d289c90d5e13dc00680df0966087411f82bf041d08fe0748629105a29cc06c86b3032200042ba8aaf02fd08763538a74831b062c0c6858c838309b40ac8449074a1b242788017052e1632022c02f0d5e0e940068a350bc2178c2f289030f121e5c1618a730552000414e80450dc61b64342875b14fd0116143872712b6087422489c9053a1eec262895b047e104c02281c0843b2abc53a86b302fd070633d810c835b1f5453d410d881e04320afc087096e06d206fc92b0f7600bc0068a35017a1d4c06f86af10960b7453f874713f2131446b81b515a6178c2da8a7a805f00bc3538a74805f1a7c01787d514f500be3578303109e0b743a981ad0d5a29ec429800d005e1f3401886c6805f214c52e802f1276171c1818a3513921d4c357884f05ba27e40b987510012214c3dd815f017a29dc0e08a77060624ec51a87530d5e213c16e89f902e61d4400488530f761e7412a86f701d20a7426e81a71166221c43741c194fe0704487861b0c8213720e0ca7705ba1eec53984ff051a046415b871105e6251447f848f153e1a120d6c9590e5103d608b890f156d00be0af8a731276003451a80bd050a0124357869f0ea6037c3a886ad05ba27e42628289005e0e0c1ba813714f603d432389f3035a053c24784f3089a1f5446d81e3056210bc0c882b7120a0e6408c40f582be30a407e8521016e1a7c4048cf50d4e26ac6788799001614a469389bd049e29cc0178db90da614c453d828500920a2400681371c9a3a7449d8a350ea61abc06f82dd13f232b435681d319323b5c7118a7f1c1a120424b879d0646150467388d90ba209fc4b58c130ca6370c0e088d31226385c7178e2b1c8a) (q (ReplayFast.packedGroup 6 0x385c608805a80af39340e98e9d13921eec7588ed7195a083446887a709fe078c02981c705ae072c2c58abf0af6016460880571c2d03566e78a23141e36e46e18dd9135e385c190405b948e282a02bca471415010e04d876a80731abc3a8893b05ba015a012c02501b600de3578a44804b009406d8a7b0d86012c0218a77006e10ec35789a903be0a2c3da8380806f083453b876f0ea21abc3838a7f0602116453987ad03120cfc1d786ff0962067c05f81df01920c5c2528039006e2b3c19782ef0632016c54b40438ea229ec53b80d514ee290401286c30096204453f8a7b004a12c44e4830114ee1dbc5398a410ee21da43dd80db0ea21b0c106804b0d5e26a4468870712f6078c029859f08b610e4471869506e62b3c213838f078d00960218025073e05b453d875101aa29da0b6c043004a0e7c02586c314f61d4406d81890d5e010c012816d1e0a29fc1808e0f0faa25042e381d30c7232b41428cb50a7e1a7c64c8a1513361c1c7268ed71a4e11d471184130016083475889490f76272474e89ad07560eb44db8a7709061dbc3b4877111a229cc3c0829103c612a417481c71b9e073c6dc804d043505b64a082dd073e015e1d987d50b8e272451a822313f227fc53b87690ee20a24516871502da2a32021c0db0d5e2912012ca7b01b61abc3ea802514fe165447a84d3051629dc3b48771087606443da83810f26267c27488bf05b6297a012c6c314f61d440258025092e015c180820d02520bf2012ca7b00960834361869f043a349c6568639050a32d429f841303a6326450a899b0f3226f40db81890086009202bc0d514ed010e180812905f9009670783010ea2036c35787070c721a7c3ea8d270eba3ac44a489c9115612c40f784a108f2290c53b83230ede1da43b88a7300860c0445581ef1d3a393434a88f911e2238c38d81d10049010e0fb8301129212c453b8e0f064633ec2508a430d3e22ac0f78e9d13923ac478280db0d5e1c1c72683970f4e0d5c2c285ad0186010c0e88ec51d8e257c1e4896306e6015c5198502808716b43dd89490faa1d74021881910522a3c52f88af0eb21bcc08f82d083ef00943dd830111c60dcc0ac85a503ee0b5429d889712720e8a012c8ab0b4a07dc14c802504e907464e48f051c1e3b5c23a87a71b720d5c6e1819f0eb6153c4d78dd91b9e165c32b41b786021abc53d87d50312036c3a886c3041a012c16e85e7067e07340e88a770ede1da43b88289145a28e43b08a7304121ed458185c7105e27e430b858b046e1a4c02b81b7081a0dc440f86891532118c30145e78d5e036c16e8a7b0faa1d444e48a351276088c2e389f914ee1da43b88289145a1c540b68236895b17742ea80d4825310141fe81be81ab27243dd820d00961dbc52085dd14e6035404580b50c3a04a408b832f121e2472150c04b0b3a23f4150802d0c450f2e17b83ca862f2a041808317090e131c2568acf0f890ba616b83ca85231b0c540839f1282012c02988d114ed010e3ae83010faa12c43dd89c9052212bc6e78e9d08ea0ba46dc8c9903de222424e8e4d1dae0c0447183731b7230443f98dc31c1e179c021429181c6039c29b840f0c4a243c441829085ef29cc1c18657017e0bda408c941086a014c110404d88622674207890f009920167078a0e8c4b0a7452f44d5935e1242190ca67126e15ea17bc03902250ba618085390eba204416982e90a721d74169852505ee1354087810d0c4e0a7431288610b4e201419048118a722aec05a8721021d20262eb8728900b0d7444c47f381160fb21ebc8eb0fd10e3e1c783d686cf1d741b38abf0d2a0d543ac819a8fdb108c14588108fd31f7c12a47b78f6e0cfa0b6c7b902da20123e2ca9906c91efe02d82ee8f6f162c25481028c6f370c75e875b0c6d1eb626583870c05131651184c48f4b370c3ad46238c4629ca3cec99b06a11c5e38a8717115918e66148639184d1e5e5048648871f25fc4c0838f05ff191417f478f8b12108a3b3c75b1b72370a013c4b1067e009c0e58ab880873ac47078dcf1bb226bc2a780431d8a3b1c0748991131e10cc52346ff93b21bfc2bc476194120a240ec887b14591d7e3fc89ac8eb711ac2f3461d91ea18722a7ce0f0a9d197e511865e8e0f0acc33c465f8aaa283c38343558cbe0d523acc0e314990d8e540892b06c51d56539863513ed1cfe78280071e051cee48588ff153d1cde3e683e083271f440c9472990ee19e2296c92b0a591c9e43289f88e1b29fc70684811c2e1d9a262c6f109891c1e717878f0d951a2626584c7151515c674e85710abe0c7c7238ea513a119a64a0866889f3021c344432186421de418d8a7101121a543ae84f88e0b36e453d846f11a613142a747038892297237bc9c915511bce3ae8a6e8db708fc67389d48853370c214461d8eba1872369ca8106be165c4d189ee8d932a044d382f0882f1dd420b86e306251afe136815908921aae0c381b28993271c51d84c88d27278c4f28a090c2e1daa345c57913b1181e1b983e50686181c41a888b145503be0778a7e86a7016c08c41bd921a1a2a064c1bd074a29ec06485f708921692087ca7b021e0d4a064c0ad01920b7233dc67d132225f20b6c16d116119e647581c0837b031406481bd032629ea331cdc508dd196e31788328c831dc44dd462f81c21342316c4490b49) (ReplayFast.packedGroup 6 0xb6159802c80af29fc02b83128227039c317410594ee29c4082804b02920a5c06c8948820b041454e89310b0504161cf8a7f11562b94498874710fa21ec0ef40e5857e075a06cc2c90b39023606c808d14f6174415881de81b303643668a7681b300943ae84ea811b023405e8a7f060229ec3ea8007004a29dc3668a410c120a44005839f09620bf41f887bb13920a9c07289c9017a175c2e58a7300160e7c180800705fa0fc41fe84cb0962121c25287d50baa17441ab804b0fce18cc3088949135a0b341b68371072e20541ef81b9029e036434440e5906e0e2407289b50d1903963b5866d0c49036613d82f6811b009453b86cd0eba13aa005c08d14f6002c2e882b103bd02360058a7b004a1d7415884eb0dae077a02dc04b03c61b040e1404d94ee2724474402d8b020642005c00b005900e654083f310fa0882016ca810db20fcc43e887b03bd002e53d800b09ee252401686cd14ed00b6012800b09ee29ec3ea89c90f7611d474e875d0d5e349c76b8e231c1e3ac4275869f02da172c2ea85d10e7e1c6435d81d3031232640fd821d1c9a29cc6148357195a1c7c50a8401075226b44cd89b70f3226f453b8cfb05221e8452084790c120c8c153808d054e23440f18a41136e32b40e981130faa27243dd8a7f09623a741808e0f10521d9c6dc8dc3005a0eb447d402d805a02242f885eb0be60fa426d837d0286039415783430c862332016c2a713921eec4bb8a41136e393408987d514fe12c4180802d009a17d42fd8039159501366dc8e0f1822016c06680e301ca036421988f1148e18f423785010099016e7078eb10662066c533898b1c2e0e4402d402d90520004180865702fe191c535802d0d2a14ec06c8104811b373c41b8a230e76283c0468a750b96373c0e981fb195a30a464c8a1513361e8423a8213135e37646dc8dc284270ac44538e0f1c4638e4109408d914e38bc18f8e390a9a391413f87e50a6101de5398a7f011a01dc1a982ee8543118470b421b996a14fa005c00b0ba21b5c012875d09d5002e005821b15021b645048a3509690a4653b8a410279086e53f8a7b0016252410d86e30db20c4a10dc00b14fe29ec3ea89c9125226d418087bb129200941d284b104361284521813d0c1225ec153895514bd07de4a480c903bd002e00586cd14ed06de02581e30d82167a005c2a114f61d740128a7f036e002c0fb87d50602086c18983351486182409e82a70c36243c14885c315490a86540893b06b2077a148c75d09d5086e06481de83ef1f9c275400b836e388c53d802503a627243ea822114ee2904304813d001623cc0fb893d127e27820fbcc29050a0f9c53b8a41027a182415387d50c36243c5398dcf090629fc18089c90f7611d476b8e9d1c9a383c75889ad0bf226e44d889b7195a07ec64c873b142a104c15b88a7133638e40fb80bd0e7e1ce41b289ed1a4e0db413d82811b7227720fbc75d09d5002e53b8025001624f449f89e08017009453d8a7f0faa07dc6dc82d715ce29dc520813d0c12120c67d830113921eec0e98ed71d3a39347118e0f1d621d7402589ad0bf223444dc8cad03f6078c64c800b082606fc295823f0a5e13ac05e85cb0e7e27cc308873914e630a46938c1106da09ec1408a15137a0d044cd845f0f420c8c3b38dc31c5e11ac382854d148e09fc61f80e304350886540893b06b2077a082c7bb01aa0df42c784f5020a2bda10dceb1095e0cc431041f78eba18cc27541b7836e1b3453b41d19392117441b41cd8fb621d451441b78bae00943ae84ea82db175c35780db0e0d04b636c8a808227242c26440d58f7627244bd813f044101b6540893b13d6291202bc6d90ead014e15f84f7123100963a78024809b3ac447588f10ffa393438d8de715a9009601280db006d00e614e84da804b009427b8a7b129229dc3b786c314f600940e980391a4e3b5c23a8e23195a18e41428cb50a7e104c025875101b6062434f86af0e0e32647268a1513361e644de83ed041a0cfc0e581cf025a073410e8e9d1a4e29fc7078b030962162c3d084790646150413f804d073e29cc277848f051228b416e814900021ed42ba84a911961daa026cf05009a373c5118a0f1c5e39143f2878d0dde3a9418f8e411c56385c4d78dd91b72370a026ca730546040c57184a88073009453d8d2715e21f5476b84751c461b0c6568639050a32d429f8413041a012c75889490f761abc34f89c91d3a074c64c821d142a266c3cc89bd0ea2036c0c487071c9a00e4782805712820eac1d685c7135a26dc02683ad075629ec012820d0eba012c2ca88f50f1e108c3f68a73033e0adc25487cd02260d24150404d94fe383c53b876f0ed21dc452088d112ee29cc3c081e300a61c5433e84a9038e1e840e784790646150413f804d14e6012c414838305ae22bc08b816b06cd01366e7804d0cbd015e3618a7b004a1abc4e480db00723c143a887071c9a349c6568639050a32d429f841303a61a7c64c8a1513361e644de821d12923a747588af11dae11d47118a770ede12b45398e0f0f4211e419180d503a618e43618cad050a32d429f8a1513361e8467d8a7f0962383c5208e4d0312036c2098799137a3a743dd8eb10faa3b5c711820d009620644148db91b861d6c02b899f06ae189452f85ad0ed6030c457806d02ce12fc2bd84330ef2))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c19082d108ea373c53b848307ce33ec2958db90a5e14f419181d30d4e32b42898d050a2a370c4e68e171c62153474e8a7f093e092472687e501b21eec4e487d50226186c20781b71c46210c07480650ade069469381cc83a30b4414040b3801a1b3427f8953156218c401e80b281b327243ea80fb14fe0364539808d09ee003453b869f0ee606240e880071376009411b41d194fe2c0c05a839f09620c041b9826d09f2021c0ac8a4b05321bd40e8826d134e07c4018818101ed074624d820b07fa0174559408d86020dcc089808d054a238a06cc9c90faa036407dc90d055629dc3668a4103c903660068a731b7229fc0fb81d318260f6c1f3820f14c2100429486b918520e7c23a87d51b9e383c7268e9d14ee33ec11f852f0a7a0c8c07d84f71dae349c06c87a1137a05b46e189cd1c2e38c424f854d0492062434f86a7193232b415685711e0a0c0c42981d081f729dc52086cd016a00341cf89c90faa29fc2588373128a044c07d861b009610b442181f5088201941068aa70252214c58542bf8eda32b2140c28114cd0a56224837303ee0a3449683990af108f611e89b2842f27a444d400d801a252453d41ed83a6266c69387a0829f05840fb83730b160a340a7839902fd07862eb86b10679063e64c81fb01fa09143b6818f1851076650a84cd08d9063e5298c128307076435781658d620b720a7c18302ca1d0a089c90f12062512014c0290d6d041614b89f0809b29ec6dc8294801b003427b8112801b0cd453b800d020a01341a44105950228e410b404d801a013453d87bb016a24a43ea89b5139220b407d88571066240c4a2810509ca23042c988690712063a082c4c3123e0a9a006ca7714fe04140068a730ede078448385e103da27dc0a7400d857e0dcc0068a8f1001041653f837314ee0414180804d14f61eec1f289c9059d0d2628e8a7283eb29dc520829115d1078608983730ede0afc180865906d202f40f0814f03e90136046804c8683012c0f642819b86273470b41fd89960a040fe42ad9826291c07441c383860ab40f1820d0dd90cfe53986b91852349c523402f8bca0acc01741ed94e617840f6433d8cf21abc159433580a6044a0e3c7bb139229dc52088d101aa13fc4bb81e3054e068c304858b12a6083401e81c680131dc4004433180161bda197c5450c9615ca190ca7719f6120c27340af8ba202ba11bc6b10d5e1f541d987710ed20a2410481df0b8e2bac3da89ff046e0b6c47f8834862f388c38640dd9d3a3c1470c8e311c8a1f943c686ef1d4a0c7c06e8e40859717bc2f682ca85d301640998ab881cf29c429b80e683cb1dbc0f242d5853610741f041cd9d3a1e347588ebd0aba0c7c18285610ab60732168cdb914f6373c23a8a12816702cc39242af934e0ec40bf42959b86273213bc6cd0ede09da13dccfb07b908d607e83e31336304c50a886d195908ce34a85530fa229ea110c035157a1aa2109c3c3077e1682108c47d0bbe12420fbc021003e006453880b515c1075e61f866518790746259826d02b219b40c685a4839b22f4074416d9b9e288c0b6413f906625ec4b8813f0c3105e63b7823481cf19940bc404598260914236899b0f4229c467d8a7318521ae40738513008906e6689873d1a2106de53b8cfb0906015a0b6ca0f14921e920a7c04d02272a0436c8498820b2a0451b836281cf36e46e140e59336349c3d040dd9c4638aa06dcdb9141611bc24840d1852218d4061404d809a014c53d894880af144c69388a2809b2724494804d0dc629c40258a770d5e037453f80db14f625243ea818700ae29cc2a28549161a1dbc2d980d10b72079431f8a431615015e3ea894906e60c0453b89c912522514471890f08721eec520861b081e015c56b40db94ee29ec06d87eb0d5e272449489030f7629044ef81cd081e2b5c016c78900590376357804d0dc629ec4da87d50f3e044c53b89c9125203743dd8a410846183c56b8813158103862008233160d034606886130ede1b342d985b115f616a434840dd94821eec43385ad10aa29b40618813052901360268a7a81b3266c1f1847b193215a46564083810629ca065c823105626b2026c949009a0414538804b0196039c070814f01ba29dc53886cd030e03641d287bb0f3e27243ea884d106e078c46d84cf06ee249a065ca71020a29dc02680cb0d9a012c1d28a7714e203640c380e5139221340f188db099e27ba072c7bb10ca24ac27289c915f5032e53b8a410f761e7c180837307ca06dc06580e701c2151453980e502da238c1038607110a137a0dbc3a506e60c041f28a7714821eec45587e3139224ac446833c82db1f4c30d40dd81c2039c3cf89b50226136c35782b101ba0dec2d5800d14e5053e3e389b50d5103fe4e488e880b70adc315405794ee1b342d3872f0bb5013653b86cd00ae29c453f8373060204143dd83e51482013453980b513ea220c471892f070e081c02d89c903a22134207883b0cfa066c30485a7041a22bc0db88cf094e1e2a02dca7f0602015c538804d14e629dc082837311c60b244418387016a24bc52080ff00b6053c05481f6829f0c045398883070e02d44978a771482053c02d40ff94e202d41b983b907a60e6407f8210829f1b34357879680b7061c1808487094e016c335404d820a15142d984c30099050e52085ad0a19) (ReplayFast.packedGroup 6 0x12ac53c410583ce052a080c6a714f10376225810081b7079c0bd40d9848a0f8a02bc05715021b641f9887d12760d640ef408d804a195202bc057011a162453d82b103bd016e3b785cb065d00f65398123007a03d202bca7b011a29dc15880570876077a02bc05b1d6233ec614828507ce29dc241852b1b721a7c64c80fd080208fc2978a7300ae349c4de845f0d72074c0ce87a11b8611ac2f4800d00a63b5c04684971e0a12047268e9d1826037450580db0a8609fc089800d1d3a393467d8c29050a0f9c53b84830a5636e434f8c9901fa100411f852f14e6015c69389bd08be1ae40e9819d0f42370c23585e9011a120460980dd01b6150c13f805b1d62041427980531dae0e0c1ba84971e0a02d40fb80d90aaa1b2c7678ebd0f1a1f947228e231c5d044e7068e171c6239143f28531063e39047118e2a81b329cc0248ec51d8e101c4ce8427029e15aa02dc08d056229dc02d843b03bd016e0068e9d1c9a33ec614828507ce29dc241852b1b721a7c64c80fd080208fc2978a7300ae349c4de845f0d72074c0ce87a11b8611ac2f4808d09021b340828af1092e016c2a1827f00a63b5c7828c1301ba282c06c8e0d1c2e38c472287e50f1a1bbc752831f1c82388c71541059b7230a453986b914ee1a7c64c80fd03a6015c0ce8d270f42370c67d828507ce120c2958401047e14bc4de845f001a014c76b8047011a125c7828a410d9a02d42408e9d13e604140068e9d1c9a29cc05a805713e6383467d8c29050a0f9c53b84830a5636e434f8c9901fa100411f852f1a4e26f422f8323011a120435c81d3033a1e843d2854304fe370c0238383092e0e7c08980dd182604e40d082970da5044e53980b513e638340298ed71e0a393474e8a0b1c2e38c472287e50f1a1bbc752831f1c82388c7154105820a282c06e8c130272068414b818e820b393470683230f4a150c13f8e171c620c5a06ecd2714ee33ec52386a71959015e0468a7700ae13dc3578105001a3a74726847519f630a414283e7090614ac6dc869f193203f4200823f0a5e373c29e8d27137a222424e848114e61ae40e9819d0f42370c4e682110a8609fc76b84971e0a044c69381d314ee33ec06e82ac82273864718849f0fca1e343778ea5063e39047118e2a820b0aa41f640dd8d4e32b202bccfb18520a141f38a77090614ac6dc869f193203f4200823f0a5e11d46e7853d0f7627243ea81d3011a125c7828a4114e61204726800d1d3a015c71180dd14e61acc1d2808d092e041206eceb101ba2a0402987d514ee1b341d28449030e002c52089c90552177432a8a7f085a11044d481c681bb304c126862903da22246e1849d139a1504108827f1c5e39143f2878d1d7a15740e58e0d1c2e38ac720831f0aa20c1476285610ab603a419f8cad13b61a0c2a385a70b79015e67d8c29050a0f9c53b84830a5636e434f8c9901fa100411f852f08ea373c29e81d3011a125c2408e4d001a3a7476b86af0272304c126862903da22246e1849d139a08442a1827f1e0a393474e80dd01d207343ea8a770d9a120c67d8a730d7230a4089861b00ae0afc0fa41cd9c1a385c7188e450fca1e343778ea5063e39047118e2a8397061c3818449074a0dd405a8373096219644a281f7125a0a541c3857905aa0e62082c9d9058e0ed4082414f85ea019202dc04708ca29cc0248db9073e29dc05a87a51c1a12c415183b5029e269c3238733056a01c4521805a833b06744cd41b784d218520ceca150ee632b20c7ca7307060e1415d80b50c22011c1ba804914ee09b40ac84b30da6269c3e683f700f2067410582b70e66028c315845308ce13b2068ca771482034209cc2a907d9048622485790d41023653d808c81670a6c109408d801a023453f81210d3e011c6dc80531dae326438f81d31a4e0c041b98e0f1c9a3a7453b8cfb0ef602cc53f808d024229dc366876f0b5e16c439980470546053a059c0b314ee1b343b785af0b62099c3588f050e7e24ec0db40b38d9a1dbc2d788c5031e2904656809f1d620a442d88c1308021dd40ec8733047e078c4cd89bd0f42117c3d28dc3064602cc09c8301157e0aec0a741399c2e309c0c48a0b03a6326453f8a470272072c37d83cd09f102ce5338ec51d8e10ac05941b795d61bf457f414f84da05644d3879a824329fc180808d14e60e0c0288abf05820aec1b98773031229fc16b82cd00ca09b427c8159134e1e6c14d8ab28087010c3c340d986022afc16082bb0092119458181890d4e053a028ca73016a29fc09080810232014437a408d8faa272404680fa8167388c2bd408d98520a1453986b901b23ac44e484750faa373c7078a7f1c9a003474e8a770d9a074c6dc80b30016023432a84f70d36210c42081f51dae1a7c693821d00ca32640fd853d08621d4411a8401064608dc3cc83210f423c140e840b394e602d453b8a4101b21eec4e487d514fe0dcc0fb81890d3e1abc35881b7000e24ec429825304460be416e81e30166122c089810c836f00345398e0f18520a14609820f14c2100411f86b90d3e32641f1832105a211d46e78a7709060f9c67d852b1b7214bc29e832303a61a9c65685131a0a14546e189cd1c2e38c42a68e9d093e092478281b71c9a13dc76b8d27055a15c20dbcf05001a29cc7078c29050a304c1078a61080208fc35c869f1932)) (q (ReplayFast.packedGroup 6 0x3044d3870a8237339c08d413780b20454099863b133a0bba08dc351026d03d607e8cef182229c4682880b083606e407a403f8b32046c027803f03fd069605b8222806b3ac474e84c5006906661388763035d065614e808911260c6a0b7c36d06d505b61c184a9064905a61fa83fb07bd02ce6738c1108da168c0598a7082c329e40aec6a714e9055675287e5007904de27d842080e7161c039412d889205644a781a90a760b9a059c98d019a02ca094c92b043d045609981d7034903d621981f881e716d4405847b01d704cc3d8405794f611d474e8e23046e156c13f8ab505023a9412886870ac63b2c2b28561095e06940dc813300ad02ce67388a315fa05ba055c3db094502961408ea5042a0944166409b9dae11a204cc0c7139501ee1e8807a81031ad40b1407b84260bd203bc47d042211d43e440579b72388c6e781f9048e228c0ed80e9034a2282028cea50079011604c84d880873a7415f403d9d3a095a016c7710b91000e53d8a770006015c3e582b103bd000e02b8003005a053c1d2812c805b29fc02b802d004e29ec180803d00060eb41d583730bb2020447585cb0d5e0aa43f4403d80ae00b453f802700061a7c01e8301031202cc53f84b1008e2b2c3e6403d8bc22504055803d0d5e2be412a89df0ffa29ea016c057004e000c016839f14e6010c539804907560eb40588a7f06e60c0409b838300ed010e53f833103ed00d670b800d85e63b14763842b001900b653b800300ae009c1cf8a7f0962250434f8301031202cc56587cd14f6011c3ef8a4113be1eec3578af901aa24d415387f90e6a00b2013ca810db22a22006c23704fe38ac12687e5114a156417982151d8e06ec4c8820f15da0aaa001c02714ee000c02b86cd00a62a22001c05714ee000c3b785e10b5e290436685050276241c53f800d14f613045448301008600d402b8a7f001a29ec53b86cd0006099c02884c115120c0402181f700ae000c2f08a7703121b34544869f01d6009c53d87df0ef6162c0cb809b10f2174c0224035822a1ecc01a82b510f221d40ef40358f661a7c02b85e104ee062407587df120e162c0cb81ab02aa272401a8a690fe205a40ef88790dc9014615481f08007014402b8027000629dc43b805303b9014653f80570006003453b86cd10ee06c4539802703ba0e0c180807b008601442c5407b80ae009c53d8a7700060624539887703ba001c1c186cd0d8a27fc502893b0d4e1f7c1d48049148202d403d88eb0eaa2384052872b053d000e540802700a6000a04dc6b106ae026a052c5030b62078c10681c480cb11940b0400380ae1a7c53f800d004e29ec3ef8a81096229cc0248a770d9a0e0c05a830100a2010c00185d70552174c0c4835701360192001c00d0d3e29fc54084b10602010c5398a770d9a009c1c18049016a0344028805714f61f7c520818900f623743d5809b032e0a340018117041a20c43048744813729741cb89ad139101ee0068a7f0602009c539838300a21a7c25880430b1602d402486cd00ca1a9c02b86af0d620acc53f800d004e29ec3ef84b1008a077c1ab81ed0f720a74208876a80cb0a3433a8851022d011634f8a5d089a055453f830106ea02d402383730962012452086cd00ae067c14185ad04160ef40e186f501e60c640bf84670e460f240ae80a4808729fc14d8042807b1f4c53d402780f6015c01387eb13921eec01e8877146a24ec06a85ba807b003453f8a81096229cc02b802706621eec3f58903139220dc34f830103ee02d401e818708921c0c53d86b3108601940cb870105361e1c04d8736807b015c3f589c90d5e3b5c3dd8903106e29cc0ca80b51c1e1a7c64c871f004e0cc4609824508021ae461480d90f32088c190824f052a0c8c53b8a41001a3ac420781d31d3a349c35387a1195a05b40228e170d620acc01e8431034a150c50182490aaa08540dd820f08d23b3c45282791c4638aa013c02700f702ac02b8a770d9a16bc5208aef0e21009e3dd80570fd6240c4e488370dee012c53f800d14e6009c43b86d9146a214c05a8a89072a2c0c14680f50329009e3dd80570fd6240c4e488370dee012c0ca8a73016a29fc540830106e6003425880570d4e04a40e38a7b069a07844218051022e019403d8026832b29dc366820d03ea29ea040c08114fd03ae02b85e104ee0624525408181021efc079407b954e2b140ca8199066e03ac1ea807b158e11c216bc941073e1be215aca7f06e60ad20dec7bb03790ad616b834284af095c3438469041e0ad40dd410d9272043217cc1d316110bd6107824285e708dc715827f049a0bba11ec1d304790bbe2aa87e512cd0bae2eb8706857f3a9415f42d794fe020419982ee85ab243433882f2859b3b3c0dd8469041d0afe74e82570d0e11a41078243056b0bac156c55905020bb475842ab8e3a11a47528686854b3a9412b42959b9e14f4524845e84a3094475f42818f1a155a12bc78d1d7d09367188e46846f38bc2a5423587ce14aa111c3e70a5108767818256842b3c1428d42139e0a147a107cf0504ad082e044841483e317341eb41ed8f8206420f2c52714f107663578a7883a3085454040af8dae02ba0e6c1d914f1072e3208a78838f2c2c540419d930e29ea0c7c4f30f5905ee3b88806829f0e94334414b89f229fa09cc0d908ad048e3578a788227) (q (ReplayFast.packedGroup 6 0xf675883bb0cfd00d62e58afe805b202c01a402b8dd621f425d400582c229c4002803d00e629e40158a7b11ea1f540ac85cb14ee1dbc540839f121a10ec01680850dc6044c57f85c10312077c3b2879310c61ed422a8a1f068500ae002807314e2058401e8a79150229ec53f83010b9629dc34f8b0302b21dbc1cf84b3005613bc279805b072e03e4047800500e62a0453d805b073e12cc1f8866c811f126c37185c1031229a40d884f0810b29dc21d8a810966126c52185210f6a077a02dc16114f6001401e807314f229fc04286b10faa29dc4e481bd00b6051c36e405b94ee29044e4877512d226b2015c5cb14ee16bc486802d00b62a04180869f16061f543b7839f0966071c4f786b503b61b8c0158aff072e1d940bb862507e21daa042c16b150101ce53c808514f600f4538866100e5021653d8005007a29e453f86b10faa02141cb885d053a1abc17082d4810b29ec04287d50605021653c8161007a29c40028a7f0b960e740c38449024a1a7c0ac8a7f098229dc3b786e10afa13c404281ff04ca015e5278a76807b29c453c803d14f629dc21d807c807b023c7268c1107b6339c0d28db914e6015c540816114e229e40b38a7b1a4e092c0028cfb01d626f422f8e0f064629fc5818a771c46074c76b8c291d3a1a9c65682f919de34140798dc30f4a08dc13f803d0d3e29e201ecc990166234c70b8e2b049a1f9401e8ea50e3a2ad471b8e39022a156c46480e2811f29c453c8a7b11d6175c0e0887510f2077a03ec2b103bd015e53b8a7b00ae19845388a790876077a02bca7714f21b8401c8a7900ae29fc2608e0f14e229ec4048e4d02ce05840e981591dae00141768db91d3a30441ed8ce7034a02dc27784f3091e349c080869f049632b40fd8c9908da33bc4ea811b0b6a117c6e187a5064601f44698e171c4608dc715827f049a1f94140808f16060ed437084c102b229cc1c18465054612a41fc858b10a6001c0b4818903320792047c0e90ab62ad47528251062215844a18853031206da03ec16103a630a453980b319f5015e53c800514ee015c4a0839f05ae181443e81de80af29e437080391c1e29fc5388a7914f62024726816702c2074c76b8c2914e6001417684751b723a7460883db19ce06941808b0319f6349c08080eb049626f4656845f05f20c8c6778d0501e6370c3d2869f193202cc4698e171c4608dc715827f049a1f94140807d1b9e03a42ad8057156a03340eb8ea5097a09440ad407d81ea0ed4260815903fa0a8c0b684a90cae0b0430881e900fa0cb41b6808f03ba1a220b3c00502c2059c090ca81108e0e7427b89d902420b1c164830d13e1059e53c816102ce001453d88650cc205bc1f982a905c905be1ce884709ee04840cf884482cf00140b08a7f02ce2a040b5c31309ee170c4ec416794fe29e453b8a390dc2059c180887f0d31059e5388161000a29cc53c815914fe09ac53d8a7702ce030405f89a90d5e0abc35881d082cf059c34f8a7882cf061c2248269073a13041e380dd0dc2202451c840b01f2116456e8a8b031e2b4434c406d8b961dbc120400594ee00145408a790dc21ac403640c5840e1f4c1af400594ee30441ed8ce7034a36e40b08005018a29ec53c87bb14e2147453f890d148216bc45789c900b605bc693824b03a63b5c7078e231d623a7405b81c50d3e1a6c7268c9903f632b467789d508da26f42da845f1b861e94191800d1c2e282c0b88a7b0faa272452087bb037228c43c882a702d6059c4bd899f14bd05c645185a319f505be52085af0ede105c189867d0dc616c40958053129500ae0ac876f0b962bfc2e081890a0a00ac27887410fdd03160028a7b02c229c453b8a790dc2016c3b785af146a172c259893b0d621a7c12989eb07da214c0c4857d14fe0564015859b15fe14143a087ef0acd001653d8a7114f2001435786b107da29da04ec44d07b20f7c04a841f032d00167118a7102c229ec0628a7314f20274357816f1c9a383c60883db19ce06946dc8d27049602dc34f8c99048a27544de845f0646074c76b8c291d623a7453b8cfb0d3600146568dc30f4a02cc20c800c82df1ac417540e3897a275a04eca71013a272453c8a7714f60aa42ee409d818a2a041d284f714e629ec0b08a7114fe0c4c18085c303d605640c3844901ba09ac31684430faa02740d4829d05a61f84134845106fe05ba062ca7b14e229dc0628a79109e1abc1f640c594ee29e4370803914f229dc0e18a7b0faa27240b08a710dc2001c3d48159127626b44db86af03121e9c2e3884f0d4e1eec129800915d605c432282db151a1b4447f8a25144e20e419c8409086e089406687f501c605d4115825b018a089a0e1ca7914e2070c2ea8a77000e1b8403641c394f229dc37081c314e229e453d87bb14ee1b8451b83a5113e03244e4862d0faa24e414e81e1054e2b442bf8a2c83c3268452f40eb985229cc60883db19ce02dc53889d5132e03ac11e81b912f10776226861483b72a041808a9d038e1b8c14740359b86376401a89af0f79071653c85cb11d61f7c48388e110ea21e40ef41c395a20fca0d8c085064d01ce2e586b103be0b9403940fd8d6200da07ac26f089e0dc442d40eb87b6339c05b89d5132e03ac11e400599ce30a407e8cef1a0a29cc60880f51016106c00287b1026607e20d4ca81017e) (ReplayFast.packedGroup 6 0x1a2a083ca730b9601b206cc0c900a629d2069c16d05320a4a036ca7b0faa26d453b8a7300da1dbc2d7890d15fe04ec171868c819329e4002802d15021b8c064887b10fa077a064c129150102fe4e48976805b02fc0168a7915021b6401c402b950203245408a39005618140ef40c98e1e251c14481de817f00140168a79017e1ac454081290d5e0b7205fc02d14f200145408a7b0d621ba417282dd137d02365408a3913522a0445b86af02c900de154803680e729dc43d812f05b901464e481f50f7620ca016c02d0d4e29e2016ca7100e600b40468a7914ee1eec02880c9000e0a244e482a912410236016805114ea13dc06489d9074e067c0834051817e29ec53a8a71005a29e40398a771472014453f80d3096203641cf808d0d62001c35787bb139224ec14481df05ba19ec2fb876a811b29ec03980bf005a29e453a87d514e21b643ae808c80b332b41cf84b114ea074c523813305d2016412f818081b31f54538875d0016001c3dd80f3139224ec09f408d800e03cc4e484eb0c32023202cc05915bd034e504818280a329c4045843b0ef900b653c86a700a201cc53c86b114ee1cb408880d914fe01cc05f8a79005a01442588a7b14ea29c453b86cd09ee1ac41cf849b1486034c3dd86af0522272406183f1004a16b43b582cf03220a7445480de822319f4520850313ce2342069ca770e5a1b3453d87d50eba26d435780d312b625345088a1714be171c4d6883d139e2a340be84470ed204c438c82cb0a01034e53b86af0ce629ec4da86cd0faa1d7406987130b0a27141f78191139e1e5452f895d107a05043b4899281b329c453c8a7b0d62044453b405194e229ec03980bf14f200b427b8a750d62046c7268dcf08ea349c6dc8c1107b632b417c84010446092c29e87d51dae29dc67d823f022a23144de8e0f18520c8c16880a500a2045453f80bf1b9e29ec23a802d1a4e36e460883db14ea32b417c84010446092c29e8e0f064601cc11f89bd05a229c453c84f70d6212c453b88c5023639343ea8ed709de13cc1cf82ed0936388c26381171d3a0fc434f8c990ed603643d0804d1c2e038c715866d0fca18940428841095d014600589491392195474e869f108220ec13f8c99095e10cc0e983c1148e01340748e170abe03ac071827900a1046e09182ea822f29ec4a4411594f629c453b8a790d6202be35783ec805b02bc53c802d062601cc53d8a7f011629c435782b10e32246a057ca7b0faa29c40398a7514f202bc0058a7b017e00b418987bb14fe022c53888f50b2a1d744e486af05621954167828b0846194438c811d05b21fec45384e882231abc1f640af805a048453a402d94f21a9c71180bf14f61f5476b8a7100e629e423a8dcf1b7230441ed8a75195a0be420082230f76272435789490d3e32640e9846d13361e64297853d0222002c50082a9155219541678c291c9a210441d8709005a29c43ae859511ea108c1458a95015e1fec3ff88a7135a2864274402d94fe383c45583010646250451080d5086604e46938a5b00590446538839f115629fc04583ed14ed03e63ea8172817f29dc53880bf14f210ec53d82b103bd02fe05f877300a629d2079c7d5060503666148a7301b20164099813502b2027205fca79017e1a9c53a40bf94f601cc07980f914e629dc35886af022228e435686b100e629c405e80bf01820a2451687cd04120004254814911b6078c3dc897113910446003810194e60124538838314ee0b7436c828913ee072c2238a2d0daa08241068aeb13fe1af41d4864501cd03e653b88c514e103d64e3896d14be0c54398872b05fe0862079c10114e229ec0798e4d02461ac417540f39c1e01cc53b848318220f6c67d82351b7229c407980f514e6349c1258773195a0be420086db137a117c1918c2903a63a7476b811100e629dc5398a7114f605643668a7f096e1d74232839f093604542ea85d101f1045620282c482233ac434f8c99039a266c3d08dc30f4a029413f8e23001904064c18a74801b36e453d8c1114e2003470b88d3026e291a07cc9c906ae0fc43d383de81cf29cc53b86cd022e03441aa80e7033503d64628a7681e729ec4a4407394f6001403984f7129103ae2af8ac881c713f412640d78abe1f9404240a59c4608da042c5430e3a09fc0524073800a29e45388a7700e629fc53d89b50f3e14d421d89330d5e0642039ca7b14ee001403982f1126229e404287d514ae273c35785c714e20c0425b86b10dc229ec0e48931136a064c57582dd0e32077c4fd87a90b5a191419d82db151a105406b88ff0bfa065446384e281b705e4539408594f229ec039815d076a0bc40028193010a15e40cf8844810b29e403989d902b901ce4e48a7b000a26d453c8a7114ee038c5388a7900e629dc00289c914aa1eec5208975045e29ec4a4892911a2078c06d808501fe05742ff843f086a0edc53b8a410f7629ec4a4818713921f544da8a7109520b4c292860b0c3605ec16785a7107a012c45783090256044408f85db0ea6230a071c0b314fd03363dd89c914f61f544a489b5000e032448081df0d5e1ac443e857f0c92130c15389510cb502ce3cf808f8a6a1772042ca7b0faa25244da800701921b84394852d03be29fc0cf887d0b5a15fc1808579068e2a1c3464073800a29ec4a4810100a629d202dc9851169)))) (q (q (ReplayFast.packedGroup 6 0x29ec00684751b9e00f453c800914e200b453b802b1306027c29e8db918220f6c2418a75195a0be40708889093a0054358811b1c9a080c614848f0faa3b5c67d800b004a00dc74e81d30f76272405788330d3e383c41d8c9903de0b44219804d014a010470b827f01d2038c0758154806f29ec00a8948801729ec00684751b9e00f453c800914e200b453b802b1306027c29e8db918220f6c2418a75195a0be40708889093a0054358811b1c9a080c6148a731a4e13bc27984770912123c3ea8ed719f61b8c0ec89e10d3e32640f78dc3009a08440058015022d002e74e89c900a202bc49e800b1c1e1e9c17680591c2e0e4c07480e315da035a004ca790d4e00f453b8a75005a00ac0068a7b002a1f5453c86e314e200e40048037004a0aa401d87bb1482272406186af00bd00ee53c801514f629c401e8a75005a00340158ed718220f6c53b8483195a0be40708db919f608d420086db0a5e117c01c8009006e0094154876f18523a740e984751b9e222424e87d50076393452089c90caa210441d842d054e12bc21985a708f61b3c07283ed1b86013470782111c2e0294071827f0fca010c38e8e231c55017e32a82cf0b5a22a40c883570ebe037a01dc00d0ded00de2588a7514f61f5418086e303ea0144005839f05fa0fc43b5866d0c49002653a8a7b001a00f453b802d0faa29e43718a710766002401d805f0ed2009415480370d5e272449d82dd0caa20f4183405f807a00b43718290807729ec53c8015007a29d400687d5005629c43ae803b004a03cc4e480070c321952020cd27148d00ee53c803d14e200ac3ae802d0dc6001c275403994f600544a440378faa20fc4e18654802b00ac27b898314ea00dc01c8a7114f200f4005802b001a29ec01689c90faa03ec32a8a730dc607d41068a77085a2904154803b08920e9453b8a410f76068c2d3850303c600544a989a9017d00ee15380d513ce030a01cca7114f200f40058069005600343dd8a7114f229ec1808a77007a00b44e487d5109a0b3c33e8681121e07cc2e1880d0e4226d407f810f12aa04b201bca7513b200ac2e1802c805729e401686e30071009e53a8cad00ed005653a81cf0e9500365388a7b007a003453c808b14ee1abc1f6400d801a1a9c53c400d94ea062453a81d31c1e30441ed8cad05f210041118db9002a00b453c8d2704961b6c4de845f064629c453d807b007a29dc01584770912123c1018c2914e6009c7268cfb1dae29fc01d80371d62388c006807b14f62522006ce9d0d3e32640f78dc30f4a0294006403794e629d4232843d008225243478037020500ee53a81d31c1e30441ed8cad05f210041118db9002a00b453c8d2704961b6c4de845f064629c403d803d14ee080c539802b091e30a40138e4d19f63b5c34f8c9903de370c3d280a51c4600ec711801514f201ec53d8a7114ea00f401686b10eba29dc015820d06b617441ab81d913c21f741d4820314e61b8c1d08383009203446938c1107b632b417c84010db626f46dc8e0f0d3e07bc3d28dc31932074c111824b08be0c8c2478c29004e393467d8ed700ca2bb423f863b148e1f945058e171c56017c53d87dd14ee26d44e2879501e9017e74e82ed010900ee758803b1d3a003613f800c807701ec53d8948802b29e43538014806f0a8c254806315e900565388a7914fe00dc01680150c660b0415d89a6802b29e401b808d002a01ec538803d14ea0aa4030803b005a3a747588e0f18220f6c65682f90802088c6dc8d2704961b6c583845f064629dc1018c2919f6074c02f8e4d1dae2bcc64c81ef1b861e94052827f1c46003201dc07b14e200f40168a7f096229dc1018a7b14ea200c357893b05120b74080819100021d3414e803a80c301ec53d8948802b00b401b803d14e229dc1018a79011a29fc02f8015054601844fb86330582269a030c2a314ea0124180820d011e018c1e54015807a29c453b820314f2023453f803700be00b400a820d13ee18cc16082bb134d005653a846500921b8c0df806105ee05b400a806c811b29c401e8a73040629da01bc02d0dc600dc53c405f94f229dc013ca7114f601ec01e8a75005a1b8c358808d14e60e0c02481230566175c3ae84eb041a009c3ef88eb14fe174c0ef800109620d5c3a686bd053a039c01dc03b018212a43e6805f13922652047ca7514e60124106823b16061eda03dca7114f201ec53f84f70fce023c0298a74811f29c401e8a790eba00b437184eb0eda29da046c12303e101ee53c808d14ed01de0e98510807b29c453d8a79007a175c33c887510f2077a01ec983000a29ec01e894880db195c31980d314f626d453b8a7300da1dbc2d7890d02262bfc51f8a2f12461d9430082e3067500f653b8a79000a29c4088803d14fe29ec3cf89b51392023a01ec0c90602036408887bb005a29dc520800507763ac46dc8a7518220f6c65682f919ce02dc4ea8b071b9e22240d28d270496117c53d8475093a13dc2e18cfb19de34147268a790dc629c44da87d501fe24a44e4810712ea03344f588e30d2a19740ce880b095e013403b80a503a6043c64c846d0b46228c0748e1901c61f9413e8555007a02cc707403d87763ac427b8e4d01d6145c767807b007a3a9c2b08e230ab5043e538869514f614e43b182330e32043a088ca75005a03240f381e909ee) (q (ReplayFast.packedGroup 6 0xb202cc00909ee0162002c69f000900d601a8a7880230044004404186ea002201ec8a50003155401e8041000206ea03cc1e7052d01de187851880eb32b453a800319ce08b2000c21d0002083a005c0010015017e51c8a8080870004021403d800200f202bc00100bd014e00086c8808b2874540402d80021fda014c0010a15008e00081ea803b1bac540401789ae011404b400b950213dc28e81bd14fe0c3c2ff800f07a5001e53b876f0b521412002c6a7011900060008a7b00161f5453c800912760c0c4e480f90d4e1a7c1cb8a750d5a2974001808f096609b40ac8033034e00c43e6850f0cda02540cb81a300fe005c100829702fe29dc04887bb1472015c207867b0c4d000653b8a7b00161f5453c80090002001c00e8021004629d4001802909261a7c002830280530004259800714f6002c3ea8303072e19b404a85a480471a9c53c400794f200b4001800704da0022003c02910fe12541808a7f14f21b8453d8007004616b41058666805300a400184b314f6002c3ea815900a601d40048a7914f602240438a7f10ca0b0c0114075800600240478047096606d40bf851d015d014e5398383009200fc2c58303031229a2016c6a714e900a600184b314f21b8451c8009017a249405a80bb017209b43a48a730f9a1a7c35786b102b21ab403a8053117607fc03f8098800329e43708a3914f6002c3ea800912621a9c4da82df00521abc3588a750196205c4138a7f00060dcc180815f029609b4043829d005a02d400085d880eb00241bc8189149501ce711848112dd01be05880f6806700cc0d34005811e12cc1cb81a700621f34287866d000a1dda029c5090a0a078c2d488fb0c9900a650389310e4d002e014800b14e629dc53c876f0dc228e42d7890d0b22058c2a480728053001c53c400b8016014c014406b80d60c72005c029000600240058015016a20842e18684801729e453b8a3914fe219453d806f001629fc4328a7700de06f40048a7b074a1f6405a8a79005213dc48780750d3e29e203ac6b300ea00a4001826d14ee0a5c296801e80eb015c1c480c5058e170c03a8a7b0f3e24ac4e480ce80eb021403a8aa28017002c3dd889f13921f540864075800612cc1fc815100e901be004802909ee01660018847011e1a2a014c02914f1015e48789030709007e25983a5002e007a014c6a714e9007e0c5801a802302e4085400f801e00441648532803700241368076802b29e400a80ab14e90056004800304da061c00d8a81003e056422484b3074a06cc05b89030052005414b810500b1005600d8a81003e240c01483a50006056422484b307b20a74004808f09ee29dc2cb868b14f602fc3d589eb002900a653b800905921acc1a0859c803f007c43a887903bd007e00d8a8109ee002403c801f076a0ebc3e38a7b136a00a4359829703d6131c0e083b500121acc14b800d016a29ec3e3845904da15b447588e50aee29fc04380dd096e026c3c181090e46121455884450805007e53b801f14e606f2014ca8114ee29cc483876f0b5e23844728a7f05e20c0425b86e30101007e53d807900362a0400f830114fe09ca00fc01b00f229dc13980090d6602d45208a8109ee000c136818714fe022c043837301ba057c25b850b063a29f4050809307d6240c33c86a3057a0ca402b809b02a601bc00f80b308a200a205fca8109ee00241d2827314fe0c04057827480f3006c54080030012237c2f085e30bca29cc3598a7b071a068434e8449011e0a5c0bf81a7044202ba02bc5c30af201e43dd86a48037006c2f285e314ee001c43b82090df1006e004805714e602d453d8a770dc228e4001826d017e29dc0608009000629dc43b8a7b00ae29cc40083cf016a1b8451c826d06e6037418084b714fa20240e0809b0f06049c146815303fe096400d40c1801629fa05fc1590892053c11886ab016e0f1c43b826d10120704139856d14fe0af4043806e80af29dc370876f00ae29ec51c88770012000c1368159089208c435580bf10020f3c33381ff0f8e125445d8783069d02fe001826d08920564355814f0bc202dc45d839b03fe01fc2e28aa2816f11240ac85cf078d00b652f802c80d7024c0a5402d805a1342033c96912da26b2011c64f03bd007e035806703fd000e00180088037008c00f801b04da054c0c381ff04c2110455940b38046007c0ea8472815f29fc14c80ee81571a9c53c40a588921b1a04fc4c11525026e05a837301e1000600080da811f12cc114408d8d5a292c53a408b94fe0dcc0a54085913e02543164003800629e201bc6f1006d01ee6dc806080ef11240ac8915078d01b62408a0280d30d741c540659a4e018e27d841a80b3005c0cb40438fca09f402c804280c3198c15040439d3a0a94156803d008606ea02fce9d054a0ab401e82430087083c020804305da3ac433740598a2e156401e81bb041e0eec020405187b60be4055404d89ba0a1410d40439da2026a020cecf013500f676b82148077127411b4039893a150201bc48d0a8100be4d78e18805b03b4538402b881e06b2012c425001100563d5802e800b055c002400d88c6063a005c8651262281c3bf400994f629c40048a7914ee29fc21d82b103bd002653b8a79001a00f401686e314f629c400a87d5130629d435880090f7629044e4813d01861abc012805e8013) (ReplayFast.packedGroup 5 0x74c136815908e22854758803f14961e74031899d0c6e000200cc6a714f1004e004826d001e28f44d2400d9a4e004a003c003003a29dc259801f14f2002453d826d02b22904158800d0032008403f859900aa07fc37188bb009e00943dd86af0d62077c14585ad000e141c2d88119121e1c5a006c01f14f600741cf84b314f2008c3ea8059000629dc0148a4100820e7c259800904da0564033807d000a1dd4433843b0b5a0274539842f0a0e00343a8820b04ba07fa014c6df00f9007600f8a7b14f200a400e807c8053007c3eb83f2804b02d4539800703bd007e001800904da056453f800f010e1a142608059003e027c0ff86e314ee017402f86f50a321a62011c009072e19b401983d4803f1afc004401b80e6010a00bceb10079005601c803b09022012009cce70f6209ea008c003008e269c342400f94ee004c53f830100120dcc00a8a73130629d4001815f011e021c136800f015e05fc018806f0f0a004200aca79002a004c53f84b106020024001808f0d0a021c136800f02b202bc23886e30dea07fc4d3805d00620f142c58035065606aa00ac6a714e9004e3e78017002629ec1cb87d50029005e3538a78802b26b44e4401394ea29fc009800901de0a6c04386f504da0564260800303fe01742c58a790d3e1ab40d7401394f2146453f8009008a0fca008c18504c5003e53f8087096e0c041b9806a8017000c0048015001602d4359800f0026023c569400f80120054038800b0d66006c0c3800f00f20a5c56c801f11dd003e004801500e2002c359801b001e10fc49484f7001e170c004801500e2002c359801b14fe239c05a808114f629dc5208011071229e40a2820704da005c53f879f034216fc0a6828b00b60d1401240178af2067c0ef40118f76215440785b709c20adc0d0802d0af1003e00584f70012005430f807114fe29ec359801b01020e1448787bb14ee290456088550b6e138434089c900561a5a005c01514e6002c16382c90b8601dc0118009000609b427b8373096e004c029800f0022081401487c30bb2028c1b280a7002d008e53f851d14ed002e539800900160dcc53f891680171eec04284f700120054539804b00ee0e144878a7906c202e405e80c707a6008c5218a770a3a002c04186e315b604ec034831c810b01c400481870149012e5398a7b0012011c2ce804b140101c634f8a78805b01c4004400f89ee002418084b7001e00b2038c0b900e1007e494887280370024001826d02b2061c22481b309660e9405b808f047213dc00f801b035e0a5c2c6807f09722a62040c0ad0152077c53c407780ee06f453b401380260c0425b84f703ce))) (q (ReplayFast.packedGroup 4 0x29d40018ce70d3e07ec4ea89bd1b7233ec30681d3193232b45398c29142a019400d801914ea000c004869f1b72003c53b83ff1a4e01d467381fb13aa26f40e98cfb0c1a32646568c29142a019421485a304da3934003800f14ee0ffc0ef869f003229d40018a73001205641368e4d0966067c0248383007e001415d80111c1a120407c8db91a4e388c0004005803229d4001819f001e29dc1ff84b3001209b40ac80470f9a1ab400e8005133a29cc57884f319f6074c6738c99195a30a450a85a303f618340328d270082393410b8abf06de23dc70687d5003229d40018db900ea339c0fd89d5137a1e943568159001e004c226830b114601ec03687e504fa005c07c40079b9e252423a867709aa001423a87d51392326400c8cad1852285453a800302b2074c0048d270966003c0038989005e38340748685114600343298489037228c414d82fb10b22652003c01914ea001c758800f00da01cc021401b803e38343d2801b0876194a00dce4d033e006453a800f0012018403687e504fa00841a583b51d62006a010c00f0a4625243d18056803f003c00483011106243c3734017803229d474e8007002d00761cb89b50cda063428740159c460052000c07514ea000c6738cad185201344ea89bd050e117c5428e9d04fe12cc0048c99000e) (q (ReplayFast.packedGroup 2 0x453d4003801629e43538a748003003c15881df14ee000467d80191a4e003c21d8c1300ea29d40018ce7195a01444ea89bd0c1a0a1c00784811c461a7c64c8db9004e117c20d8429002a1ebc01b400194ee002400080b514e6003c28e400183be29dc0a1800f14ee14740ef800f14ee0ffc693801900ea) (ReplayFast.packedGroup 0 0xa7714f2000c00080fc80070ae4000ca790006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000808000000008000000000000000020084010000460200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000808000000008000000000000000020084010000460200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000808000000008000000000000000020084010000460200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 58, 76, 86, 91, 101, 171, 207, 215, 231, 235, 250] 0x400088000808000000008000000000000000020084010000460200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
