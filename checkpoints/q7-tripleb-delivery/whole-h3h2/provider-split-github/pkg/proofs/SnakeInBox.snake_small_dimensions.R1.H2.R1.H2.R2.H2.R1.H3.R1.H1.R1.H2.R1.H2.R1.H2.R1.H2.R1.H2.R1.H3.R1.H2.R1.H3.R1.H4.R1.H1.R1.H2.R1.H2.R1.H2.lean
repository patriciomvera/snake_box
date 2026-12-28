import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1742a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b45582d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x79072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0xe619c31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1662ac51883) (leaf 0x167ec829a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a472869)) (.fork (leaf 0x14224446889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x122894)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822c456891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x109145) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d2394718c5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc8589310)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21a433849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f478881)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x14622c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15229c52889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2744a893) (leaf 0x141852))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x124898)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8a1)) (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x10d197) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee19c2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2b44688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc4d82302)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b6334658c3)) (.fork (leaf 0xee19c31827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x10ea1b)) (.fork (leaf 0x1422744d895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43685d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb4561234)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39853) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3945686d)) (.fork (leaf 0x13625449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123896)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842e821) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62744d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1a233c668cb)) (.fork (leaf 0x16e2d459893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x340380600a113826048020) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x121812)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4f01e)) (.fork (leaf 0x14227c4b88f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdb5af24a)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x10615d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c69857)) (.fork (leaf 0xee1cc2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b44682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de3446788f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc357f23c)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c31847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x104a07) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb255d2b8)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a228448889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd1d9c336)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10aa13) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e22c456831) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xca58d240)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x85)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba56d236)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1aa2744c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd95ab248)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12781e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a859) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x180efa2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10a16d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e821) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc6d8623e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c6584b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422744681d) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x2022043c841) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb6565234)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x132834))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10d1ef)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd5da4246)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1131c7)) (.fork (leaf 0xe61ac33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63746d85b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1762d459893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234466891)) (.fork (leaf 0x1021c436869) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1141a1) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x12223c46889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xce595242)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61b43584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x13e25c4781f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ba3344e85d)) (.fork (leaf 0x11e23445883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbf57723a)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfa1742681d) (leaf 0x12689c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1cc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xda14426845) (leaf 0x17a2d44e895)) (.fork (leaf 0x15a2ac4682d) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15626c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31843) (leaf 0x129822))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6985b)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb155b2b4)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0xf61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239454869)) (.fork (leaf 0x1a224446889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd159b244)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x114621440))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e22c456891) (leaf 0x184f02602))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c48821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da394718a5)) (.fork (leaf 0x13e2444788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120890)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a23344684d)) (.fork (leaf 0x1d21c434867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c460881)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14624c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb956b236)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3d479873)) (.fork (leaf 0x16a25449815) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c6a899)) (.fork (leaf 0x106a0b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x18620c21803)) (.fork (leaf 0x1822844f89d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11f88e)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b633c658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2844e895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3345686d)) (.fork (leaf 0x16626c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd4da2246)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19e31c61847)) (.fork (leaf 0x1021842c821) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf61cc3583b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x1be36c678cb)) (.fork (leaf 0x16e2d459833) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xee15c1b817)) (.fork (leaf 0x10e1a1) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11318f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcd593242)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61b435863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5702e)) (.fork (leaf 0x17e2844f81f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11d80a)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xf61cc35863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdbdb035e)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b9)) (.fork (leaf 0xc217c2d857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc3d802fe)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c23827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021f43d875) (leaf 0x138840))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb355f2bc)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635469853)) (.fork (leaf 0x1e61ec3b873) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da394668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd2d9e33a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842f851) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da394668c5)) (.fork (leaf 0x10e1b1) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a2540e815)) (.fork (leaf 0x14227448821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcb58f240)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13224444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbc5712e0)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1b23542c855)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12581a)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e434859) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc35867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x103145) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f899) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc758730c)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a23346284d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc78881)) (.fork (leaf 0x13a2544681d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x20220430841) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1181ef)) (.fork (leaf 0x16a2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd65a5348)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232463889)) (.fork (leaf 0xd619c31823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233448851)) (.fork (leaf 0x1021c434851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c629451883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a472869)) (.fork (leaf 0x16224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcf597242)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x73066)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc05792f0)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023fc4087f)) (.fork (leaf 0x10d1ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12681c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee35c698c7)) (.fork (leaf 0xee1cc33857) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6384f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232462889)) (.fork (leaf 0xe619c31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762dc59893) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61dc3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x1c62ac51883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x16224446889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd0d9a244)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822c456831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d2394718a5)) (.fork (leaf 0x10f18d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x120810)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21a433829) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e478881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb8d6a236)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd7da8248)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc217c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846f8d9)) (.fork (leaf 0x15a2744888d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11f80e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1b63346588b)) (.fork (leaf 0xce18c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x110a1f)) (.fork (leaf 0x17a2744d895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021f43683d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4d62234)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16b6cf29c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1a625449883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x13e25c0f817)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11218f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121892)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1b43584b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5602c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15226444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbdd742e6)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d439855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10114b) (leaf 0xee1cc33863)) (.fork (leaf 0x1d22e454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdbdb024a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x118a2f)) (.fork (leaf 0x10815d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2b44682d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19a2444688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc357f2fc)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e334658c3)) (.fork (leaf 0xee1a433827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x10c17b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1e62ec598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd259d338)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 11 (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba354668c5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba1540e815)) (.fork (leaf 0x1422744c821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4780f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcad8e240)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21e434867) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10ea1b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbbd702de)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722a452889) (leaf 0x1726dd2a0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd9dac248)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a839) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x10c16d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x102145) (leaf 0x15222414809)) (.fork (leaf 0x1822844f899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639471863)) (.fork (leaf 0x15a2744680d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc758723e)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x20220438841) (leaf 0x139842))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd5da4346)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0xd619c31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x1021c436831) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15629451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14224447889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xced96242)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3184b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbfd782ee)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023f44087d)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdcdb224a)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2b45582d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be3446784f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac31823) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x102a03) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb214424809) (leaf 0x15a29416825)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd1d9c244)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622b448831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac3382f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea394718c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc9d8c240)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3346288d)) (.fork (leaf 0xf21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18624c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2744c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd8daa248)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2d857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12222408809)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc658523e)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c6588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422744a81d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb5d64234)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc29833) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20230440841)) (.fork (leaf 0x16a2b452825) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1a626c49883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1f61ec3986b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x107151) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1762d4598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233464851)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1101a1) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11718f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcdd94242)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac3184b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5a034)) (.fork (leaf 0x13e26c4b88f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1922a444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11d88a)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc39857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x1766e55c8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10e195) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b124a)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17d6f32a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2744688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xc4581300)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e3346588b)) (.fork (leaf 0xee1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021f43d85d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11a804)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3946686d)) (.fork (leaf 0x12e25449883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x123816)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842e851) (leaf 0x128820))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e821) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcbd9031e)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x4e01c)) (.fork (leaf 0x14227c4d897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0xba15422815) (leaf 0xbcd722e2)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2744a815) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12589a)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22644a889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e434839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b454831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x105145) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4c821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc7d8830e)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x12622c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1111a7) (leaf 0x16eed629e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2744a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x124818)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 54 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a232462889)) (.fork (leaf 0x1c61ac33863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1e62d459893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c434831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15629c51883) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x122814)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7506a)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622b45588d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11521b4c24515a609021b2c3b9076a08821b1c1d314e90d865218a1b13a6295a1adc7a106ad0d663f487ed15190d5e45388a104450d5629a820904790d3e2cb88a710ed0d363338a6e86931414270433592260cd21a2c35706b2086219bc1f511e60cd648a8222866719ac537433185b20862197c5050a0e1e12196c145028e0882195ca2f144213a2194c50909c10c9e46088c504350c96270832386a60d4410c41f594f623bc0fa88f2864313cc3ab431f810a03fa18dc347068a086218acf3b1e950af615e8d6686270af46b24311857a358a187c2bd1ac10c3615e8d5e84ff09fc63e430b84fe31ea184c27f18f10c1e13f8c76860b09fc63a4285850a31ba181c28518d90c061428c6a85ff0a1463442fd850a319a143c28718a10bee1438c4e85f30a1c62642f7850e312a17ac28718910bce0058c4085e30aa45f442e985522f9a171c2a917c90b861548be285ab0a345e3429d853a2eda168c29d17690a7e14f8ba885730a7c5d3428997320ae41448b8a859f0ae45c342cd94da20da165ca690be90b2653685ac858f29a42d0429794ce0a5a0bcca6702f10b164a88b3512a90b0e46a8981129d0b063228a4b0fad0afe35086a3151904ee09d8a70857b356c0008d5c85571e2c3c6878f0f22088c45c88bb15190a960e88a74853729c409b802702790a665df8bc1051717bc53b4287988a08bc623428598c631940c7ca75031e29f2140cc53158e315213fcc71049e31ca091cc31185e300c5618c04821f30640878c1a8017002c6158c191836049400582a7055230ac0918bd917d22fec00582a9051a30ac0918c2d1822304c6018c0517ee2f9c15e8bd6824b2fb455f8bee8247306c60c8bcf15662f42005c2bf02460aa45f582a717ba0a945e6829d177a04941408285050e0a2c13f800b1e923d1c5a6400b80162d6a13fc27f16d10a2e14c8b72850f0a2c5c04285850e2e42140c2811741049614d8bae82470aa4153828d053a0a7c5ff8c0117da2fbc5f48bd917b62f3c5e88bc9176e2ea40918289050a2e245c58b8516f204945bb412397322e4c5ca812305550afe15482a7051a305460b8c03180a0aec5fd8be917b60af65e38bbf155a2f0215dcc0518062fb455d8bee85730ae45ba822716ed0ae61428b78855719dc53842a997be08e45f042a7851a0a945e5428d854e0aa41468289050a2e6c5ce8b9517122e2c5c28b79022e2dda154c29f17550a9e14e8bb8854b0a9414f829b17590a9614e8bba853f2e8c0018ba4853b2ec41148bb285370a041468b9e85030a1c1408b8e850f0a2c1438b7e85170a641458b7085330a6414d8f471e8a2d2a14dc00b16b10a6613f8b66851b0a041448b8c85030a1c1408b7c850f0a2c1438b6e85170a2c1468f451e862d22146c00b16ad0a2e13f8b6485130a041428b7a85030a1c1408b6c850f0a1c1448f431e822d1a144c00b16a90a1e13f8b62850b0a045b58285050e3cfc79e8b42850f002c5a8428584fe2d7a140c281050a3d0479f8b44850b002c5a9428196c209fe5358b5c8017299c5a7400980122bf4005427d80122bec005427980122be4005427580122bdc005426b80122bbc005400780122b5c0054005800a2a74003424f800a2a6c0034239800a2a640034003800a2a5c003400180022a54001422f80022a4c001422980022a44001422780022a3c001422394da29a4544422194d6299c543421b94d229b4542421994ce29ac54142178016298c004421594b6002a109ca55001508364f0800a83fb277c00541fb908e001a0fcc845000d07de421800683eb210400341ef907e001a0e6c83d000d071641d80068367204400541af901e002a0d5c6f3000d06863778006833f1bb4003419d8dd6001a0cdc6e9000d06663738006832f1b9400341958dc6001a0c9c6e1000d064635f800282ff188c003417b8c42001a0bbc61f000d05c630e800682df186c003416d8c2e001a0b5c615000d05a6309800682c3172c00341598b92001a0abc5c7000d05562e2800682a7170c00341438b82001a099c5bf000d04c62de8006825716ec00341298b72001a093c583000504962bd8002822f15e40014113800e15dc0024111800e15d40024109800e15cc00240fb800e15c400240f9800e15bc00240f7800e15b400240f5800615a400040f18006159c00040ef8006159400040ed8006158c00040e98006158400040e78006157c00040b18aa60022057c551001102b62a780088157145c00440a9897a0022053c4bb0011029625c8008814710c400440a18596001204fc2c50009023e15f800481170af4002408385720012040c28d000101f6144800080f70a1c0004079833e001203bc19d000901d60cd800480e70664002406f832e0012036c193000901ae0b6800080d305ac000406782d20002032c0b10009018e057800480c302b4002405f81560012029c0a7000901460528004809b028c002404581420012021c09f0009010603d8000806f01e4000403580ee0002019c075000100c60368004805b01ac002402b80d20012014c0670009009e0328004804b00b4000402380560002010c0270001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x29fa243c48714fd12162428a7e8b7708bc3624283800e0a0a2dcc70d14e516de38a8a728b6b1c3c53945b384fa295a2d6c75714ed04e609c8a70826f04dc53845ab8d1229c22cfc2290bb115ee3468a708aaf1a0c53844678d1629c2230c68514e10be63438a70801300242ab42e388c2119c545429f966621da024c0490b3e29ca05ec2f9017a30e461d8c31185e048c17180bd1872048c6178c3118761a645388c1b183e302414f8bed01aa2fba171ca6f029a29c460c8c1f18120a7c092cbed0c922fba05ec57b05c6306c60c812505c630642d5857b017a0a7c6058bf105c2074c14c82d10572157c1678b8315462e122d5c2e3183215ec5378c05181202f414f412598063024092829e817b2fb405e8bee88fb386c23e8e1c837706ec53945a585ca0bac10c45a194fa144453e818d0551164e53787df0bda0d322c6ca75030e0a922c4c94f166625522c3c987109a226a298c0090a62155a09ec13d14e1161653780bb029604022c1c92512562a322c0ca7f09122b84243455f8abe2e5a171c2e3184515fe2a78f088afb153c783457b85c6309214cc2991785074e0e98bd28af329dc2f5857794ee1e3c3ad45759a061e4c682457394ee1e34367875e8ae3386c48b8e1c8adf09bc2128681027115b66a0826f1a7d15ae6888d0315aa34122b4cdcb115237322b3c09d01321dfa2b2ca6f01fe2adc07e44a9895229f22b1c2b508bd017602e85ab14e1158653f843d0a53129c22c44f386ae14a411141d783ae29d2240ca1b142e2a3222cc48915ba12021b7c60b06dd09be137880914e10f4e126823e85e7082c104821885d3182c34142d587a6245c53d42bb88b229f2154c4b109e50a9e1138586851b29dc3af8b1d0eb50a1e53b8a1f050b1b343ab42819196231c10d427f94e204ec5588140821f0edc1d98a8a8217254c59c894e80170a042b0827f050a0a74630828705d20b54005828d054e0aa46208c2f18862fb415d810b17de2fb46188c2f177e2f0406d865114dd042e5e38bdb021e2fbc5f68c31185e2f3c5e8810b0cde29c2087cbe917ae2f9c5fe8c11021e309a16ac2d517ee0bcc0918c0c85d30bcc09182e9182230a40058c428ac331fc6444281993a326c2b08c8b050232322b0c29d18ba0c0c18582fb98fe321a14ec2fb0ac20b8c614829d05d2304a2b0cc3f05c6308c60c8c1b187a30c45628c2e85c70a746078c0d05760a7e1448bf2853b0a2416a8bf885130b8c2b08563053a0a7c2af82888ac70a645e2456183a62f522afc55f14e22e4c2d58b948abf2e4c02e8b948abb35340038d4e8ab7361c0028d888ab3365442c8d968aa7154c5388e57084a39522a9ce551322395a2a8ced1139e3b3a2a7cf0309b63c022a6cf2b04fa3cb2178cf3300123cd2174c2d517fa0bc40e982a717b10b56174854d05320b522a6c1d317ad0a665df8a7717820a641bd8a6e8a9735ec53e82b71af115261c9821b10aa253a2a3ca77143e1b543ab454594ea129c29b83650a8706140ee81d68a6f29d40f0804f06c5074e5e7809d17a10746429896b0b1e21ca036ca7503a201b40e9452f8b3214b64b583fc855f0abc172828e838b07340e289ac8a53208c43d452790ea21ec2cb81c50445148e4b989711519148626d89e509d5147e3c7878d06ad147653b86d514ee287c3f7875c8a371d7453b45198daa1d7228bceab08ca3ab228aca7702c2088c0cd81a10eb1143e27e87a3073d14364768a7a8a0f1d5453b44fd8f4a1ea41ab44fb874a022c1d544f3856a115226dca2d14ed1366538868702d6135e349822289ab19a4537405d80ba29d2268c0bf01860862266c447088a0862264c48f09262a2a263c8b7117a088a262ca7b1052258c4648a1d098505ae538868702d61a0a261c8ef14f51306494892d044512fe4ab8b1712b112f653f848915be120a25dc26706d112e622f8acb08b112de4bd898515190e9e15683c5074d128652588df0c96253a24fc7230e522a321c9c8df07251246428821a891b2374428895088ff18c446f895088fb248c48e822288f72b240ea44799972333a23bc98712b511d62ff878488e72c0c346413f827e29c2238ca7f08721294226445791ee29ea229ca7f0872107e253844c87cf28c41f3440992d6107a0ecca7503b22b2c1b1419594e606542048786889b120453f444b82d205bc34442759dce09d4774442b92d610aa224cacf047d10de42689568777386c1dd8e1c886b088c41188f6813b02743068a70886737bc70144319cc609ac73244119e221042217c43909c110b657384e8885718ac4268957167e0f3220fc6370837292c4268952882f0fcc78e441187e63c6a205c1f703f621c2204c1a1033a1c320cac19514e5101e31285d8852f20b414b440594ea12b41b143fd90e62cc443843f5923e2a321f9cf1504f23c5a0cac193032a1c321edc8db07b50fb645289c910e90f9e51a8a8c87cb1d243a3821a87bf080c11e43db91b2086a0ecc1d914e90f463c48b270f010f3631583b1930e254a1d1c17b033a088a1cfc8a3114a2a321ceca6f0fca0e421cdca730e1a21d40d08356873320a450e89ae866f0cdc53d439788b62b6c22e439591aa26044ac439391ba086a1c8ca6f12d618dc331438784460d5c418889a86f702242f88a7a86e329d40c684a705490cc616f833086df28dc3bf436b831a)) (q (ReplayFast.packedGroup 6 0xd82368c16d02f616aa1b0ca7b10520d82365c9b7136a2094369822283ef26d40fb89ae85971b4c2e9408994f6022416545c1903e17320bfca7b0bd617540bf85c083db00b4018810483cf079c0f683648d8729d4361837081130224362c28b14dd11ee53a847b06c51b0e12f827315151b0601c80c5005d1afe159828e80d701ac03484e08d7b142427086bb840e081410c46b783ba07841b246b58886110410c46b383ba078411046ad81a610641f746ab84c6093412344b9897229f201dc03b005d187e41a8a7d094e10f430f46a9880625dc53d46a785da0bbc10c46a3932e266410d46a1932e20cc2e646539c5238ac1dd8e0f1be237ea1b0ca7b12c6130a13ec96904fa1fb41b0410794de041c55581008c3f29f4288818b08a91876537815d0c37021c08146199d0a3a6a184ce771c960c2230bce211c6918566fb8e108c2737dc70546119ba2379a307cda71b7515766d38dc08ab315742ac460d9a12347a303cd091a49180666f8cf28bf7337c67c4305860a333a17ac2f5195517e66488caa8bef0bd4652456d992232922adc5531d5e187c74c45538a96187c74e454b8aa6152c30e8e788aa7154c743454b8a960c2430d8e4c8a97152c30c8e368a970c3430b8e22861b0c3430a8e0c861b0c343098df8861b0bdc3088de885ef0b3c2b68dd2859f0b3c2ad8dbc859f152c16782f7061a35c22a5c54b1b510b3e2fa82cf0c1e34da2fac5f30c1a34822f9c5f30c0e342a2f9c5f10c0233d22f8c5f10bf633822f8c3050bf23342182c3050bea32ea182c2f5060a329a17ac2fd05ea324a2d8c9db1071153652986b68853294c2d8427b94a217da0bec27b02f90a8621482a085130a2432942998512307c14c85f3186d0bf614482fd0a9a30822bfc5f10afd18e62f886388c4b189431c46979d523aea34acea71d751a367548eb88d173a9c75c46899cfe3a4a343ce7f1d211a1672083108d07386471746819c2e38ba33ece191c5919ee70b8e2c8cef37bc70246759b8e3772337cdc91bb919ae6e38dde8cd337246ef4667860e36ca15ecd2b0579199669682bc8cc7340468a466199fe345232fcd011a2d197666b8cea8017002c663465580163312329cc1f05f90a26329828917e9194e5f88c0a8c9f3c84327430b9e3e193a181cf211e4d0bee78f8f26817b02f465742b9817a32b2005c0bd001632c214ec2b9192902f632982fb06160c0c05e829d18bd194e15c8c988ca30ae464b464f9e460bc220bcf13082d15fe77f857e8c733bf42bf457d9df615f2313cef90af917c676685f08c4b3b2c2f8455f9d92157a311cec70abd0c4e76283128c433b0c189461f9d06154e30e8e748623394c188430f9ca20c3a218ce4f0862154c72e4431886239aa30ec61b0c3a39242a98e588c3b10c4733461b9c66186670f86179c1218566fa86139bca18466e7856d9b72156e2a58da4860f35dc18343019aea0c0217fcd7305fd15666b782f68a970c342ac855b1ada152c6be455b8ab6362a2acc5591b310af669e82bc85c334ec17042d19a720b422aecd35059d0c36307830d0aba34cc2b68d428abb15746a8460f9a3a1836683860799e2180666e85fb999a17e665b85f599460c1617a8c8e85fb30d414c42f58be617d418282fd18ae30cc17a45f598fe32022f9cc1d0a9b2fc460341d3970a074a18acb8303a50bc618a82f10a9a3cc2178c2f11e710c5618a85f30a9a3cba2f9c2f11e6d17c62f88ee50aa23b622f8c2751de1157e2af8ee30aa23b5a2afc2751ddd0c4e1898ee10aa23b52189c2751dd90c4618885531cc10c462188e6e861f0c3c2a98e5e861f10c473643098612154c72d4309886239a2183c3070612152c6c243098ab6364a183c5591b410c0618083070a96360a183c55b1b210c062ac8d9e85ff0bfc180854b1b010c062ad8d8e85ff15646ce42f785ee0bfc2a58d7e85ff156c6c642f78ab2366a15ec2bd05ee15b46a542f78aba3562170c31305c215b46a442e18aba355a168c31105a215b46a342d18aba3552167c30f059e15b46a242cf8aba354a15cc2b9061202f462d8300857331fc642429985320c1c17f82f718b10a6663f8c8283a70b840e9829905a20ae4167855e8bdf1b6453b459b8b360124537443f887e29f22f4cedb09523b72212c991084a29c2192c503064905ce117818702e5158e53e85030ac50abe00082ae80ff08a405a809500fd17961148085067e01fa205c22f031205ca203c229080d0a7e0fb81fb053e102a22cc45914fd17861d58adb075905065388031005205022eec3af15620ea22ecc951162a25622ebca770ebe2c243ae44e589d62b4c272444b889629c2059c2390165115622a8a7c8bab1d6c53b45d38eb229da2e8c75f14ed001e00388128b9f1c5c539437d86fa29ea2e6c001103109e613c8a408b970014424455584fa1552081c10314dd17263318a6e8b8f199453745c591ea29ea2e1c8f114f50a3e000828e8b8323cc53d426b84d626522dfc22f02e50dfe1bf8a7a87030e0453d4385870a29ea1c1c38314f516f612786f4844f08a403f40fd81fa29ba083c10714dd03fe07f8a6e820304045374105820a29ba017c227005d07560ea8a7488bf117c53e445d88ba29f222dc45b14f9070e0e18a72837b06f45394071800601c20dfc1bf14e507060e08a728913122453f44838906) (q (ReplayFast.packedGroup 6 0xca220ac339018e105440948bd81360e9226bc69109ad119e53882f91616119a45dc84d12d6254a45cc14902962a2a45bc0a1044122c604c85e4915f0fdc201884d097d22b609182fd102e3062455c6410df216a436e4897930e19144a743d592da10941ea8958900b29d40c281dd03a9170e53d88050b851cae18a8ea50d2e218c3954749862a1ddc3d58ddb1bda37543a4429d8bd2328453a8a73191a1e9414e8ca91979224e18a872a8aa71ddc3d581d30ef617a42a946858eee1a12184c7ab0eee0c22310c3150c41152e2f487ab0eee074c3bd854b1d4110c63bb84308ca317a432845598ef6156217fc77b05fd17ce2f481d30be63492180c77b0601199e3bd8666857317a415c48918bd20a7217ac1d30bd20bd205ec5e901790b3e2f4877b03a60b3a186c1d30ef617a418642f783a617a43bd82f71bcd17de0e985e90bed17d62f481d30be90c162f481d306090bf62f481d305f9048e2f481d3024517c62f481d30be233e232ec00b0cb9189618a86248aff0c542bf4639862a18e22afc3150abd188e18a86228d131eac34446878f561a1a187c777061d0c463bb8e430621223e3d58e7a911b1eac73e418b831616fa31fc63f11be253a122c24315820912441ca7b0436220c40e84c2911729dc39788878f1e0a320ddca73049a06ea15bc2b714f904160828a9f0205220e46788d1043522062538189054921c653f84ad08990dee1bd8a7685af0b5c16e821890d730c434c8c2e8f9b29ec6f983bb0f9921a6131824290c73adc74b8e9e90bf1fac2da485d9d5620bc756485b83a617a46508304909f120c5788484909326044ad484792c62542422ca7504c6210e0c681d690831e04590877e85131ffc3a182888e6b1cd453b483b8f1e17fc3c1446f88de29f232ac7dd14ed002e2f486551082327c41f883b0015210615c800a907f1e9464547ab94fe39c421f8e728bd3314c2f78c54862b17a453f41d383a61eac537859d06291dde7238e450eee25e4537483d9e52193a41dc29d017920e631f86050b3d20de05c82670f2920d653e82b50ee7129422a425384a61dcc2d642a9855229f2417c9c51386088a415c3fb08022a2a206c40d07dd208e4b683f70bb112ee05c84ba9037027430583a890330ab41da85dc902f30c40a68c2e902b209443d81fb1359204e1fb83ee9023207c4d746438c7e190c10d405780ae203e01c802e901b25b41fb8956901716ac09585569013088c365882503f621ea145c28b0bda0e0a381ca6f0d2616543818b050b8d1c4e2ff87128e071c0c5374805960e115a401c7ed160a0b2a26cca710446169c26c47fb94e21a442ff85aa8fe7129c24544078c0a101a165ca770f1a0b2a3f6ca770f1a1b4c28d41ef90ea07bc439419d8b5a06742ea47e9807a00ba34ec69d0d362a323a8c3570ea2088a3edc45508ba0ab403c82208e9337ac7008e130e911f561ab8223104a21ea3cbc06903851dd63ba887a82db229c3cb416982d205b423a47d384c608f20b6c16d02f611820b4c16f02d211820f9ccb303e632d23e8cca10ad91f3e53b878f0bd611d23e6cdfb0f97383c712447594ee174c58c85d485330d5c28f8474851318143bf41238512048c14c47b7810e1aca3d6c0490b3203fa3b9c24d0ee629da3d5c3150092074a3d4ccb30e3e32d23d3ceab138a3ab2015c103005603fa3d2ccb303ca32d21e5ce1b07963872135c26b15191da653b8a7304a61da436781a10b6d1e8e66d8ce28f43099c12044c19c36130470e479f8f0a065c3bf479d94ee1b3c3f4851a8f37115c0bb84c284030acc22a41ff83fe080410c425d84ba09023ccc897165e22623cbc59713aa1c6a3cac24d04811df653b878d0ed11dee6b4882d1ad51dde72286a91c8d1d2634186530d0a38f4343830f0e911d7e3c5875e8ecb1d9453e4775960221e23b9c6d514e51db61268a7304a6146453b476994ee094c126851b0d9e29ca0b1cc31185e05740b182208ecf16ec10d4765856612e23b1c19f0a3512be25780088ebf1e44546475d9c2638a23adca7f05ce1bea3acc26704791d5e0a1812908c11d5613283de8ea70d5c111883111391d4641288768e9f1b3410d474d8b6a054c2db47498d1639f439587479d1a1cb67518eb485ab0b54110472b8c4a188c20b862705f6104418544bb849a12ea394c78f04451c861348a8a8e3b1c9c2dc471b90ea2cac43b471794fe129c226471589de13aa389c78f0f091c462f588f889ab1e3c3018784842329bc2ca88750422056458284d48e1f26bc0cf89b68b17162c153470d835606643c3470794e61b3c3c685d6886b20a40aac87302aa21ea19bca7b066e0cd42f584348e07165434984d48e0329ec4148a2b09851bee37d8a7e8dff16644e688728dfb29bc4ba859914de17b43f585c88497092c12d83688df712b422646f5844607ec0f789ac8de729ec2f58360842305640aa85c682e316b40b8851a841f29bc34885e70699031610782110549030606080c504311bc63ee86df0fad1bbe25484ad11291bb60ab85b88dd7081c10286a68dd31b4c4e289ac82cf29bc01f8163020105960b3816515151b9e2ff86910d1d1b9604e809b0aad1b8e40d882f0b991b8620c80bb07dd1b7e37c86f704351b762c882a68db306242df44b394fa063428885a11136225c15b84b308a91b5e53d85e31456) (ReplayFast.packedGroup 6 0xbf4091886b1835299e53d896308ad121624a848491e729f435a82b511e5299635a840a94c729bc0a38a50917b144445e4a61877202442f04a5f85a234346914a5d8676086252dc33d14a929664318e8894af1f344314a5586ca20641d58091044120762bb881c85a32844168455994221562170ca1105c119965088664857b284415e42cf94220b3a17bca1105ed0a6e53884190672026c2f0829b06c91de653d822106ca0a541c147718c5625ac4ad40d18ee21de42d5402f81a2015401747b7870a0e0414a87b694a713bc2788a0c8aab13c42aa4a398a6a28e2528ca6f007e041a526c341119a29ea243ca7f0872121a523c64103ee06ac111491d91aa2472502c5a9109a261c5024a41875e01441d2442b930e10aa0ddca73008e06ea470c6290fbe1f5a2b8ce290ca615c470347a39a2215ac2ba87a2889329dc28f85d68483090422488e0947f0d5c27985970e3528f6496846f044110fe21f8a7e947321a455c87d28e4f32cc3938cb491eb3a0474448e788de23d2472c8e711ca26b251ac963109a12fa2e7c5cf160216da518ca770bc61cfc2d64a2f92c610da516c005044523d649688f48ee729f43b984a5145301bc22f4a1b8d1215b24faca7b122627d23b9c77314f9286653e818d126925c65258970886f260421b44c79b96131c6e64a1794fa12c41b54a138f221e0a508cd3104b234ba05ec0bd194232a2507cde31bc20d044668a7a936329dc50f85ac8ecf1a8c3b3469f8d3e1a941114853831e250a050c5a90435022e305880a8107020c0458382813f028404f8382863f29bc10c80c1063d0dae53e850506d5162e429858a8c8326c459689b48c7b18f4320821a941b078c0ef8a8a941714f41234a0994e2106414d4a07991a17e45398cbd197e1e9464f856c889311241204961867a26944b08a7a903b067411145cd903a0a042e64a058c920e4c4a749199c4a389c2b88e070c250fd648c83f493f70d044648a7a93eb209c2e149f3903e1bfa0f8c43b087a1f6a0f4c1e903e20d924f7c23f157a090a3adca7f0a7a1d6a331ca2304f1197e331865f1a06341467d8ad519dd278629a84cd09c123ae11e897311d5274650f89ae911f0d0419c8588911b258c464895a8e0f29dc50f81708d1329c460c812502451a1e3838a768d0b1a14344431186221a2217fc3110d0d0b4616882fe85730ae466040bd817a330a344c88d0d1110c64468e8e860f10c47108e3a86030c043bd83071b691fc61808db08fdf0c046d744318862223a187ce3f061d1f6e06b89e08c5b03543168a708c9303543248a7084b31f6c53b87f104b229ba3edca730fde29da323c0d50c8e29c237ac7db14f9058653b8a730daa27440b885b70a3605840d086f493d710f453e4769849a1da20bfc17f14ed23664ba89ea8d8f1b1c53b47e38fbe1f8a02bc0b700ad200e4018a76883f107c53f46a191b21a824b2c73b14ed00ee16f803a901f015440745c191ba170228bceab1d5a145c4b246d9887a1b622ddc7370d921bdc2dd45f98ca217e230dc26f0ffe0da224dc61b14dd05f60be849a93d717b447c49e98b2a21e247cc829145623e24f2c43914f918ee3f585468193255c25f82410c76032453749e39c7a0c3a02cc059005d278606c821893bf1b342dd49dd945216ca363c6c70f1a1742283ca770a0e16b24edca770fde1b54283825293ab032c067821893a720a437f413f94e204f4552813e93931a14343480f816e203a4d5c85510ae1d024d4ce2510c7223c71c84308d3326f4756449f9966127c65a415182a21a6453847438ffe1f5a3a0c7430e82086a00ec01d003630c4617816302a229bc4358a70907b3a047448ea50d2e189420b883d0822189c4318622858b269416289631345185e6e58ae31b990c2630b8308934b233419e8a7a93470cf453d449190a612424cfc4e315d613a24a1c94314e9267653889870aad23ae4758a6e8c6318c42ef873112ed04160828a6e8a0f2c84283499b93fa280c2ec499599de15d467b8d0c90bf29cc2cc885e932729f4253845b15b624ba4c8c0d70d4d22b65378c0511591d1e311888d0e8d150e2a18a749317261c53848eb8c7623aa4c4c9591622253a047c455011e11724bfc8d311ae086a4bbc8d70c12167a171c14902960b8c19649718c8a25c22b5cd130ad633bc67b497384862ae411e497191aa260c2c448479192211a4b7c21909a200ba4b2c46b151525864b3895092bb29cc12681bc816b02d405b8218929b38a475a8e3d1d460c3c4a5c88d1d19251e15a85dc928712b4152493f8fc2272c2d9493594fa129c22a492f94fa129c22e492d88da29f2495c64d0c96086a494c137156e04e2492c96d12c60e02491c7dd0b5924862f789ac923f1d1448eca371429246e15b85dc922f0eac56c83a8922329ec1c28aab06fd243e3ff877e921b29c4480c09b075523de3ef8a768d8b1f7c2f685c886f70dec36248f5905e000c11048db91b629d2479c18908a923c650f8a148b83265c2e048ef94ea075455281d691db18dc475c96b12a1170642885c09023086c351881091c725b44b1837c91c309bc3c345cb9372172a463c8c714ed236e02788d184e20a921ceca6f0b320e723f1ca6f0fba1f8c539803f0201233e2f781be918f1cec2a348c58ad237520fcc87b02aa07e411148c181fe014c08043298406)))) (q (q (ReplayFast.packedGroup 6 0x26ba09bc271026d00ce01980fe85930174164483d9d6a10ca0a1c1430b9120e634481250976300a1c6cc8d14e629d465087a507191fde26883d2859f231416747f5818e0f4a1e4cdbf0ea90f0670d8e1d07820f2454547b58672043c2f041cd83f607323d7cd2705c11d9e7558a3d1d5911ce26c84d708e51cc665e82ba812f0d4c04b45e38bc61cc23aacdd5059d1d2e023895c8e93093c34f438d8ada0e3239fc049008e21ca398c7311071025e04b83a48be325d42f8473d871a3392396c38d0c0115ee2ff857a8e5715f417b44c3943a130a394cd2305a10ebe1d78a41116d023604682268ab31f6c123438f871e1562066c0cd012e04da35fc68b1296183e39684328be30d5c2f845a38b2a21d227eceab00e63ab2191cdfd1c1e24641918e24816f024409f403b80aa02dc01d418189fa0602214c4290b450abe15782188823183c20846b9925229c2358cd030f2634120bfc17f044519de538898d0c1616aa1fcc34b07f21b8232ec0d30eb118d6414850c8a0f141c53b462786962582283ca2b0daa141a308c6370c561d545384607930e255a0a1c14306990a162f68a2b050917de28186bf0beb0bcc27045f392ce17220dec5ed037913663fd84d881f703ec26c44c39052130a2a9c259048507360e685528af7044408484d70af62c0c3fd45f18e36165427945b78472088a233c5a908cd16c639e873f1105162e31a858f0b91154e44c8b031139153651588028493092412d8242880f1cc4203454b917e26044ab425d84920972191c3bb1be10abe19182ae8a87189c17b450f950610c447a872a8a172a0c41e44f995061caa274ca0f15061d2223cca5901aa216a219ca831125106e52c80d5141e28442a94313941e296406a8a11062a17a43d587770ef6074c2ad8312882f283c52c80d51422152a208ca0f0c21102e06a8a590be5100e5078676878b283c21942f581aa0bd2186ca0f14b20354508830c874f03542fb438f81aa29642fa430581aa2964182412381aa048a1c6ca5908f10e2e52c80d50be10e2652c865c801729640058cd719d90d6e541841685ef2a0c20842cf941e37aa166ca5919a90aee52c8cd2854f283c6f641bd92ea1c020dac4730b5506ce4c685a70ea50606287835b073d05f631484d70cd903860fa83a2807b1e34394402f807a00ba06eca59141e035416786110c2e0bda039ca3d047220ba016c503047600b40398a7f094a02fc22685a5106a062453a4073857629fa016c02d057629fa018c511143100b653a8073045e13441598647047608cc11b80c70172030c05f80dd02fa00c40c088c914f629c44c3841b080622ec46e88df149a29fc1168717094e01ec24489cf01c203f41c187ff0366017403681d9005a0d920d9c22f09a201ec52688c914f6100c1be84db0a060e0c1dc80b914e2261c0b58a7713321b344da88e70ec903863a580e906f629dc14386cd0f5e140c3b3818f126901ce05c8a710ffe191c11d8233046e031c05c80c3017e03740be80310302232453d822d14e2261c45d841b080601cc42688df11ba086c4558a7311aa281453a871714fe129c2a181b514ee1cec4e78a4d133a05ac17c809d036629cc1bd80e113620a3453b85ef0a3e070c2c386b7056e140c1d441b5919229ec07e803f036a0d9420581bd00f613420d9c84d115629cc201895f12d21ebc0d982a70b161ac4024886710c21ae42a680fd0b0e16c43fb8087056e0b343fa8005039a287c35989210385060653889870c8e16220bec503058a138206eca71130e292c53f850301ba138453d8a4d146905e627c850b1419037e30080db8c0e0b42053c987146901ce53f8489094e29d2018c2330062037c06d80b914e2031c06180bf046e08ec32381811496030c05f86b50a0629d40638a7f0e2e129c42c848908b2273c4238a7b067a0e0c276807b09e213440c48a6503ae17bc03980a7034e125c0be817883031ad42818a7509c213a41928a4d067a136c0c48a6514f617bc53f87170ac2129c42c81d7091206044b189cf034e1ed43e38a730b6e20a438f8a670f3607e20deca4d11920e0a06ec503067a2782018ca7f0062129c53a403194fe0aec323823b046e02e405f80c3018e00c428180dd14e2113442c818114f62b94270885914ee1cec4c387ff0b12128446e86f08303258c42385d9134a138206eca4b14fe1ad44f08325071629d453f8189094e1152018c5030c8e031c05f80b901ba08b411d8233046e030c018818114e2261c5258589119229ec53f81bd094e29d20dec1bd14e50aee21e843b09a106f60318a750a861acc1b2802703b106061da83c514f6287446480679052299a018ca7300c61ad427084e9064a0e3c1c48ae5134a0e2c1c684db02ea29ec414896308ae1e6c1d38221006206f40e189cf00ce248447382ba82eb06040ba85be8c2f185c6db4a8394fa3c2c2898f0c8ad733f42b54a8194ee228445383570bce07a61d18a7883cf079c0f4810e94f30d3457f83328ec706ac3b143a38b5a0e8c2ea4a5999921cd466548ad94fe125424148579c4a296242ac94b1d45183642a88570435166e30685588097166c0258a7284cb0994069823c85fb099412680b90a6a091a092c0d505fa22b206acbed17de049406a8a7094db1fbc6e14a6b94f625d42f6850c8e731cdc39c821a94d329fc29a848485fb) (ReplayFast.packedGroup 6 0x2c9c3b7851a94cf3ad4751894b13c628a61dd8e28867729ec19d82930705120e4e78482943b109420c895290a316942384821945211520cfc277021d05de53d892b1042287425384390a6a19341c9864b0d4621441b08a6712c605dc0cf848895df24ac28185c1056e07ca0a0c06d06c605041104aed8a2628dc27042f78d160bda575c37b0b592ba61bd86550b5923c639d88f0805700ac1b24ad595aa29da573ca71016a086402a827e95cb29d425388190a6e2b7a571ca8d1382158a56fca750d6608840c288ee95bb1b544e84adb865a041a56cca6f03ba1acc1968ad7810e04120c1c1dd0306075a50aca1f0d46285256ac73b0fba151a1c5ca7d03ba078435982ad0715151613787ff0a8a29c251fc84d111928c60b88763044522d653b8a2b14621a8a2c6ca75095a016c2c648b3909a28fa155c8b511660aaa567ca6f010e0fec0ad80fc80c71344567405f80be010c1d5404580c601141d54ad1849a0da23d1cce319fa1e8a567c24d06d12b2e00d801501220d941d5434d94de17b44b3834c8bbb0cec15985dc95930ee4048814501652b1e53880910bc2018c09c438b875e12e20fac1250ca232a43988ce5071607d453b4ac58b32273438c4ac394ea075c04786b290b729cc0f0803f10b5160653f84a7087216024f4c41f14f904de45389e8816f29c40a280b6812b29c404a8136837f06fc539493594e2306c40b83a68bfb368c208459f8bfa167a36bca7b11961b5a0f9c439126907ae6598cb514ea07cc0f54ac186ca244255fca77143e174a544c503056a025c2d248b58ebe22d415542d394ee2afc169896310b21f7436a8a2b139a10d440a8a88916f191445b495d917e25723e8c26f0fa12afe55f843914f922de3ff88b6957f14d437d4abd84ee00220edc6b303b52aee0d58a910e192ae645f85c48e43096c3904a858bd62a122c6c2710b1920de751885d106d274e4ba89d28d9f1b3c5444ab792ea16641fe4ab594fa06344974ab38a7a122a0f5c1eb044111ae2358465151520d613883708b8b260c3228588866f0cdc19a85c480f3063c151406f80de01e447747d1831e0a923c0c781164a1e0a18ec31d109a22a443d46998d323aaa37fc4910dfd14062808a8a86ef29f4281883486bb0ddc1ae84e28ccb17e43e882ba85d31ffc174413b94e201b409d432394fa140c33242f79c0e0c8c3298863061e0bda2fdccd919c617ec53b4ab19a1a0b82503c7ef140d290607c86d3150918ce53786331481171e2ca85c6895312a453f4aaf94ea29f42538a7e94d72cdc535479b85de1e6a556cdd9054d2aae316857a8f2b031c3ca474b8e9629ca554c9cf092a2a9e414887290fb20a443e4aa589b6200a208cdb70ad210421fcc2db07f12a8e002803c954325d42c783fc89831304712499599c6265254fc12f0bc1262e05c898a953b17fc3c44a9b85e622aa3cdc2ed0f35282e17683eb05e6282a4a6c68b1bf610cc70a894c8a97259c308854a9533259c303479b85e61fd222bc6050aad07e63cd81f908ad2a5e39a880288ef191423b4a959c4a0c3a455c0b911552a4e16d88ac840f1fc46e1407f840e01fa2aac2570aa90abe26682ae8e23245438848619496287442688290d42247c4cc886095232c343c4419f939e12544db89af033e07e20e8c9cf092a0742480c5091201262e324898a8c0f18ac3034a8f89b628744cf498b9316255a544c72f007a175a2fdc5fb03e92a1e3f682cb04b20dec2b24a858e5e00f43b042fb85f60c2a467c8cf0b592a0640184d894f326543944a6598621a7c6174a4194de25d42c786c4947b2bcc271428594ee1cdc3ef8284915709344554a19824615b2503cdc3140b376416646218696188230cce8b1d3e3adc311857f05f6186418549b194e21a7c01e85a708c105966188165185d238639788e08c43140c27043039d163a7c75b86230afe0c0c32786198e5618847598e810c3125866d188f292bb260451a49299c2a38a2430c92b10c1248615b84b891e715742b487548b8b2c242e247b79d56239c75643ff94f60ffc3db4665801e0034479457b8af629c22e6c209001e299207ac85101ea1732180c66506010af615e83008ccf19943334403857a199a181c35b06050bee1ad82fa854f0a9c2014919854e3802166c2a71bfd0ae615c82cc817b02f416642e19a520b8215dccbf0575144e2898a7c83d307a4537490f950229ba239c47314e1130e2618a7a819b0334538458b8b1629ba308c6490c210bf610182fc806300c453e45e39196178a203c5df080d06f60de8a7a91eb29e45374397872e29f208cc05d04de046417c4881910229d2191c3230f99236601f814703c2013c03848c582d60d5a430c96310910b766188c2f10c2058a151c60b121d0a3e151828e82770cb409d402f85ba00ba45bc72f0fad102e68680da85a3102c16846c58d8a29ba093c1270435183e345860e907b0cd446c48378d2e20f217bc94b1d123a8c74f8eb51d62188c17b47cb8f960c3a0e0ca6306c906fe0e08a9f037d0a7614e82ba8b63281c15d41f58aea34320bfca7703ea16c40ce817e81bb29d465087a501b91d2615685dc8d131a240928837180515f66188c2f0e92058a17bc57f0c420d6c2be830305ee193a04bc421012d22ae13382469127051c0f08070910728ac42d4861800a1a7a42dc1c30bde)) (q (ReplayFast.packedGroup 6 0x140c19e881887ab013c13f434195360bbc407406180c229ec53e85350f821ecc2aa83048507136c4f684ea838321642294071939e1602030c06100e21914538414b939a2b7209ec223000a1aca038c6470c6e29bc1268a630a6a22ac322813d04ce0d042c98a7d0f821ef421c8209041629dc2298071031e06140e0814b10322424485843c8297088419680950f262b9c04985dc80e329f4253808f00e104f653e850280e329c453e84a700ee08645738055028a076a030c53514fa1f043d9864700e210e4322863714e229bc13388ab14ee0824105833d0a0613ac229806114fa129c3228a7104ce140c12b84ef09e218dc5378a77049a21343e087b30c8e1f241ea841314a60c1424784c911720a0c298810480c304f40a583fb15ce0414000837b00c224aa09eca7d094e191453882670a06095c27784f10c6e29bc4558209041629dc12685930f82191c3de8a53060a123c26488b9050604f45738793013a01dc0c787888a631e4c0bb4257884614c20cfc49506621fca0bbc37b051902a6596887880e329f43e087b30f8a1f24325864d00e21a8c53b8a1f142a277c36685cc80e3140c5778185094e10e4495864d0726192c35181770b8201c450f8a7680e30adc3228a710c6e29bc58b8649123e117c19e881912360cb41b286b70382013c01f807104ae095413f80a9033d17363b5851a8b6701dc2ee81850381164e10186470a6a1aac3088a6e8b1729dc2f3888a8aab29dc51587ed0af2213424a83571052273c4b1887a8a0310e429a82ed05de0bcc310402b80560e0227dc267067a14d420c81f51025139e4b18aa6898b29fc1738470886737ec70a868313921a2c5338432896712a444a449790c612161dd8e2489031be436e4477947a139a223c94f13122564324896d05a910f60c7818d0efd10b64ba8599139a21f21f4c50314f90f8e53986df0b690d1e53f82eb10e10cde4ba8a2513961f9c2d9430594fe129c21c848881c329ec537863712ce1f7c2f680e10b250ba64c38a3e82e70b6c0b942d594de0cb456b822085a3177c47a42c794ea129c42142b995f621ea14dc4f70a010a1e12c87df047d09ce15c8cb3017a22446468c8b159a32d2131c9cf092d097e5378049058d0606538818106ae263c3684227866e29ea112c803150d07d61778a0a822b07d4168410d821a04520fac30503e9087e0898a40840b195446341ff91aa27ec4648acb14f507ce525884683d320d453a418783e629f20c1c199157505fe1748a7082e7121453f415d880215520a1c0c71315046e5498a7e82331ffc470406780ce29ea07ac4a913ad026e22182050315026621684e080ff0d1c03f4095810e2b22049ca910f0d015e1758056801b00342e6408181da03d203ec2d51c35005600c801503d5009e0138a7e80ef01f40408454804f29d41f483eb05da0bbc03b82ef05da0fa41f180270d7a10e453e407783fe1f4a030c6cd0641009e01386ea80a30ab4196402790b20fac1f183dd14ea009c0308a7b030e08bc52583d7012a24ac02888d51302256c4b5807714e629f428884390db2129c0498ac304c5024e5378087023604140eb847b02ba046203bca77130229d40c3873b143e1f7453e82630a2210e425383710052075c02e86f5096608e43f6835680a3009c1178a7505b621641f583e307ba018453d818714ee1cec50f809915e61f7436a89cd15d2098c28d807714ea009c13183e307ba0144223407780ee24dc1c98591073501de04d843f02e629f401889930a22129c1568077005208841b28093008a0894059409b8fba287c36a8a4b0ede23c204cc3e307ba009c539809900a210f453e405194ea061c53a8a7d0a22129c561809300a20eaa04cc85907d60f8c1ee8a75004e0184539822f012a0fa4137827304e2097c5388987013210f453e409982e624ac53d8a7514fa129c24481a7091e124c23d86c90f6901d6368844b157d018652588c912c611dc538809b04e204fc2ed88c9030e142410f806113d605cc03a822110c213ea04ac61f0b81009e17383dd07c60fac42c86a70132089c1bd802711621312013c099044e0dec3578a6f12d618dc0a18a750132089c1bd839d14e629bc31b896b027e0254013805d14e209c41148a4b12ca29dc3ef858b02fe26044c281e9050e086c24088990952060c14d8a7c82ff29bc4b5858b12b60a1c1c9414394f6232453b8a7b14de0dec3ef8a210c66050c0bf46af8452292c4c38645111a29ec458896514de29dc4b587710fbe23742c582870435120615b8833117a29f20f4ca6f114e229445088a314ee1cec0f485e70bda0d5c53d824f06ca24020f4ca7714de23d40f486af0901176e538809b1411167e2ed859e81c3050c07045218a261482372c24f08f91b2602e86e48797202c111419190b2120a093c191024d0b5670e83cb05a91a7e53b8a1f100515de2bb8a7683471a7c230414194ea099c29b41218f1a26c208eca730d92217a08dc1a5034603fa08ac1450236048408e81150281116e0a2849a8107027c041845a95f72bfc43b45778bce15da028c06500a2087a014c1d700520a9257cc645130e042a57bc3b907012bd62ab814d0d1d1d2e53984950e9518ee1c1837b0c7629da2b0ca7f0ac210ec10c4af394ee1cec53b86d50fba1c1a03fc08500fd231e1bd88c695e31b5450f89b48edf) (q (ReplayFast.packedGroup 6 0x29da141c60b131a1a3a12acad314ea095453f84530dd5095616f851114e629d456987290246306c53a88390ffe12a40928c050fbe2b4c4c38735109a25ac12a860714fe0c144d284a7139e0a0c02e8679018a0fec2d185fb0f0a1b4c290851a8507048c60d87ff024a301437385fb043e0a0c53d472994fe1254182421f8fbe17b4515821e85bf16c41c680de81e703cc13f42d985b20b7c179471f86ce1772377c5210fd9168e3c6851f0b451bae17682ef05e5008e01186ba87f729dc2bb85210e250f3e53d8087079e0fec1c1421d8a260872028c197132612e40c280508d8b261c3228a6f0c16257457a810714f5191e31b8981117518f61d58a7a8c1b0cb40cb82ad097117ee1ab85a38b461f522f9ca75031a23422e6ca7b050206f200cc01f00322b0453d4137826e229c2ca87708b6f25fc3f445ad9a361734394451194fa10e453f44e399521cc222bca710c7a115c10d42e185c2173206fca7719b217ec06f820289af29ec08789108953048c0928c1b0c563012246c51114f900a601486f503ad11a6101886888ab17cc53742558246049460d842b1809057e087836504aa057c52844518fc62bac082444f8f7a1efc4a742c392560b0a191ca7d09620c8a1f0c6cd05010a0e281822d05062a5a1e4ccfb1a210eae281833d09c90d7e4dd89bf15190d766db856907910c9e10187e683e3192445f8a2e80cb2164229404d809a01941d5419582822b7a085c44f08a20a9207dc96d12aa123446f86ea80831c9c2db40318bda19b2012ca7502160adc11d823714fa29fc253802514fa00b453780310811009621784390a06061c0208351089a0624012403194ea29fc53e81f1094e08ec226810b056e29d453f864714fa07c40168a6f01a629c43ff87fb01f600c4253823b046e08cc4c8818906ba1222018c0d314e229f40f880310ffe1d14253802d14de08ec53987e508b2113424488591322273c2cc81890ea211542898194821729f4085843914fd03ee07c80fa8217042c53a422d8a060262085c3270c8e0f8453d884d0216292c11b823b064e0f8453d8963046608b40648a4d06be13821f0c23b046e0f841938647149621344a9896b14de00b453e43e181320d7e2818a7c864f1d6c1938a6f005a29f2193c327005a29f21a2c7e514ee1ce436a85df0b590c9e1a28745064e034c53887ff14fe08ec119864714fa1c5c42c899108d2226c34f88c486bb075c0d385be868b0c9c11d82370c4229f2193c23b046e191c204899f09b60f844cf871f068a0db41af835d06e6138c53b828b0fbe222c5578326868b1c7c4cf84db06890f8653d833d14ee1cbc3ef84e30aee0c9c254884d121e22721a2c96714fe29dc40182850fbe0384362857911960a0408b83270c1a1bba193c459089a122442c89cf12d60d5c3ea889b025221d20fdc1fb0571062e1a28a7b12ba0d140c58787047608dc06380d3064e29bc26b8a7b151e27d2193c0d314e208dc11d8787068a29ec46187ff018e29bc06c818b0c8e0c9c117832514f908760c7821d05450d261a48a74868b0f84323823704761e1c1a2859314fa034c1198a710da2017453a87ff0c1610f415284a714fd0f8653e823704761e1c3f9879f07c229ba3f9c50301311fa64b584368f3f00b453e446388c629ca1e5ca710c161ffc1e544d794e2135c2d545c394fe12942e1474194fe0b9c23845c385ce1132239c7df0b150f2e2d5898302f60f2a1a2c72f14ed0c9e538860b14f61b4423985a9104e244c1938a8f0b85062e0c5872f14ed062e11b818b04761e1c3a08a7b0b260d144c086470fd208dc0c5823b0f0e1d0453d85930f7e292c3cf860b14e202e4537833d09c51fa63ed8a71017222ec53747db8ffe182c3cf44e3954a138a3a0c34512b91c7e3e189ab02150d1653f818b0f0e08ec11b82330c8e03640698a710da201742d483450e8200043ed888114f90d1630587ff0f3e2bb453e84690689142602d8a7503120d2625882a48317062c53780b914e2031c4b8818b14de031c3c3823b046e257453d85090131062e53e83490f0e08ec11b823314ea1c5c53f82c7094e1c7c24489cf07c2035c353818b0bde23dc0d3854b94e616642dc43e1930210221a4c787047608dc1a487e714f629d438b885907c2152a3f3c50501311f2653b873b0a350a3e148828e8e3f079438f8a728f83209411144b5896a00223dac9b7163a26ca3d9c9531676254238cc6d50e311b764b586dc8f0f29fc21c8a7c804b009410c46b180520882332ca730dbe273436a885e88d30174440411d94e61bdc08e43b1909a0ec2231c5990b69036e23c8cd90c02049433285fb14ee1ac406d42e3939a26b20cbc2e308c611a445c41938326065a0cdc19b03421d823bfca7b010e2bda3b8cb2d10e9065e0cb851a8edf0adc2c3476b9242226a100c20114f91d0e29a830483fb22540fe889a8df729d402a81e88dd7190c36ec49112a51b46538898d02fd1b2649382228d7b29f425284390ac510be281842e8d5f0b7c3f4465594e219144c3816a8c9b039c24884808c6729fc2d286fa8c3f29fc2d2844c8b5729c430589830ffe19142d545b78f5216dc0f546118e8a1d0a2edc2f309d917361018a7719b226521d4c2ad076a0ea22e0c9cf095212222c9c513146e02622c0c95f151915560308a7481bf33bc2ba80de8a63) (ReplayFast.packedGroup 6 0xe02004c4f103be078c538808d14a60a6c295800880870dec137805d0efe010c02988f50ce629c409c884d143902365388091029e104c09c402594fe03ac08c8a7b004a0a4c14586b703ba078431b826f0fbe01740c586af02ee0dec3bc833b05e602344408a7c82ef136c24a826f00ba06ec0958673074609fc00281510d65046608c84db02ed0a564008510852709bc02e81d914f900960758293004a1eea149c11909b605da0cec96b0c6e09bc02e83910cda19cc538814d017209fa0bbc7df12d618dc42681770bce1e340544177833a19b40bd80a882331f7c071896b06fa20b4426851f10f1009653d81770516136c24a863704de1f7c02e811906f600940dd411994f605dc14584ef09e207740f0826f00ba1de453e81190ba900960958673074629c400286b30086014c2b7802504fd06ee19083330bde1b540dd428b94f61adc31b826f0fbe01741c0838507fe0dec14a83330d6619cc0a8804314e215bc13f802482ef09bc02e81d914f903ae07587df01c629ec137805d02ee1adc1c084db12d61f7c14685e70bbe146c36986cd092202a20bbc1d914f903ae53f87df14f603ac35b863705160a540bb84db0a3617bc1ba86b305260dfc02e818b0d5e0bcc2c8808c81d709bc02e81d914f9038e4b5863704de01741bd83910cda038c075867304fd17565388ac70846104c506437f84de017453e81d903c2077453f896b0c6e29ec3ff8a710a6a09540328a1c82ef05dc1c0408d8d5e023410c428b8fbe0dfc14584db0ba917263f089dc8abb212c35044f791aa146227ac4ff09ea2a2a1bfc38512220dfc537837b12f21f7c2e442cd9b46157447982cd08650b463ef82d089cb13dc27784e480631f7c018447388e629da306c60d14f918f626d8a2b143e18f22edc4390e2e0bbc2ed48358d4e114a28cc96b0a311f4609488768aa7154c2bb433f83120cfc52e408b8ffe022a3d0c0b90f4111de26d84768d43207c35044c392ea130a3c2c7850fa21e0a2fcc81705ea12f455882e119ee22ac64585f88ff714cc1ea47f39d562704756448b892a122a153caad0c2e0a9a3f8ca05059a185e30b8dbe8f8309643ee823e8f0323244d2842e8e931e143e8878088c729cc4e684628a2329fc21c84a70f1e1e34426830508b2273c4b582ab10ea21ec2ca87c087ab29fc3538452828f29c40a383d4824b049415d8ca105bd12f6398883f02450f1e4be895f12b50f0e396883f08f10ef635987490d660ef41e18a0c877f23bc1df83c70d650bae53a82670a21025e28182b5012d091e2758a7709b61b54491401394fe14d422684bd05d60b940db82f30486004c12347ef92c610d23f2c535064d14f616f872c877f29d4477853d077a0efc35947e3884a260412a47bd860a11644e7851f06c720a44b1887a83af29d40eb8363030a013c1b2479f9302235c4a7479b9296218c27c47878b3225ac43a4771884a10642c441db894e076a01bccf7156100ce01b80328247048c15d8ca114311d6e53d8829145629ac0de46898c02194432f86690d111b163ff86c488a3114453b415f82be29ba2d1c78f0b450bd633782f4859b376c16647459bb62462153cddb054d1d0e6ec8918871b1fc41c647398fe23712373c7ef071909ce1398ce6801709cc00540bd817a339a328c0bd19d1180605e800a88f311e430045f988f23392092c1250bf10d1609286508247048c2fc40fb87ee03ea073c0e7068903860708a768dcb214453f468f95c21e6a2f9c5f314f50f8e17383e2801f082c007401b803629d222dc74314fd09b622d8a6e84af09b412b464d944e24fa0b9c17314fd03a6074864c836b06d45384017802e29d231ac86f10da16d228cc84d10910fe629983f8857b146468d863519d20af43d78cd90f451a263d782bc8cdf048c328466999de15d41e44635801633a432f45cf94e2306c40b82f4859f36dc6df82ce896b173c539410394de1aa408144278b2e21d220dc277084e12d2054c357015217ea20bc41708363aca255c87710ea20b447140098956108c004460792d2290c4a942c394960b0a2f9ca2b0c690ba63228a4b05d116c60cc81ab0f11167670387cc890b37cc53d86150909164636c8a7c8adb29dc2f585068ab33aac75689c3125a010453987a514e904fe38781f8808b29c40488045027d14f653a8a0d11dd08f63248637047905f63ef85ed02f914b629a843909d90ac653a805b096217ca008ca7d0562285a007c011001e14e42ac4521939a1d4223bca1f08ed142e40f821a89f33a04744850b149e13e228cc0bd04e622443288c9f0d12322a245c2db0a66122a00fca6f0bce0e7200dc05b0809005e00f801b002e129c56f437793ca0dda20ac59d0a590f8e29e841481db29cc07680e7139a16441f1451194ea016c4a1450994ee1fac28c44a5894e29fa251c4390fcd016626882190b4a00e402c443f887e27a224eccd90f451156537863708a911fe53a836304cd10ee24e84a3151508ee4c3863e846725ac23f401394fa004c2528a7e802708cc009843b14fd004e11d82330026004430f4233804a08cc284898714e1142653a850913a9117e1d7845e89531b9403e438d8cd219bc30b8dc284ab140c52d40df84aa306409185b1071a037a148ccd90f45095612a8a7c803329ec148801887f729fc256861e85bf04942b6425584aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2144268a7b067a11dc397842f04aa129c21c830514f60cf4281852d09de13c402e80b5031a023c10a40b594de02d42d48a71115502d653d8085067a10bc525884d016a1b341c9889703fd02d6017805d010a075453d81e3027e0cf4253884d08ee140c537825f045e20140ef8003026604a42d3836510ea29c42ee896d0a6202d20efc9af136a0cf42178a4b109a1cbc0ff87ff0c8a225c1d889f910ce1c4c38681de84bf0cf42178a4b109a0e4c44b8a711155095653987dd139a1b54579827d014603b43f687c90376088c35187910f16209425089ad137212da10ac48f094e11ec36186b3035206b456740b5816a0b520ffca6f14e222aa0f1ca7b067a10bc525884d14de280c44b8a711155077e111829f0d95001e3ec87f90f16001a0eac085034e29fc53d84390459069e42686a10182266416141738c961e7a09fc9cf060903063978a1f14962472042c13f14e61b543ee80ed139a29fc0608085105228ac21c86210dae1a8c4d740db980a29bc40b8cef01b504fe060882914fe129c0b98305139e10e42268859010a28ac31088c90dae045c3518963027d045e08b8963155105d609987d0810b030453f8439010a29cc3ee89cd0daa03b431088b5073104163e785070fda23a427940c194f629fc21c86210a060d0c23b872f010a29cc0d387dd139a1b5457989971332028c07687ed0446086c4128229135a270c3fd8189125d021653f805d068611dc3978439094e29bc182844d033a273c42c82ed02ea030453f84a7060a0174537819d0872113417681750272188428189f7020a021453885a905121a8a060c1df08f629fc253813900ba10e4310834308ee1cbc3ff85a70b5207540c48835018208a42f2809d0ace0f444fc878f007a291c371874e83bf140c0428a70834f29cc3ee89cd0daa028c32081f7146105d653783f7034e06b40d481de820b29fc25185050872129c02e8305089a021453885a90d4611ec11481a70db21a9a042ca7f068614b427784a708720c14249848f14de0fdc05d80af117204140438085106a06242df8175011e17bc228822083bf1b6418f41dd905e1b2a0ddc64103ee28c20cec2ef0d81064e21a8873059210a412f417993c6252c287860f10c61e9c260414f94fa1f7c53f84a708721cbc0178453060a21644e78179001229f431b872f005e25ac53f845310b20c144e784a70fbe01740a787e9134a168c049818f054a099c118857b08ee064c2fd417982f229ec2f68a2b10521ef41b0876115420f820bcc9cf12d61cbc3ef833d02f2140c525842b046610244768a7101ca10940ff8531032905e608c84db0b1605de40185fa82a322fc41e414f829e29f40718a7f08720c9a0a7c95d14f501ae035800c827b037c6d5413980ba063c0ea41319dea012a095ca1b0e79042e65484bc81e717043a940eb8406062c35540ad8fbe27cc36f80ac81cb25ac5398665023a207c37f40098e5e0022071c637149613da066ca6d05b2368a057c4ff083a2af2029cdab00a5028e09881290b7102460ec81e104a9014e39c87f0809729ec6f98432804b00945394009801229cc3ef86d508c61eea017ca7f087214a2012c6d508c5002642687ff0012259c2f68025134a0cf4380402594e2009453f86370012259c2f6826f0fbe01740178425127a012c38088f911fe29f42818ae4805f29c40128a4f0c6e00244b3826f00ba00bc0298a2b148a293c2f687df05021b343b0829514f9014e4ab8419019a29f4018ca7f11021fea017c82914fe07441828a7c804b1ffc53f80250c6e00244b380310bda00bc414833700a60a14140405392b623e410a87f9043e221415c89c7096e160c364402f8fbe163c0ce4025892a1f7c00485ed004a259c31b8a71143a00c4137805d145600bc4a98053009610b446786b3000a2072017c533005d02364d28957069500c60958030805f29c420c802f019a133408d4031825200c2025ca7104de024435c856f02a20d32012c04700961152004ca7b067a009400483d907ae29f42294009909a29fc3ef863714f60094075808d0146293c0048a7c815b1b54562400992f209bc02e811909b61ffc2c587ed01ca0024071813c814703ac31b802512f2254c21287b30cfe29ec0ee81e114e2095453e408d94fe00944bc8a7b01d61adc31b8a4b0fbe017413789530cfe039407180f314e210943d981dd03c202b4051808d02721acc04e8005007a29f42538a550a261e12056c02512f218dc52589530f6602bc012867f14e210940758a7b015a053c53e40af804a25e453d80eb0c6e292c02e826f12a619fc53884250f6607740f08177015e29f42538a55021612220bbc67f14e2109453d80eb029e29f2079c63714961234079414f83ba07840bc8a5481e71ecc4a984250cfe2432072c0e501e503ae02e826f03b229f2071c12b0b8d014e43f888512a5009653d826f0fbe017453f896b00a603ac35b802509b61ffc401857700121acc0028223026616540718383105a213443c4025804a293c5258a7f14fa0466281843909d503ae02e826f03b229f2029c025149e1ca453e4043866222b2012c025025229ec13787df00ba014c02184db0ffe15dc4018223000a1acc0048a7e80871f7c31b805314f61adc4b580250252010c1c086b306f6001401e828c80a709bc02e81d914f9010e53d83b90086) (ReplayFast.packedGroup 6 0xeec7148e3113c615a47408da319422c0c2d485a71b6e15d46778735191a037c6d58dbf0eaa017c14985ff0ce2292c42e8c3105ee0a2c2fe40a380ba06c40ec8230811b38c44b8813080bf38c4322859d061e017c14986cd1496023202fc6450ffe38c41498a1f149618fc35189b50b1207dc2d889f900bd023631f854880bf1c4c111404d94fa28ac0188a7f0ffe021439a8439094e0c14017884d0f7a273c4b1882910f62224026860b117e024c1978711031e06cc374892e809b29fc21c884d094e1ef40428735009a1f7436a85d6809b29bc042873514fe00c43ff8439094e21343de83050926169c01789cf09ce0124414896310f622a42818b030c8a023402f805d0cf2224c3c4818f02720a9404786f5023e04bc13b8135077e013202fc2e909d6381c77a8c05068a328465487a50e6215d41428db708a6033432882910c0233bc33083010cd615a45568e971d02368c75f80df1b5636fc3aa87451c261a0c0518df106f20dcc1b6805f07d60f7407f85e10352027409c87888147194c17f8ef51d7e29fc0bc8e310a01017e7188af909d2291452480d0809b017c02680b2806329f40188a7f14e209c402e837080671cb412f4031810a00c453e8a7f08720d1c23882e505e500c653e81d7010a079c01989cd14f6064c36a87dd14e229fc02e803114fe075c04281e714f600cc5388305037206dc21c884d139a1b543ee87350a060cf40948119048e136c1bd87ed0a3605c42b2851f12da045c43a4031991603b405182c90b5e09ec05881a701821a8c1148267006102c60588e3114de0fdc1a18a710dc21402058cdf31b6e306c6028a6f068a173c25e86510cd20b846d18a6d0ad22814300865f06021b9c5568a7101b636ac6df87551bf638543418a7b1452278c18880b0801f29fc104822b04ce003c3fd41e7805e29f20ebc19300661f740428735145622fc0eb8a6f14e229fc0c983f912b9075e4e6884d12c620a40aa87110fda13ca0c9c0330daa1f74042819319160a6c0eb802f14f9075e4e680ed01460b242d7827b14fa381c53d83bb1b6e306c6028a6f068a173c25e86510cd20b846d18a6d0c02197c18086e70ad22ab433d8df3140a384c7148a7101b636ac6df87550f9a0c3c18880b194f60cf436a87dd1d7e29fc39a829f0a0629fc2538439109a273453d833d0fba1cd45378a1f0996292c1028ad515e61fb404487d50a42192c46f896d124a0124133877103ae15942448abd0162079a14fcef50232136c740817112963a5c41b429b80661b543ee80850e6a0a6c0178a7c853721344b1882908921dd20c9c03314fa29fc5388305094e06c402e847e82eb29fc53783050a62005c0dc81b715b504a642689cd0daa1f7439a8a1f0996081457987c90fda159428f896d0956045e09487d4806701745378a7314fe00cc0ce808514fa114c17682f2806736dc0428c1b180a29bc1a285cf097a194433482e101be081c0198569022e37cc5028a7b0c02197c180838d155a29cc3d28c8d0aea33bc53888171c62069c77a8ca1051636b46df87551bf63854514868313c60c4414d8a7c822f0214537803314e629c45158963117e2574414871102ea29f2019c08514de29cc5388a7f00ba045c05d819d08320d2c0c98085006629c408b8a2b14de29cc39a8a7d0af205d20c9ca7b10260bb417941179b6e021460d8c0514de0d142e784bd0ca219a417080df040e180432f8301071a15a45568e0714e6323453888171c62045c53d8df30776281433d8e131c52278c1888a7b077637cc70387a51b6e15d46778ebf14fa3a5c0178da31b563a046df894b0eaa3a8c3e682930d2e218c52583030612184c2fe8ca10515045e4148963109a29fc5398a7d005e0c1409f8117032500ce0428a6f14e600cc02e8a7f033a29f422982ed05e505d64b18829109a1cd40178453027e0f5c0ba873f044a13ca019c0331b6e021460d8c0514de0d142e784bd0ca219a417080df040e180432f8301071a15a45568a730f4a32342ba8cef14e2205c71881a712ba3bd453d8df3140a32841458dad1b7e1d546fd8e1514521a0c4f1831114fa0a6e75f802f0bfa1214740879a806702145378a7f14e629c402e829b0176067420c834b053e021412c8a7f14e229bc14d8419017602dc02e8a73033a2134019429f94f6204c17682f28067258c53f8a6f14e620a41a58a7d08a610e4281813f07ae0bb41c5873f00661e5c10c429b9c62381c6db80851836301453783450b9e12f4328866905c2037c10386010cbe0c041c68569155a29cc3d28c8d0aea33bc53888171d7e29f474b802f060a04fc6d18dab1d0236fc3aa87451c261a0c32989c913c6252c7518697053629ec6f9859d0776218c30c83090c2617f4650828a853729fc539884d12c620a408b8192852b25a432642939dea1674431843109f10a2e66c838e8513112c2e942858ca20a44170425f8b3617f212ac4fd10ba078409c81e2842b0f14029867d13922532068ca2b0ffe3aac756869910ba27042bc871303c61a743d880d082f33a5c6fd85711c1e05e20ffc33d06ca245a0f1c78f1539077e77a86be828b29c4298827f028a0cb40c281da833f10e40cf408b811629c20eac02d0d5504ce2538439091502d63ee89cd0e31021653e8a7f016a02144b18829109a04fc3c08a35110a00bc43d40b594fe)) (q (ReplayFast.packedGroup 6 0x1545258a7f14e60384215806100ca0ba453d8175130e223c53e802d094e017c28140ab8caa267417c809d02ce187407c8a7f14e601843ff899d013a011452582e914f6261c4478a7d094e075c15a871709120c6418b8493091e0eb41d280ab076a0d941d981850e42076a07cc50314fa0ea4110824f10420d5c3b740e180ca29fc539806100aa011452582e914f605d44c3888f0ffe29f4016824d094e075c1f180e1005603e402a804505d229ec53f806514e629f4016824d09f503e632a899d05f202740b3861d0a0629f41d48221049e20841ab876e81c301140eb8a7f109a1cec53e863d094e25ac24489cf02ed029e00183af03fe109404e880a80cb01145378a7f12d6075c426873b14fa18f42538489139e05da02aca7f14e601940eb804514e2099c53e802d11560934525884d094e0184281820b025601540078a7c80ab07cc53d811f028a03e402a818504020bca032ca7f03ae29f431e80450e762134537896b094e12244e78176808b29f453981d70e5229f453981d700ca011410181d4808b01140538c8d1122180467785750cc2368c0eb8a7d0c7a29fc09f8a73109a079c60281250ca219a4333856901c2075c53e8a7f064604c41a983fa826310bc10583fa81c336dc33a8065005a093477a8e811c0e046421780df050a36ac10382a706ba028c058809105fe384c0708a7d085e082c281806b0ff5038671889e301c201a475f829281c329ec6f88963086a3afc0bc40a7814e268a034c37906e6258c41481b280cb213453781d714fa04fc31e81e6808b29f431e8a7303ae29fc5388065008a0ca43f282fd134a0382022cc8d1122180460d81230ca2197c53f8a710ad2075c53e8065027e368c77a863d14e63a047038cef0cd215d4397866700d229c453e806504ce04fc28184a70a020d2c06984190d5a01144b6817714de051c40781310bea061410040699c62079c5378c05005a01a445585f91b6e037c37382071b562ab41ae80a30122272470981eb067a08c65388a7d04ce29bc0a280550a0604641188a6f049a29c41338a7d0a06129c0a280550b6617d2118c5f50e3e17da0f5ca7b0fde381c6f88a7b1d7e05e20f3c72f12d605de239817683af29fc29a41bf82b6126a02fc05f14f9057e0cb8ae681f3051c5388a7d06ca18342ee827f15ce0154117815f044203e405b8233084a1b720d9c73f01fd03e653880b701f209b208acca1022906764e7812e81c329bc07086370f86189a0cacead10ba26841a7419390b211320bac96d07ee0ec20afc819067e023a0aecda31b6e15a450341358ffe18a410f857b0be104c611082ad08bd029e1a588cd014d04be4b188b2825b29c440b8c1b126a0f0a04bcdab06b901a6539813f0872140c02d80570842106c04b80690842016c15a84a712c620a418e8323151101a653d822d067a047c2988a610232251c1de84ef07660d9c157818900d204b40ed40739152229c46c8072825b06fc13084c88257108c55e4129948a0a5208fc49302b904762d1828c822f273437b86f91021044e36a8a1f0fbe2734076811d102103ee413850c81f325b450e40d194de18dc1ce896b01d2177c28586fe818b26940de40318f521c9c01840c192fa257c4a940b19c0e02c2059ca730f4a32341708ab1115604ac67b40b18ca6024470940a39c0e1a0433d8e13077637c402940918e86185c3a240858fba03e408986ce809f013c0ec404d9b6e081c026406d856e12ca02fca6f049a09b440c8194809b15a4502402b805629f2021c04314fd00ae53f84a70056021402e80c4805729f4042802b14fe10e41a3847105ca0bca015c02b14f900c651681ea805715d46028345009a322c0928651010a0a443008cef0cc20a14180803114e61b543ee85a71b6e29fc75f84a708a600bc18280cd0cd615a4556802b08a6216453f84a708721cd451587bd0a3500ae015805f14fe114c26f84cb12e2134c17685da80bf21643058a7b139e29cc3ee87ff0e6a017a015cc05068a0a146db80cd0ad237cc5028a7b08721b543ee8b030b4e1ffc39a805d1c0e140c19e83bb1c2619ec714809114f60cf4322873514de132c525820505821bdc118822b046e03ec036802a81233bd42758e8109b605c417f885d0122278c71886ea81233a5c35f408d902a00f202fc4390daa0cf408c84db0a3605c43f6803d0faa20944b4895f05c6270c4dc89930ebe28ec21e404d94fa021439a80310ffe29fc2d384a704aa30141a28ca119521e943988575050a36dc22980cd009a37cc0178569140a1944148860119de1984180866b078a0c147408da31d7e29bc02e8e9700be028c06f8dab1b7e1d5404682ed033a0bca02fce97180a0d140188ca119521e943988a7f010a15d41428db708a603340268df3005e15a45028651052218046778661060219ac1e283051d02273c426805d14f63afc5378e070776384c33d8e2905fe02c4703804d1be636dc2ba8c05068a00c46508ca90f4a1cc43288085052218046778661050a0c0453f8453019a19ac1e28a7b077619ec1828e81005e15a45028e131c520bfc6d1848f0926273c42684a7160616a42d38ebf0e6a017433c805f067a20141f583dd015e057c54f809080bf017c3aa8dbf1b56037c0d88175025a0762058cc1901620bb40ce82f281631e9402e80b10362076411840b194f6) (q (ReplayFast.packedGroup 6 0x12b40768035002a29fc53e8439068e026400e884d02e6260453987dd139a1b54397874d096a0094030805b05a629ec256822f0636099c3198405060a00bc1058723011211dc0b0889e806b25fc1338717089e00d2073c90512061e0a04ec8b700b629fc256801d04ce1c5c01ac317006902263978a7f14fa1f74094820d013a276413d80ab109a273436a80e70faa02242b940ab92be02b200ac01514fa29fc00e843914fa257453d8a7f034e1f9200ac099003a21340b98a730e5e005432280ab112d0056539801d013226043ee86d501da005437b897f0b121f12055c7ff11a61bc200aca7f1942005429a409d841a03d200ac01d12ba02643238a730fba273436a85b5034e21344c08e31005600546d1863510ca12fc483889a8133007404e8a7f14e6292c030872f01560b4c53d8a4f14fa10e4229834705ca0bac179821d0131004653e86fb0021039653985970e3902765388a7314fe02ac1698a7b149e29f421c83470022027206dc63101c900462c6807f0021027606d87c6806b29fc44083490d72187c0c7809d006a164c42040db94fa1cbc0558a7100b629fc2568a4f14e6273436a87dd003a1d340778c8b1122306c09186510cd229c42ba8cef1496293c53987dd004a30142fc8a7f1942036c58b80ab14fa00bc6d18dab0e720b4c6f986010cbe0c041c683c5003a3a5c53d8ef514923afc0948e310ff203c400e8a7314fe02ac1698a7114fa293c3ee802500561fe402d8c8b1122306c09186510cd215d46778c050bf2273436a874d01b61cbc25a802f1b4636ac39c8df30c02197c180838d078a3a5c2568a49025224cc07c878f0c06039c481874881f324cc677884d0aea29cc53f80ab05a637cc53d8ca114963bd45278ebf139a322c71887d510ba1ea40378e81059903c621b895f015a085c34c849f00de3a0416640ef88e2062c1758267062e063c09d8aa30125039e426898108721e3c07388a511460e7c1fa8a3315c6198a073c89f041a0fd42e8851b02de288c13540ad8e5e1b543ee875f151a288c28d40ab815a29fc5258061003a257453d8a7d015610e43e387ff0e5e00744ae8a7b109a26045278a73139a1b543ee80250b6a1d34015804903161b1411580d081c329cc2cb86ec81a3164c38987db070d02b6538801d12ba29ec6508a4b149e29fc53e84a7087202b425186fb031a141435d8077089902b600e895d1496293c53987dd1c6202b453e8a4f005d02b66d180150f8d02ae5278a7f14fa129c21c84a30df6063428286bb00ee1132041c02b070d00566f985691b6e322c44886011836048c328865f0cd2199c33a83c519de3a5c2ba8a7114f63bd475f8a73139a1b54012874d180a036c2fc804d1b560d746fd8e1514521a0c4f186850a1e218c242841100de00542ac84a91d020852037ca71102e306c66c838e802329f435a8011043101965388983006d018600e8a71130600dc29a805f829e00aa022c535153500de538864502fd00b674b8ef51d02012a00fccef0aea00da00eca7f003a29f421c401d94fa075c0178a7f14fa129c00e8a1f0e76007c02f80450daa1f744e6884d005a292c32286110476045a016caf30f921fb4097879314f6140c0168a7104ce14c404a814704420614014401d94fa011436a87dd03ae1cbc00e8a7b005e21344e6844906c5007653e81d7005e007453e81d7045a082c281833d00d61b9200ecdb703ae33641c4857514fa29fc3f28cef0cc21cbc02287dd0daa18f428d879302e21fb4263822d003e0eec74b8ef500be38c47408e071b46273400e81d7109a01144e68a7d045a08ac36a872f0c7a1f740b8851b0fda007c574833d005a29fc0308a7d03ae08b41058503067a01ac37240618a3e079c01582310b0e0c1429381b900c100766458891017a0f243338065025e19d46028df3078a049433d82e1139205747098e2913c6252c75f860f052615643db835d003a02546d58c19022901864b680fe803f075c00f802f14f9007e0eb8a6f00be053c31b804501a227342cc801f109a25ac077873703de08440568223034229f431e850880bf29fc02f82db03ae1c5c53e405f808a1f7436a806101da273402f80f914fa075c022805f015601841fb82050e2e2164070802b14fe0f8c19c87dd0daa03b425389cd143e0f7403780c7139a287c39d86d50b2e1eb428e877d15e6147c01e87d5038a24c444d406f8b6a139c3dd81170dee08a407886a703120e5c04180e704ce298403740f994f622d41cc406f80de1ac2073ca71130e115a070c061008a017c50f811301e2039a030c0610156093453f8a7d094e031c022805f03ae0fdc10280e1008a017c53f81d714fa129c0c98a1f0e7627344b5817681c303fc0dc848880c329fc0308045139a017c36a87dd03ae29ec4648399037a10fc0158859090222d2055c045139a017c50f873b0daa1f740eb8a6f0b3229f4055804503ae29fc53e8061083e017c37e8a7b067229bc4e6873b14960e7429783d70bbe20b440f863b0a8a1bc2055c1130a961c5c31785df05a2055c42c819b0ec205ec3a8406588e627343ee80e5109a25ac2ef85730bf5017e0eb8a7f14fa140420f404583ae29fc53e84a708b2011202ac9cf0911011653e8065005a29cc1268055008a292c53f84a700c2075c3ff82e9130e29ec447817501c210ac01580ab008a) (ReplayFast.packedGroup 6 0x1452004ca7d094e0054397801d08720114426800f005618dc3ef863112d6146400487d700aa168c46981270125003e007800714f60d0c1fb86e0801f001c1768341008a29cc3ee86d5139a012c003884d14f60d0c53e872f004a24ec00787c504ce07d423b874d011a1db2012c72f14e61f744e686d5109a007421c8007068626042538015001e099c0fa859308ee1df43b684d50a3e0e1c44d80e5106623bc01286f08097012c00382ed0681012e53e800714f60d0c13787bb14e6273436a87dd109a00744c0872f000e1d3400781f508ee1da40b88386808b001c1fc403582b200d201bca710c1626343898299070e00d63ab871a805b29ec5158a710ffe0074305898d0da2022c0da802b0cae196432d821f02fa0cd407d40298da6060c4d640258c1210f2011ca7314561f7439787ec803f04445424015800e14fc53e84390b86007453e8439000e252449c89410a7e1cbc00a811b00e2007c53e8439000e14fc00a84a7089a0bb41a0401f806e16ac01586570fbe047200aca7d003a001c4a0853f14e6273400f800714e6273400e89451272005451588290e220fe404288b2802b29f453d8014803f00dc015802f01b5006e37787da802b001c00e834314e6273436a87dd087225244a0853f0e5e003c3e387bf0b2611dc012874d09aa1fb404140119dea29ec74b8a7d009608b409e835c800f29fc0088007002a00745388ab914f625c453e84390fc9004653f801d0022257453d40118022005453e82b1109a00744c080070c8e07a402e8271058e0794253818d11b6005c37d807f0a0a10e41b58ab5011e2b0c15b832d088e08e4043889b11a6147c1ab80730da616f436d892b0f6609344b680fd035a0694243809b00ee086200ac007003a005400d8a710b8a29fc00e872f14e21ffc305801e803729fc53e801d12ba29ec42680070c8e0054008843900ae15540c58267008a0b143d9801b05ca0a3c4b68ad8803f29f41bb89090879005600e80070c8e2604426801f002a29fa00fca71006e19142e280c100ba00ac53e801f031e129411a82a4803f29c43ff860b0c8a1cbc09482a30f1228ec48188fb0f1a0f2c0c0875f104a172a00ac53514fe29f400884a7003a10e474b80070c8e30141a287a5194232a439886510cd2069c77a895d1be629ec42689810ad236dc2ba800b19de19843978e311d7e1ca47408da30cce19d41e2824d0aaa062c13388ab028216243d982e119b225b40ae8ce304da33dc3b3804b06ba36ac20585030052242403c812c802725ac2fd40078022293c00e80eb00260074032801114fe293c53e8453000e0b9421c83470089001e0098b17003a1b440034013949e017a003c26714fe004453e80170f7e008c00e895d14f61cbc5278e811496114c1828729094e004c14e8ebf14922c5c650853700fa007c0d481ad002a1f643c58007029a062c01a40158016323444886510cbe368c33486670ad236dc33a801d12ba37cc1e2857519de004453e884d027e3bd43d281291c62062c45580b301be03340ae8dab06ba005401682830d8a1a4c27e4035820e195c146401f803a29fc0088a7d002e129c29b807d1942002c0098c8d11220a74328865f1496293c3948da30cd2199c2b48db70cea25746f983c513021efc3978e81109a3afc5248b170f4a04a4477818f01261e3c288878b0f221e341c38c0505be1cf400f8a6d02ba00744ae857519de368c0088a7d109a04fc6468ef50f4a04a471888ab01be36ac1ae8015005a0a0c34c82be80471cbc53f84a7162e00740f28023003a2604527884d027e1ca452481290f1e14443c587910f1a0aac01583870f32054c106858110e9008e049818f027223bc36840159d2e38c46db835d12ba36fc3a28a7b1be6012c33e8dfb0f4e1a643f984fd139238545148a8d01ee278c4af85fb0a1e3014431806f0bfa1212009c9cd002229fc5258a4f14fa10e42538729060a114c42681b10e5e004c38286f90dee1ee42738a7b002a0634282847b00461f9a00aca4f060a06c40db81b914fe213439484a7139a292458b8129003a0184477818f01261444155887710ea207c4b6821b0aca0dec4bb40138022293c53e8305036229fc2538845002229fc5278a7d060a06c421c884d094e1b543ee801d00c223bc0c7803514fe129c0088a4f060a06c403088ef031e10e44268729139a2924094801d0e12004c4e68a7f149e004442687290e12139c53d84a7060a06c403088ef031e06dc0dc87dd14922c5c094801d04de06bc0ec801b00ba03a44c080890b760054499887507fa147c1cf89a1134e28cc02d88fd04f1005645787e9086e15944af837b015a222c3638014811326043ee8a49162e04a44bf85b7115e10dc2b2895f06f602b444585730029004e04982670a221e2c155801300561e6443a820d015500d656280b50056165c3df809304ce1e3c3c6801313020e1a011c0770045005610687250ea500465398a7f002a0b4c53d80350022018202dca33142500d601a8a73003a02643ee86d501da1bdc4bf89810b121f1201aca7f14e61f740128035005614d201aca7f0a6a026400e884d130229cc3ee89cd0daa1d3400a8a7f00c2016c3978a7d08720b4c53d809d04de200401a8831007a113c42980e6806b005453f8a7d08720074426898114e61f7436a8099116e018402d82d314f6)))) (q (q (ReplayFast.packedGroup 6 0x7dc4da8e81041608241ea8e310776346c1018cd900de02f433487af005e368c3728db714da15d4677804906021b9c2b48aad1be6057433e89c909e200ac4268ebf0e6a140c74b800514ca020c2688ca10eca042c23685ad008200246fd892913c6215434a803b05f600d43118eb71d3e3a244d486150bfa166c39683a7180a1fac038408394f60cf4002800715a629f4104820b14fe1b944c38439109a080c39a85030496186c1b4826900fe1194235882b021e0f3c1c188e706f61e3c23a407f925e063c0f1835700fe088a001c6d514fe2b4c53e8305139e26bc41681f7136a29ec19e80050412082c3728987087200bc42687350a0609643b680030376147c4b6842680ff169c3b5407792c622fc113406f912219bc64584bb1831011e023800e80630e9c018406d80de0492001ca7b14fa09644ed8a3106f6000c2d3838306ca11bc0c284b900da0e5a018ccd9040633bc0248d1b1b46100c2b48db70cea0f1433e8ad30f6e00c427185ad0e5a00242cd8dfb0bfa24a430a807680fb1e3c144405994fe14d4104820b0c66111402c40798a721fd200ac01511cd01ce3fe88071519018e1508296808f007c2d640438416082453f853500860cc45348047088a25bc0e7806280cb080c51c405f800e12ec60c866f0f4a3284271405d946628ec1ac4033874e00ca028c4f50e2900de01b80648017002c7078857082d0016002853514fd01362b689cd086a1f52007c2071b56028c6df89c90eaa1a2c058805e800b001c53880b904ce001425d8a7314fa01345108a7f0eb20da4399820b04b215e43be800f033a116a026ca7d000e29c413380b914fe0d543ac843906d2082c128804d099e01e41a8805115cd01360038a7104ce02e453f836904b21d64105873514fa001425d8a730232136c2bc877d001e0674182403d8ad21d0a002c00714e2099c05c8a7f06aa14d43ac820b009a13743198a7f14fa129c0038a71017214d43ac804d09ba134c26f826704161cd41b4825106aa29ec25d8a730a3a1e4c0028819028e01e404a822110420614159815f132500160038a7104ce02e453f836904b2013425d8a730a6a1d6439a854706f614743c686d50e0e129c26584dd09be082c4c0845b001e11344e788590a3e12ac2cb803d070e001402e813b021a09fa026cdf3000e29fc29a8a7101721d64105826706aa29f4372802f183612ec64581230b5a19bc328849d05c201342538439089a216418289cf1d7e3a5c15e838d078a0f7c2ba8a7b19de1cd41b4825104b2092c66c8a73102e346c1dd8147067a140c12b863d00e619f4740877d00fa01c4602847880fb29ec1dd8df30b3636b41678dfb12520bfc345803b05f600d43118eb510aa278c54a8e310c2a0fdc37082d70bf901ce538851700e61d9a03cc423095d01de17f8a9503bd01ce20980b680e31e1c2bb835680df20fc271406180760182032c03505f5007e091883f003d018603082fa80bf00ec4f1805f05f50186311803480bf1d1c01a405b9c4a0c1a02bc4311d4901564a5868c80971804330404987121982022c6010cbd00ee77a8624806f3bd431c40359dea150a005c31304e6224465482df0576338c2b587af14da28147098e2913c6252c7518cf714be36ac6df87551bf6383c71288631d123a7c75b855f0e56002c32f86670dce0f1433d89c90d2a15fc01a835b1e5100d6327830b006a3af42a04035806a283c06a8a5914221ddc3d581d30ef617a418a855b1d8200dc76f85511da500de13a8eea806b00d477b854f1e0900d65418f0f05e23c941f98f18805b1fec53f402b867a1392013c4c314f50096292811e8047213c53f4007800e29fa00fc2f50e61006e3878808802b0f3c23540099b46025a003c0070a66002453e8438801300240038a7d004e107a007c4a70076158422c4009800e14cc53e8009000e0b9c2294009803a0054004801b14e226343ff860b14561cbc0038a7d094e10e40078829026601540e081350056118401a801f14e21ffc397801d0da6060c4d6401f870e00dc34d81e30a2628ec519818f030e0adc44d81fd073e148c2e4400f803a002400d8a71131a1ffc3058a2b14e6003c3ee86d5005a18a40158461139a038400f802314561cbc3f6402383820e1a00dc01d0012006c01189150bd6258c2f9402394fa001c011801d0e5e0024515882900361d6c038802b004a1f8402288a30fb20d5c36989ad030620041af404584b229f409981c101761c6c43d80490d5216140808305029229f40e084a7015e10e42478493032e13d4498876a804b0024515872f004a0024515872f0fd900962bc8007001229f4011882902660704038835712c621ea011c0090036009453989cd1456007445f86f3004604ba012c3f9000d006e426800914fa006c00e8007105204cc03883f714561cbc45f896306c61c4439f822506ad006e0048a730fba001c4e6882914561cbc1fc834f0209002653e80070e8200245388a7d000e29ec21c800f026607040388645000e0d0c00e8a71131a1ffc39786d1011619dc01586910cb21f7c00d8750801f10e400e8a71131a1ffc30584a70e5e001c53987dd0daa113442c82ef05b60bb44e6800f0c5200ac23080e105e60342007ca73139a1b543ee80070686007453887ff0e5e1b4433b802b0d22196432b865b05e6152c0f7887508ee) (q (ReplayFast.packedGroup 6 0x11e6f980071a3601bc0018c8d14e612ec60c81230ca2093423486690f5e1a2453d8a7d0a0633646718a79071a0f141dd8a7f067a01ac217820b033e368c029867d1b563a042ba8cef1d2e1e941378795194238c450c89c90e5a166c4b08dfb1252278c42a869500b201067188e9714f60eec6f985fd0c2a26a47448e9f1d6e00dc75f86228077261c31584d8806b1a5430c4031901a2cfc0ba4003806200d451088c9000629f40038a7f0a6a129c21c8459060a1c5c4e788590e66258c0a183d30f821a1c3e7812e806b000c53e8a7f0a6a10e438b842f06a600d419185a4806b29f453f84a70872001c29a84591b46346c037806519de15d40258403000625cc1338c190062258c3108e31045a37c438b8859060a273c281832b085e1e0475f8e971b6e05b42b481430cea0f4c3e083c51916336409180bd0f46338c3d78a7910521bcc0268e8110ba1ba400783a1097100c653e8031087229fa018ca7d006a12c40188859007629fa018c031006a16843998a7d0a060aa40c784b10ac6001c31e8a7b067a000c0028a7f0a6a14b41f189cd12e613c4137826904b6078c02089870041010636a89af002a2bc201dc535089900564168014806b00c453e80070c7a29ec19e80030a0600144c38a7f0a6a129c296830508b2114c4b984f110b209bc134825b0e6600d4018800714fe019439980030a6a25cc12d826904de29f42298859060a273c53d833d0a0614b42788005130e18f436a89fd13e207dc0a58af10e261c34416801500fd00d601a8a0313ee008441180c705da01e411f851d04a6147c1bd803b014a027c08782630706018c24c403b94fa24bc3b5843d0b52181435140358062001c53f8733000614d44b9825b04d229f42298859060a273c53d833d0a0614b427784f1000a261c31e86d503ee052c578882d00761194235810f10560f3c1c188e706f600d201dc0070a6a25cc137806514fa129c281800500fe007c3be823e806b1e3c55f403194f60cf40018a7d0a06138429a8a7e803f29f43b2845d03121342001ca7d0a060014003873515a608241058a7f005e0c141ea884d139e261c00f800312c62324510899b0286255c4ac87cf13e204bc3c6877d0482063c36d81870c860adc040400394f6001c5698a7d003e09f426584df000a08241058a7f130e0c144e78439109a0f5425382030e6a1b5431e8021029626d4001882d0f4224441dc80330c3600c4386878d0f3a26ec4f889f907ce257c2ec403194f6007c26584df000e2b4c1048a7d000a082c53f83d50872213437289870042052c4168911076e0ee431e80030f421b5418289cf03ee26d425382030e6a140c30d808300fe1004018403394fa140c002864909a21d9410089bd1382239c0c78075107601cc4f889f9078d00c603888e68043280c4fe8999132e190c4a7401f800e2b4c53e8209041629fc3728305005e10e4426801f02da346c1018cd900de02f433487af1b4636dc536857519de012418086e70ad22ab41ea8e31139e3afc39a8e97000a1b544e984e706c618f44148c05114a147c45184490f9e1c2c097885d191604942d68e81135a003c0cc860b00ba1e0a00fc0071a36080c66c806f017a19a43d78ad314fa00bc6d18209041629fc3728db714da15d4677804906021b9c2b48aad07aa38c418289cf0872213475f8e9714f637cc1dd83ab02ba3a0426d867d0daa272402080470f42306400f87a70d1600ec17d80350c463ad442a89e3125237ec00485ad0246017c645401f800e2b4c53f8e971d7e29f4017820904161b9421c884d060a273c1ea8e311be629ec1dd8d1b0406336403780bd0cd21ebc0ae8e810756136c36a8da31b6e29b42ba8cef00920c043738569155a19f44e48041008e1e8460c84a70a06001400f84d119420acc08588210b5a0b740048dfb1252278c42a869500760bec01a86231d6a3adc75685591d3e2684744852f13523014019401f800e2b4c53f8e971d7e29f4017820904161b9421c884d060a273c1ea8e311be629ec1dd8d1b0406336403780bd0cd21ebc0ae8e810756136c36a8da31b6e29b42ba8cef00920c043738569155a19f44e48041008e1e8460c84f1005600144c384a70e6a140c125861b06d209a401080a502ca1c8441580710026301400f85ad001237ec49489e310aa1a5401d82fb006a188c75a81bf0f6d00860038a7f1d2e3afc5698a7d005e082410586e50872213418289cf07aa38c46f98a7b0776346c1018cd900de02f433487af02ba3a041d584db0daa368c6db8a6d0aea33bc02483010dce15a4556867d1392010402380050c361e8460c898708a61cd42818765097224bc03f82f3055a061408888150042058c650801312da30144608030806700cc30a407184721e3c0b481e30a1211d409c818f06f607b437a404795a61cd412c824d0efa05c40388c8b180a04942d680091bf624a44f188550d2a00ec17d80350c46065475a4041800e29f453d86d514fe10e41d584db1d02346c1018cd900de02f433487af15a600bc6d1820904161b946db8a6d0aea33bc02483010dce15a455683d51c620c144e78ebf0e6a140c74b8005136a07dc00187a1183201043c687a7100627140cc8c050eca12e426882ad0c3615f404980468083001c5698a7f14fa29ec21c83ab09b6000c3d08c190daa0c144e789af105a) (ReplayFast.packedGroup 6 0x133400d401794ee005c008802f14dd005e5378003002e29dc008853b13ce29d4014c9ef04b200c453e401794ee000c00889ff14de29c42038a7f13e227f450089e70a7600a400b896b0c56124438186cd044607dc53e84390321005e537801114e210ac537896b14de29dc53880170c561c0a00bca6f14ee000c29d801113ce28044f88a7114fe00a44fe89ff002e163c05440178446101c00b8033098a29f2019c6e304361b3432081cd14fa10e42e040298e2609bc2a940178d96088c41281fa802329bc53b80030a7629fc53e8439085e08b4062400394ee29bc014801112d621341ca8003003a29d2001ca7d002221340148a6f12d629dc0198011005229bc53f8535085629c44268a75002e000c13388eb047a232445d87e314f500ce539859907da29fc53a853504fa10ac5388267048608f439988bb12f626143af851c8063213409f87330aee004a008ca6f005229dc0088a7501c6007200dca6f0c5a25ac107801a802300a453b8a6f002200be399869e802329f429c834b14fe10e428184ed09b629d418289cf038229dc32e8a6f00521ccc0088012800b3a241848057000900462bb8259050e0044122402994de00a4017864714ee007453a402f805e14cc53f402f805e29fc53b8a6f0eb60d0c2178a7c805f29dc014801d14e900a6537802912d621341e68a7114ea099c53f85350eb208f406780cb058a0fa44f0402b9c0e0eec3e5402994fe14e41a5842f14f9009e30a8496804b0eec4944021877619f200fca7b1192009a00dca6f109a0fac241801280330f941ed859e802b216438b401184de2aaa006c40f0019003e05e8044801b0fc41f7400b9d12015c74b8010800f20a44e68ab6800b3a5c01a400383c2099c0274001800229fc21c8a7c8003000429a8a7e80032134003800314e6093423480010e66002c51088c9001a29fc0028a7d0a060c1422984a7139e1a3c414896302aa1cfc4cd85d910b6006c44189f1047217fc3c786f503921e12000c00314e629f40008059068e0082000c00b000e000c5398a7f14fa258c0008209003e0f4a000c007000600342b48d1b00de323453984bb1832048c12684690d12194433487af1b461b9c6db8a6d155a001453f8a7d08a61a3c4c3800b12c620a45158e311d020c144e78e971d7e00044668351067a0d840fc80c900ce1fdc3d386d304de239439a80df0306003a000c007000600342b48d1b00de323453984bb1832048c12684690d12194433487af1b461b9c6db8a6d155a002c53e8305139e29fc229868f06c6228c45288a1000a261c4b1882902aa178c5158e311d02123c24985031d2e3afc27081190e6a037c004803d002a19240f884d10762003c00087f310ba15e400c821300e50056005882914563a04003800314e6093423484bb000a092c568861b04d200541e080691be237ec49489e310aa00447078e07005201da010c3230649007e3c08142801b29fc0068a72803301f40b586cd014100564c3862b1501004633e89a913923a2434a8e9f1d6e0182006c0430e9625cc0e584588017002c29a8a7e801729f4005885908a5002e53e8503000e000c5398011007629fc0058323056a0aa435e8773031e000c5398007056a093423487330a0629ec19e84bb000a287c09f800d00060164539400d92e60f4c3fb826f0c920b941b781e3014e10fc0ee400b9b6e001c68d800314e609342348c8d097630640918a7b14fa004401d8a7f19b2338c53c84a7004a1ccc281833d1be600142b4802f1b4600246fd800b000e29ec53e800314e6004401d8a7f094e093423487330a060cf425d80050412132c4c3800d018e1924268860700620acc00c877f10420884359803f143e00840e185ef00661902006c007000629cc5688269049629f4008803b14fe0824002820b130e29ec26584a7004a140c19e824d143e04fc1828453005a123c215802109ae20b403d89d10f6a216c17985ef0072070c08381c7072e010437a400b92e601e41e982490a5a09bc1348e310856030c05f8649003e3a0426d8987180a04fc010800d04de1ccc2ba8cef14fa140c74b8a7b077637cc003800314e612ec60c87a5191a001468d8201031e0dbc0f18ca11c0e00ac005400d843200342f789d10c8201f400a404182b611aa017c02f14f900ee26e844308821fda015c005186230bc35281dc8023000c5398a7d14f60cf453f842f00b2011c53e800714f6000c5398a7f067a140c035842f0416067c09f87350872129c1268469097600144c38011067a001c53e850300d6000c539824d08d212ec0028109047204442ff81e30076063c100808f0bea13443598039020e04e40d1401180223aac75687a710ba1edc4e1801306ae169c1dc80870b0e0adc0c3881b031e155c3c487570c92048402440119be6001c68d806f0006323453984bb1832048c328824d08d219a43d7868914f629f42818cd919c629e41c683c507760cf4035842f0416067c6d180530cfa3a040048dfb12520bfc2ba8cef1d2e1e943458011018e38c465089e314322154396859b008100466f980071a3601bc0018c8d14e612ec60c81230ca2093423486690f5e1a2453d8a7d0a0633646718a79071a0f1419e806b085e082c0cf8da300a63a0421c802b04962b441348011094e14041fb8ab3081a1322008ce311d7e0042024c10310e9))) (q (ReplayFast.packedGroup 5 0x1400585fd002e166a005ca7f1d7e002c7188a7d06861a9c069843900461134006825d091e124c028843a802f300c00b400b804a278c30a8027001500160018ebf0412082c569800514ea38c41ea8a7c8023001c00d800309ba29dc1018a6f15a61cd4008884d0025004650f855d146e179c3c7801509aa174c12c826f0d9a0da431680110032034c46a87e8803329c44c6869108cd004e4b58981002604dc07940158bce221a002c01b1a3629dc001820318060d1466c80bd0cd21ebc0ae800714de1d6c01289e30ad236dc6d1800f080619d45368aad00423a044e4857519de2b4c5388c1910d629d465080dd0f4a0c340138004800f368c00d8db71a3629dc001820318060d1466c80bd0cd21ebc5368019191604942d680091b5602c42b4800f080619d455680a314de29cc3f5801f1c0e15d46778ad30e6a3a0400382ff194229ec6f982df067a0eec6fd8e0f005600543d487ed0f4e1cb426d80550b3617f4309805b1d12015c75a803714fa188c08c8ebc802b29bc00c8a730036001c6d18db71a3629dc001820318060d1466c80bd0cd21ebc5368c8b024a16b40048dab14ea15a400784030cea2ab4048801f002a29f200cc00314ee1cd453780190a9a29bc00c800314ee2b4c39a802f005a29d2017ca7d14ea21344148007145617b44ba8a7f060a04fc0e88031082a168c11c85770ba609642f786cd0386173414086b3153214c4538402d800608241058ad307aa29f200cc019000629ec19e8a7f003e2b4c39a8a6f1006136c08c8a7c803329d400d85691b6e346c6d18c03068a000c66c800f080619d453b8203017a19a43d78a6d155a37cc0ae801f14de29f400acebf14fe08241058ad30e6a0f5421c813f002a38c431e896b006200642d185e7001211d406f401794ea328400b401f94ee000c00f8735006629ba00fca7f14ee29bc01a85ed000600b453e84df09a600bc00f4035800600b453e84df09a629dc537802f14f500b653e80030412082c5378a71085600b453a402f94ea099c4268ae508b608e44e7802f002500ce53987eb0b3221344b58a1f139a1b542848707073500c64268012805317b451582cb02a1006e00d8a7e803329ec00c8df31bf600ac7038e0f0776295c740800a8037000c104820b0b4a2b4c2388a7c8033381c1dd875c802f1e9429e40118032086a001ca7d14de29dc00b875b000614ec0088a4b14fe10e41164017802229dc00e8a748023000c53b8011002e27f450089e714de1b4c32081ab0ec62c142e9401794de29dc00880030a76279c00b842b14e200a453a401794ee000c00b8a7f0a7609945388a7510d21f4c12c80d901ae) (q (ReplayFast.packedGroup 3 0x82c569873514de29f41ea8e811c621a7c74b80050f4e368c00d8db71a3629dc001820318060d1466c80bd0cd21ebc5368a75194201b42d680091b5602440038a6f0eb61cd42a68df31bf600942b4800f080619d4556802113c60c44345880309b629f456988551d6a00dc3118ebd08720eaa002c007000629dc39a8a6f000a21340054005909a37cc002801b000629fc0038a6f15a6004c21c8a7c801725d409b8028800b004400d85691b6e346c6d18c03068a000c66c800f080619d453b8203017a19a43d78a6d155a001c537875b02ba3a042ba8cef0412082c569873501ee005423e87eb14e6323406f80091bf6) (ReplayFast.packedGroup 2 0x53b800314ea0002001ca7f14ea29f425380030872116453f85348007001c5378a770eb629fc003800514de000c52785330c8d000e53b800314fa29bc00287df00121cd400a833d00161fb426d8118801729d453e8a6f027e00c2004ca6f000e038c002400794ee001400e8a74800b29d400280030412))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4600800a000008040000000000000080010008000000810040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4600800a000008040000000000000080010008000000810040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4600800a000008040000000000000080010008000000810040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 59, 87, 100, 115, 174, 183, 205, 207, 219, 229, 230, 234] 0x4600800a000008040000000000000080010008000000810040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
