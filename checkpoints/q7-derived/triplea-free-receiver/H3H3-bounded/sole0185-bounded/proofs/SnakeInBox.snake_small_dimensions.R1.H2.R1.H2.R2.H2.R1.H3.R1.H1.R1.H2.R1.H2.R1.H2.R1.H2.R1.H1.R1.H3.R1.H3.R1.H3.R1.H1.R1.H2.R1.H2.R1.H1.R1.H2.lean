import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c619431823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13a25442815) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1b23244c859)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x107145) (leaf 0x6a0940a805)) (.fork (leaf 0x1d22c454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x1de1fc3786b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1422744c821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d2394648a9)) (.fork (leaf 0x14e25c47887) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x2023e4708d9)) (.fork (leaf 0x1762dc59893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1ca32462885)) (.fork (leaf 0xda1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d638c51863)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xa213424845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f4788c1)) (.fork (leaf 0x15229442825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1fa3b46686d)) (.fork (leaf 0x15a2744680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb956b2d4)) (.fork (leaf 0x16e2cc53837) (leaf 0x18ff182b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfa1d43685d) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x16e25c1b817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13623c4688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11a884)) (.fork (leaf 0x1ea2d452895) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1d2344648c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1de39c718c7)) (.fork (leaf 0x14624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15229444885)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1f23846c8d7)) (.fork (leaf 0x106a0b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x73)) (.fork (leaf 0x1ce2a453887) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1a62cc49883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbe57523a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc5b83f)) (.fork (leaf 0xea19431825) (leaf 0x120810))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1ae2644b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1c237c6d85f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x105147) (leaf 0x15e23c1780f)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc28831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1c230450891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1111e9)) (.fork (leaf 0x1922a444885) (leaf 0x132834))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb0559232)) (.fork (leaf 0x10d1b3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1c43686b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1a626c4a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbbd702de)) (.fork (leaf 0x1ee2dc53837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 0 1 (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230450841)) (.fork (leaf 0xf21c434849) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc74879)) (.fork (leaf 0x1422644a819) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15229c14827)) (.fork (leaf 0x1131ab) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c234464891)) (.fork (leaf 0xfa1e43a835) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a29451885) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a24446885) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb6d662ca)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023f47a87d)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1c236450899)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1f21e43a869) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d22c4548a7) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x16a2744c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11e88c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5d83f)) (.fork (leaf 0xea1b432863) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x10e1f5)) (.fork (leaf 0x13225c49817) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11e22c0780b)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc36831) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c22844e821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23a4648a9)) (.fork (leaf 0x15224444885) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x16e2cc49833) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3182b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d2394718a5)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf21a42c849)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1e43b867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10613f) (leaf 0x42004)) (.fork (leaf 0x1ca2b452885) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1622844888f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11c888)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1822fc50841)) (.fork (leaf 0xf21c434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13225c44819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x820f41081d)) (.fork (leaf 0x1d62b45582b) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e2384688cf)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1962ac4788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb4d622c2)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1422744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18a25446885) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x19a31446885)) (.fork (leaf 0x1e2304588ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1f21e43b875) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc76871)) (.fork (leaf 0x13a25449885) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc057923a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1322540c815)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e21c436831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1c629451883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1922a44c889) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x180efa2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x19231c43847)) (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x11519b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14621c42883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ca38c32863)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x18210418821) (leaf 0xc3)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x19a32462885)) (.fork (leaf 0x1d21c434849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d46c879)) (.fork (leaf 0x14226444819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfa1d41e835)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1121d1)) (.fork (leaf 0xf21d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x15a2a452825) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a27446885) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb7d68236)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1c43782f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14e23c44887) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1762d459893) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1f23846c859)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3205404805)) (.fork (leaf 0x1d22a453829) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13225442815) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10615f) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1a432863) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xb21240c809)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1a2334658c5)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1c23045089d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f23c4748a9)) (.fork (leaf 0x15226444887) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023e4788e9)) (.fork (leaf 0x16e2cc51893) (leaf 0x179eec2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x19a31442845)) (.fork (leaf 0xf61bc35863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x19231c24847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1b634c49853)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1422444788d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xba56d2d8)) (.fork (leaf 0x17e2dc53897) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21a433849) (leaf 0xccd92242))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x116a2b)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb4561234)) (.fork (leaf 0x1ea2d452835) (leaf 0x1847012aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1d2364688c9)) (.fork (leaf 0x10a16d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1422744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c718c7)) (.fork (leaf 0x11a22442805) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13a25446885)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc3a869) (leaf 0x12a824))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x7c078)) (.fork (leaf 0x1ce2a453827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x13225449885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10915d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 60 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [68, 70, 2] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc958b240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e25c49817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0xb214424847) (leaf 0x3205c0a813)) (.fork (leaf 0x1762bc568ab) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b434831) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x1c629c528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15226448889) (leaf 0x108609264))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb155b2b4)) (.fork (leaf 0x1161b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43584d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23643c859)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1ee1e43b837) (leaf 0x129822))) (.fork (.fork (leaf 0x820f418821) (leaf 0x60040)) (.fork (leaf 0x15229c51827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbc5712e0)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21e438869) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4748d9)) (.fork (leaf 0x13225444819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e234464851)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2a452885) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215424819) (leaf 0x11b886)) (.fork (leaf 0x17e2dc598a7) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1c437867) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c648a9)) (.fork (leaf 0x3105209411822042882) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622b4548a5)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1c236464859)) (.fork (leaf 0x1f21e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1201c02803)) (.fork (leaf 0x1d22a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3e47a875)) (.fork (leaf 0x16a2644a885) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xc257d23c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 5 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda19431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12223c0880f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc34831) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c230450899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23a454869)) (.fork (leaf 0x19226444885) (leaf 0x107607262))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x119802)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x19e32463847)) (.fork (leaf 0xf61ac3182b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1b62744d81b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da394718c5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe21b42884d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1e43b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d452885) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a22c44888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbb56f238)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1822c450841)) (.fork (leaf 0xe21a432829) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1422644a889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846f8a1)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfa1741e81d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2384688cd)) (.fork (leaf 0xfa1e43a865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x15229451885) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2744688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xb5d642c6)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1de1c43786b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3105209411821441004) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3345688d)) (.fork (leaf 0x1e2304588a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1f21e43b859) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16a25449885) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc157b2f4)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [14, 30, 46, 62] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6785f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1de3446788f)) (.fork (leaf 0x1e21c434831) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19226444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb355f2bc)) (.fork (leaf 0x16a2cc4a835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1d2344648c7)) (.fork (leaf 0x1da1f43886d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1422744d88d) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c718a7)) (.fork (leaf 0x14621441803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1d638c35863)) (.fork (leaf 0x1622bc568a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b435863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e46c879)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x820fc1e83b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635469853)) (.fork (leaf 0xfa1d432835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2344280d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb85692d0)) (.fork (leaf 0x16e2cc53897) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x19a32c4584b)) (.fork (leaf 0x1de1c43784f) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12e23c43883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1a2334648c5)) (.fork (leaf 0x16a2cc51893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11221404805)) (.fork (leaf 0x15229444829) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23d45a875)) (.fork (leaf 0x16a2744a885) (leaf 0x1378be))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc3d802fe)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e21c07807)) (.fork (leaf 0x1d22c454829) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1131cb)) (.fork (leaf 0x1de1fc37867) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c22844e891) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x15222443885) (leaf 0x105603404))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc708df)) (.fork (leaf 0x1762dc59833) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x19231442845)) (.fork (leaf 0xda1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1ae34c49853)) (.fork (leaf 0xea1942a835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023f4708c1)) (.fork (leaf 0x16a2b452885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b45686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xb9d6c2d6)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21c434867) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x13225c4a819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x14226410819)) (.fork (leaf 0x1762b45582b) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1d638c658ab)) (.fork (leaf 0x15623c4688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb3d60234)) (.fork (leaf 0x16a2944a835) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1a232462889)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10ea1b)) (.fork (leaf 0x13a26c4681d) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c718a7)) (.fork (leaf 0x12a23444885) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x19231444885)) (.fork (leaf 0x1622b454891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1c23646b899)) (.fork (leaf 0x10c177) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf3)) (.fork (leaf 0x15229c43827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x114621440))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xbed7623a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe3045f8af)) (.fork (leaf 0xca18c22825) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16e25c49887) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212423845) (leaf 0x19e23c2780f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e21c437831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1c230450821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15222442809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea15429845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1141b3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ae32463847)) (.fork (leaf 0xe21b43584d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x17626c4581b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b634c2d853)) (.fork (leaf 0x17e2bc5588f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x5d03a)) (.fork (leaf 0x15229c51887) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1a625449883) (leaf 0x13583a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbc571238)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21c434829) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1b22644a889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x202384688a1)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe21a418829)) (.fork (leaf 0x1622b45588d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1c234464851)) (.fork (leaf 0x1ea1f43c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b806)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023f47687d)) (.fork (leaf 0x17e2844f88f) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x202384608a1)) (.fork (leaf 0x16e2d459893) (leaf 0x1736df5bc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c236464899)) (.fork (leaf 0x1f21e43a859) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1622a453829) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a2644a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xc1d7c23c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda19431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1141f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xba1340e80d)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e21c43786d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1c22844c891) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1f23a464869)) (.fork (leaf 0x15226444885) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1762cc51893) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1762744d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x19a32c2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1e43b857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4c018)) (.fork (leaf 0x15a29442825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a22844888f) (leaf 0x110619268))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbad6e238)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 3 1 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x2023045f841)) (.fork (leaf 0xe21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1b22644b819) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c237c688a1)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1762ac5182b) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1c2344668c9)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a23445885) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb55632c4)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x13a2544681d) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3105209411822042804) (leaf 0x130830))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1d232454889)) (.fork (leaf 0x1822c456831) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21dc34859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15229c52889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc74871)) (.fork (leaf 0x16a2744a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xde19c31847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e25c43817) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19216424845) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a428831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62ac538a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ea2d459895) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1c43684d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c718c7)) (.fork (leaf 0x14622c42883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ce38c33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x64048)) (.fork (leaf 0x16e2a453887) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x19a32462845)) (.fork (leaf 0xf21a424829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023e474879)) (.fork (leaf 0x1b22844c819) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1da2b45588d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x16a2a452885) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b446885) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xb8569236)) (.fork (leaf 0x17e2dc59837) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1c23045089f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18e23c44887) (leaf 0x131832))) (.fork (.fork (leaf 0x107151) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1762d459833) (leaf 0x1766e52a2))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1c23644c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x9211404805)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x10815f) (leaf 0xc3d8023c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xd219431825) (leaf 0xc6585308))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x16e2644b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1322240c809)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc36851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1822844e821) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1922a444887) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023f47c8f5)) (.fork (leaf 0x16e2cc51833) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca35462885)) (.fork (leaf 0xde1ac3184b) (leaf 0x123816))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d2394718c5)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe21a428849)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x108175) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023e4708c1)) (.fork (leaf 0x16a2b452825) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1a22444788d) (leaf 0x10f617268))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11c808)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a02402803) (leaf 0x1822fc588a1)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x112a23)) (.fork (leaf 0x1422644b819) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2ac4582b) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15626c4788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb45612c0)) (.fork (leaf 0x1ea2d44a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1422744a81d) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18a25444885) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x15a29446885)) (.fork (leaf 0x1622b454831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc3a859) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7f07e)) (.fork (leaf 0x16e29c51827) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x114a27)) (.fork (leaf 0x16a2644a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbfd7823a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 66] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fe3045f83f)) (.fork (leaf 0xee1a433863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1a624c29813)) (.fork (leaf 0x15e2b45582b) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b428831) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1922a448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ce32463847)) (.fork (leaf 0xfa1c436865) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc33857) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x43)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a626c4b893) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a424829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d474879)) (.fork (leaf 0x1b22844c889) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xf21d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023fc788e1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a27446885) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7567236)) (.fork (leaf 0x17e2dc59897) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1c43784f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c22844f89d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1f23c4748e5)) (.fork (leaf 0x12e23c44887) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23846c899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x10a20c02803)) (.fork (leaf 0x15229c44829) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2644a885) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea19431845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16e2644b817) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1fe3846f8db)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x13e23c0f80f)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15369f53c))))) (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1a23344684d)) (.fork (leaf 0x1e21c437869) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1822844c821) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x13222442809) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x119882)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x17d6f32a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17627c4d81b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394718a5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1622bc5388f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x5a034)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a625c4a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xbbd70238)) (.fork (leaf 0x1ee2dc53897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 3 3 (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x20230458841)) (.fork (leaf 0xd219424829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1b22844c895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1c2364688a1)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1c628c31823)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1e2384688c9)) (.fork (leaf 0xfa1e43a855) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb65652c8)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x188709610)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1c437867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227c4d88f) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1422744c895)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d434859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x13a2644a885) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11e80c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c31847) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1422644b895) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13225c0c817)) (.fork (leaf 0x1762b45588b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e21c428831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11a804)) (.fork (leaf 0x1ea2d459835) (leaf 0x181efc5f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1a232463889)) (.fork (leaf 0x1da1c43684d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14621c41803) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf21d434865)) (.fork (leaf 0x1822c4578ad) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1c23646b8c9)) (.fork (leaf 0x105177) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x70060)) (.fork (leaf 0x16e2a453827) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a62cc4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11d88a)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [67, 81, 1] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1aa32462885)) (.fork (leaf 0xf61b435863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1da2b45288d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1aa34c49853)) (.fork (leaf 0xfa1d42a835) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023f4788e1)) (.fork (leaf 0x1ca2a452885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1b632c4584b)) (.fork (leaf 0x1de1c43782f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c22844e899) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14e23c43883) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1f236464859)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x9a11406805)) (.fork (leaf 0x1d22a452829) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a885) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc458123c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4de5f88137826e05ce32e8acc802b05bc00ac015197905be657816f824a32c200ac01502df05b40b7c01f02df32ac0b7ccad02df32540b7cc9702df05bc0b9cc3b02e7316c0b9c09102e732340b8cc7b02e32c9c63e4091812231ca0b7cc9702df32540b7cc3102df2c74619401f82da007e00f8c4082db05b40b7c003185505b60b6816f8246306a0b6c16b02db05b46054015827600520b5c13b02d705bc5fc413b827605ae0908be4827705ac09dc1190277058409dcbcf02772f4409dcbc702772f2409dcbb902772e9409dcb9f02772bf45d04015802a04ee0b7813b82da04ee00f813b800604ee091813b992604ee048813b98e604ee648813b98fa04ee63d813b97f204ee605813b983604ee615813b988204ee62d813b987604ee61e813b986204ee619813b985204ee60c813b981204ee5fb813b97de04ee5f8813b827605c63308acc8123007c048c16b01230484048c16f012305b4048c1230123000c048c029012302440b8c16502e330fc0b8cbcf02e331640b8cbe502e331d40b8cbf902e331540b8cc0b02e330ec0b8cc1b1855007e00f8171800630b200fc01f02e3048c60e401f82da007e00f8c0c82db05bc0b6c16d17f905be0b7817182422f9a0b7c16b02df05bc5ea416b823205ae0b58bba82332ecc08cc119176905960b28c60802b00540b8c00302e3048c0b8c01f02e305b40b8c12102e305bc0b8cc7702e331e40b8cc6102e300a40b8cc5902e302440b8cc3f02e330b40b8cc1d02e330340b8cbfd02e32f9c0b8cbd302cb2f1c0b2cb071791024663080919862024658c8c3280533184014cc4700532c7c6244015805200560b68015803e0056001801582460056090801582d6005662e801598be0056623801598920056048801597ce00565fe8015981a005660e8015985a005661f80159882005661980159856005660d8015981600565fc801597ca005600a8165977605965e781659792188200acbb3002b00545da409182de02460b5809197a602465ea8091979202465dd809181222ed2014c1650053000c014c1230053007c014c16d00530484014c16f005305ac014c1610053310c014cc45005330c4014cc2d00533074014cc0d00532fec014cbfd00532fbc014cbe700532f4c014cbd500532f1c014cbbd005300a40b8cb9f174905b6090816d82e62fa2090cbdd024304845ef4165800605960b28c2e80073084001c00318450596091816582ca307a091cc110247048c6094165803e05960b28c0e803f05dc00fc173003f2ffc00fcc01003f2fbc00fcbe9003f2f7400fc01f17bd05960b2816d82ee300a0b2c16d02cb05945f6416d82e205b60b68bda82e305d40b8c171178905d60bc817582ea2ec20bccfcf02f33f345ce417782ca05de0b98bea82cb05b40b2c16517b105b60b8816d82da2f0a0b8c17502e305c45d741759f9a05d67e58b9a82e705940b9c16f17ad05960b6816582ca2f020b6c17102db05b45d641719f9605c67e48b9882df05940b7c16b177d05960b6816582ca2eaa0b6cfc902db3f1c5cb416b82ca05ae0b08ba882cb3f1c0b2cfc5172905867e281619f862e4a0adc15b1efd057e7be815b95c23de2005c00b1c61055e0058e2e82ab002c7164153801638aa0a8c00b1c51052e713800b95ae3892004c00900172d74005413d801204f65ad800a800f0024003cb5900150016002800796a6001a099c00502672d440034131800a04c65a78006825f0024097cb2f0015000e0028003962e001a000c00100072c4c001412d800204b65888002824b0004092cb0f0005048e0008123961a000a090c00102432c240014119800204665818002822f2b8c08bcad915e50446570811195ae2bc2087cad9021f2b8c577410d95ae04365708aec821726840054109933a002a083c99b0015040e4cc800a8203265c00540ff932a002a07ec993001503ee4b4800a81f3259c00540f792ca002a07ac963001503ce4b0800a81e3257c00540eb92ba002a074c95b0015039e4ac800a81cb255c00540e392a6002a070c9510015037e4a5800a81bb252400540db928e002a06cc9450015035e4a1800a81ab002c06ac93f0011034e00580d3927a0022068c00b01a324e400440c79206001a062c8db000d030e46b8006817f235400340bd91a6001a05cc8d1000d02de46480068163227c00140af8ea2000a056c74f000502ae34e800a81531a6c00540a78d2a002a052c6710005028e2ed800681431754003409f8b9e001a04ec5cd0005026e2e580028133171c00140978b52000a04ac5a30005024e2c08002812315dc001408f889a0022046c4470011021e2228008810b11040044083883e0022040c41b001101f6208800880f710240044079801201e6200800a80ef0f4c002407587a20012039c3cf000901c61e5800480df0f24002406d878e0012035c3c5000901a61e1800480cf0f040024065874a0012031c39f0009017e1ce800480b70e640024057871e001202ac38d0009014e1c4800480a30014028c385000d01361b28000809705f4004404982ea0022023c173001101160b88008808705bc00440418152001201fc0a7000900f605280048077028c002403981420012019c09d000900ae04d8004804f0264002402580f60002011c0770001008603a8000803f01c40004015808e0002007c0410001) (ReplayFast.packedGroup 6 0xc7e1d78261947e2b92019c4f915c9009e56880278066009e013826086371acc3a04315851a2b4a187c58b0e090c36573830d956a0c36508830d901e2a8a104c4b304130824572430185d60d4217fcae705ff0abc17fc4cd042505160a28acc85f70abc17dc2a505f70ac417dcae705f72b4c17dca5115450bd618f8ada85cf272c173c9c5022d097e12f8ad085b3276c16cc9e1022d0936368824c85af16fc16ac9bf0e810b3e45782cf91661282166c1f5059b1d8416d42cb85520b82164c36f094109560f78254858f2b44163cad3058f1dbc163c24f05871c843fd42c1856e0b0615482c1850a0b063b78ad2849f2b44127c24f0fb9062e572818b9566062a15ec6d7057b1d7438642a185423b7a15dc2a11db90a7e14f8f3e85730a8477042ad85423b8a151c29f1e810a8676c82a182663b6a14fcf39053f04f479d42518e42094212ecad104bb0abc12e429d855e0a76568829d855e0a76154829d856e0a76569829d8ede1f6a138c2711ded0a6e1388ef4853309c477c429784e23bea14acf61052b11ec7b1425d899a0972118c231159d0a4e0038414850f11bc143c46702210a163fc8ad2850704c4141c4af072d040e3a081038e96040e081825085032b3c140c4b10461021e57380878a9a021e043828188de044213fc67f159909f61928ada84f71d0413dc74b04f7040c13dc9bd022d016e573805b80b609ee02f8550834f1b7c0d3c1a715a109ce567827383ee067a138cef104e30014779426f8b1609be356870e84db12ec135ca05159d021e2a68087810e1542134ca4515c9099e4df8a7684cb2464087425995422b9a128c719022d03f63b787ae81730aa405cc2a501730aac05cc0fd0171092e470824a81fb2b7c07ecae701fb2aa407ec9f301fb2b4407eca1101fb03f4128c97f149503f657380fd93e603f656880fd942203f647080fd849603f63b980fd8fb603f635e825881730aac05cc2a501730aa405ccae701732aa405cc9f301732b4405cca11017302e407ec25101fb293407ecaa301fb03f454140b995ce02e656880b9942202e610880b9955202e64f980b98172099608b8265949a0996551826581fa2a0a05ccae701732aa405cc9f301732b4405cca110173292c05cc6dd017302e4132c7dd04cb1dcc132cadf04972b9c125caa9049723ac12542639382098e22f8adc81732b9c05ccad1017302f405cc0b904c71f5c131c0f51539096e0b4825b8d022b3212cc09f0f65095e04f810e84ab07d412ac6b30e19094e487810e84a30844128c973022d093e108824d8dba045a125c10f0497243c124ca4f1541091e4b9824792fe045a120c71b04831c9408b423f91662b7a11dca1b0477284c11dcad10477136c573423791562b72117c433045f10d4117c5990e0908a62df8adc844f1b14113c6af022d089635b82258d52045a111c50b04472984573422195a6088652c82218caa1fe210fc55315cd086e09e8110842b08dc56742138aa22b9a108cad104231b44108c7710fb9083e567820f8d76083e2fa87a8841b0ca456d420993fa08262608ace840f2b54103c1ef05c507c67e08fd0825b04b475941eb825a3ac20f4c12d1d5d079e0968eac83cb04b47554091812235a20f1c0911acd07860488d6483bf02446b141dd812235820edc0911abd005600a8cf8826b04d467041d1826a337a0e7c13519b9073609a8cda839704d466c416f82de32ea0e4c16f1971071e0b78cb6838705bc65a41c182de32ca00fc01f195106fe00f8ca682db05b464541bd82da32220b5c16b18a506ee0b58c5082f305e461b41b982f230d2001c003184d06de0018c248247048c60b41b58246305209dc13b180d04de09b8bf4836704dc5f9412182422f8a0d8c12117c1046608c8bb8835f04645db416182c22e9a0d5c161174906a67e18b90834b2b5c187419f84762b3a0cecac9033b00bc0cecaf5006100de01b8ac883371334568419784c62b420cacacf03271acc3d4418d95ca06364f98a3e83172844520418395aa0b820bfc6d502ff1b9408b417d85d60c7a0bdc9f302f727d411b417788da05de23a8110825b3a9c096c0011d5102466ad8091825a357200fc16d003f323c00fc01f012105b60b5816d82da05da00fc16d003f007c62d416b82f205ae0b58c3882db05ac0b6c16d187905e66188179986603360668179959a17ca066c0cd02f32b242fc417798ae05de637817798e205de0148c5082d705ac0bbc003185105ae0b58177824630620b5c13b02d705ac604413b826e04ee09d8bf6826f2fbc09bcbf10117022c09bc5c11599022e04581378b7a2b2200ac135002b0054671413599aa04d60978cd6802b005409ac01f026b05b409accd1026b05d409ac135026f31cc09bcc59026f316c09bcc49026f30ec09bcc330c3d04d60b78135802a04d609d813582d604d6091813582da04d6001813599a204d60ba813599a604d665d813582e604d66538135991a04d609b813597ee04d66048135826a05de60c8177985230f20baccbf02eb31845914173997e05ce64a81739656325a09ac13b026b05ac09ac123026b000c09accbf026b323409acc8f026b31ec09acc7d026b31bc09acc57026b04dc09acbf7026b302409acc19026b30a409acc39026b30c409acc33026b04d40b9c65b159904de63e813798f604de65f813797de)) (q (ReplayFast.packedGroup 6 0xc6e0fa831a81fb03f4567448f85962b52148c29115a50a2e1458ad289171fd4569435786ae2b72243c4f715c9121654e8ae6806300c456444838fae2b42240ca4115c911fe3fd8ad288f71f7c56844758fba2b42236c7d915a111863d78ace88ab24d456f4005800a2432227c89315b9056609988dc824b04940ac428985122b4a226c55515cd112e44b8adc8893001c4aa4235846a2b3a119c233159d0b7616e8ad485c70b8c56a44478a022b92222c4ff15c90b6e16d8ad485c30b8456a4147828e2b32221c7a9159d05260a48acc86ab0d5456e4035806a2b22017c02f159111064348ada81eb042407a443f83fa10fe3c18ad0887b2b4c21ec0a9087b02ac3fd443b91222b72111c3290447088c5694439957610e64f98a76886f260421bc975022d04c609888ce82fb2b6c0bec3b902fb0dbc0bec05902f910d61528435855e10d6569843594a22b9a217c067085f01bc19a442d93a210b64e98aea81eb03d41d24325849a1c3211dc23b0649065656781958be20652214cabf14ed046608c8bcc872b0e546b74425872a35c2210c3951ae5107e6e28dc8883b37146e5441b9b8a371a20ccded1be1105e6f68df2882b37b46f742c5858a3802209c2c51c0510461628dfe87270e4c769440f87263b42206cefd1e01102e77e8efe87230e4479a438f871e3d221c6c38d1ea50dce1b98f8686d30da47c8438987123e9a204c3951ae9101e1ca8d76880b37146e644039b8a373a200cdc51ba10ffe6f68df487f737b46fb43f59bda37e21f8c2c51c090fb61628e0687d30e4c76a43e787263b5a1edcefd1e050f5677e8f0487a70e4479b43d1871e3d2a1e7c38d1ea90f361ca8d7887970b1470443c987123ea200fc01f19e90f1e1b98f88878b0da47c94015802a34420c4c72903131c7408b4181830206260c481108477133c11dc23b15c90f0e57283c391ee2912146c1a10519082610483c3896228fa1e0cacf0783033c10a43bf89fa2b921dec8f515bd0ed627b8ae486732b3419cc08b067316ec19c43af81ea045a1d6c2a505c50ea64c283a9931a12821c3c185070d0aae15282ab85560ea657383a995a20ea65088aa0874f1c141d3c70f074f25cc1d2c0a9022d0e8e56783a38ee60e8e2f387b087430934387439f8ee21ec21cec109022d064e0c98ace87372b441cdc7810737181c3ed43998d6a0e662db8740872f0a041cbc04704290ac605a810c837f1dbc3d841ab856206ae4128ad082eb2b440bac11702eb09340bac7850fb905ce35c81738d6608c20b4c16902e71a24566416f8c7a05be066816f84b605be5b7814482cb1c643a441618256043209bc1f7026f080c09bcad1026f284409ac24d0fb904860b08c6a802b005400fc135003f007c090c16b024305e4090c0030243048c090c13b024304dc090c12102cb04640b2cbcd02cb2f240b2cbc70b35007e0b2801f82da007e00f816f999a05be0ba8c6a82cb007c0b2cccf02cb07240b2cccd02cb05cc651416182c205960148165837631b20b0c16502c304640b0cbcd02c304840b0c13702c304ec0b0c12302c3000c0b0c17902c300a46264119823205860b0816f835205be5c7816f971a05be0d5816f973e05be57b8ba0803f05bc00fc01f037f06f40dfcc7d037f31ec0dfc1bf072f32541cbcb27192d0e566b683958ece35aa162c395058b2b4c162c2c5072f2b541cbcdfd072f0aac6fd4395872a0e5e57383979bfa0e5e4108dfa858b37f4162c2c51bf50e566fe8395856e37ea1c9cecd072704c476743919e5e0e460038f30871f3d141c7c3611e850e367a6838d80123d3a1c4cfa107133e8c1c4c3890717296c56943899f460e261948fa086e73e041b9c37307132b941c4c26d1f050dce7c0837393ea3e0a1b4cf8b06d33e341b4c369064b0c94573436986d20dce1b98ae4870f07fc11943858bca043a1c1c287043d0e067198381907638d21bfc03506ff004c1bfc00d15d10dee2c38aea859b0b341bd437d8d661c121bdc76115a90de63ed8ad086eb2b4c1bac65106eb1de414242df85be2b52105c7750417082c56843739f160dce2678f8c86e31ec4567436b9f6e3ee21b4cf8b06d308ec7c6428f851e2b4a01fc03f02190c261848ae886b30d645734367988e0d9e3078c4886cb33ec1b2c6df19f90d8e36d8aea86c310d41b0c43906c32b941b0c98b15b50d7e56e835f912a0d7e5be889286bb2bac1aec6db06bb1614387435b8ad62b221acca1106a10c865738321864a0d42106c321041b2bec1064353824204da1a8caa315cd0d36719834d908a38d21a5ce450697391c1a5c30506970c2c5744349959a0d260a28349828e0d2606781a0868f181c1a3c60d021d0d160448345819205121a1caa515cd0d065738341953e0d065bc8aa4867f225456e433d953e2b9a19cc1450657032456442c5858a0caa19bc4bb066f12c453e433595ba0cd61aa833595fe0d6a199c7dd15a108e611c8ace86631664198c9890e0908be218822f845e2b6a0d0c11d0343049c0864199834206660cc8110865b21c4196c87915d50b1615f82c590122b4a15bc2b7058b0b14196cad5065720445684325864a0cae5118ad0835b06b4088432994a60ca628b8ae686470c8c194cafb006d0c9e5238ae4864b08ec192c4d515c90c8e564832380560c8e01e8030829b0534566431f8756) (q (ReplayFast.packedGroup 6 0x12d60c48d2a89572b6c255c36f05e90c266bd8309841635f2181cf63060705dc7b042539cf6094e73c82538956094e4398aea834733f40d1c1a319f506b6181830881df245412940ed81de03b6076810c834f069c0d6441b8e92106e0b2841a89672b94259c97309671204259c0f90e1912be2d784af84821d1a256cc7d095b04a463d44ab9cf612ae43e8e7886030c0456e44a58d1a2b7a119cacf04671ad4119c6b904672b24119c0c9046512760558482893728441bc449995a6126621f847e86b720e41ad442586721d021adc0cd06b703241ad43858bee0e1216ac5bb05a9108608b84218eee108638c847e81cf0984073c0e704d1107e4df8a82883b033420ec0c908850bc6178829288371c8408b441980ae04321fece7b07fb21dc73c43f59cb20fd672a83f5882e0fd673883f59cda0fd674483f59d0a0fd620183f188020fc675f83f19d7a0fc620c83f184e20fc6790840887cb020408840b381660f96065810c87770eec1f2c8f915c90b3e167837786ee2b6a0f2c1e51d710f1e7328e82875b399473e43959c72392a091c1231ca106c671c8e50829706c40a541c18382052a1c9cd97078d06e66cb81b8835f06bc6c043919a2e34c20e6c1cd1a6d0dce68b8d3686d333ac680417999d6341a0b5c16b02f104ee09d817886a70fd41a9c3f103970f94091c12302a305440d8c1cb03630e540d8c39303630e440d8c1b1058b0dcc0e6c369039b0d4c0e6c2c5039b05ac0e641c391ee2b7a0b5c16b038504661d68ad48007046400141bb823206ea090c11902410fee08c841a87eb04641fd43f182320fd21f2c11907e1048e08c812282a304640a841cb8232072a1cac11907290e4e08c8392872304641c841b1823206c21b9c11906e50da608c836886a704641a942c582320b120e6c1190399070e08c81c28547046415142ad82320ab20b5c11902d50c461fe83e482db13841884121824205b220dc121190906ee0dd841a85470a8c64042ad855a3202001c0031901106e0018c8682d7000c0b543c987923ec20adcf6b02b5103e7b4815a853f0a7c7af440988123d7a14bc297081d101e203840e88330a5c78a412d9d1e04b2202ce8f0809105e7468404882b397473a43d59cba39da005c00b1c8507861ea81e087db0f541f643d387a60fb2209cd8d1b4d0aee6c68da8812335040484015802a34a20e4c0151a4d06f60de81c882db05b415d42a38546319a001c00318cd0ab600182ac88233ed47dc41a9973e06a2205cba103510a865d082a085370a6c7ae42998532102a207c2991e2d09c614c8f1083c709c40f1440d84e23c32205c2711e25078e0f18f0e8007000c626412180060482151c00305450f267ce83c887133e6c1c4415b9eea056a0afcf7102bd0a7e793829e88133c9414f42979d860a5a203cec1052d04b6752812c880b3a8c09641eb9d4207aa201ce9f03d507a674e81e888033a6c0f441e79d32079a1ffce9703cd079674a81e487f70fec73f43f587ea399a1fdc3f51cc50fc61f88e4c87eb0fc47244123824638ea1f8c1231c6d002e710800a82af38740ab41559c3205520a9ce1502a505461f88150829738440a841238246052a1f8c1231c2507866f581e087db37a40f041df9bce077a1f4cde503bd07766f181dc87cf37840ee41db9bbe076a1edcddd03b5072e1ed81ca838337640e54123824607021edc1231bb50f566e1840087a7370420043d19b7e100a1e7cdbd08050f366dd8404879736e420243c79b6e10721e2cdb508390e561ca841e837336c420f4123824606e21cacdb30247048c6ca43939b32048e0918d7e8723048c6c140919aae02420dbcd55036d0e3e6a981b6836b35440da438d9a9e06d20d9cd4d03650e2e6a581b283630e2c0d841af9a8e06c2091c123035d0e2e6a48123824634ba1b9cd330247048c68a43699a32048e0918cfe86a7340c091c12319d10b160918cec83a333240e841cf998e073a0e6c2c5039905e666181cc8247048c0bc42c5824633120e4cca503910aee65181c8838f32840e342b9993e071a0e1c2b9038504ee64d81c28247048c09d42b9993a048e0918c7e82d7048c641412182d604820ddc1bb0241048e0918c64855b31a4091c12318950a8e0918c4e823304641a941f19f7a07c20d4cb8d03510a865c781a882b7056c1e2415f82be0da20adc15b078d057e0af8372853f0a7c1e7429b85360e3214fc29f07a10a6e14d838e853f0a84151429b85360a7a150cf2d07a50a6e7958390852f0a5c1ea429985320f6a138c2710819078e0f1840a852f0ab414b429985720a62138c2a104e1078e0f1829a855b0ab477742b985723bb2150c2a11dd5078e0f18ee8855b0e4c15642b987160ae2150c2c50541078e0f182ba87273b2c1f3438b9d920fa2162cec70725078e762840e8297383c0a541e187ea0f2a0efc3fb07d907761ff83f083b7105c20941cb88320b120e0c4110383375c20a41b99b5e106a048c091079906de0f18406836b078420441b383be10820d8c1dd084906be1ca81af9a8a076a0bcccc1039504ee64c81c08007000c0bc4123827606e2001c123000504ee0d781b6824704ec09141af836a06be60281af836606be5e581b0835306bc0d4c1a917450ca6194838a89270ef456d44919f7612467de81f0867316fc19c42ab85520aaa1c3c387159d) (ReplayFast.packedGroup 6 0x69a186cadb061b166c186c58b061b12ac186c2eb159103b638680ed8e0e03b626380ed8d7203b2146c329051b12e4146c435051b134c146c4cd051b0864146cae7051b294412fc28d15a503b656480ed8112157a040c0ed010303fc040c55b010307bc040c9f5010307d4040c9c3010326ec040c9bf01032b74040c5590103097c040cad101030934040c30d01030d84040c97301032624040c24701030894040cadb010304bc040c26f01031c3c040c36f01032b24040c59b010312a4040c08901030bac040c27d01030d5c040c55f0103020419bc08d066f01f4088430d899e292a12fc43504bf0b84115c68d15bd08761958272834f069c0cb421984320872076c9f501db159c076c45f01db1564076ca7d01db12c4076c4bd01db0824076c0e701db0d84076c98901db2b6c076c36f01db12a4076c0ed04572b44115c30d045704bc0d540ed8ace03b62ac80ed8ab603b60f780ed93ea03b653e80ed841203b622f80ed931203b656d80ed86de03b625880ed81ae03b607380ed87c203b619b80ed83ea03b62b480ed8a3603b62ac80ed841203b64c480ed95b603b61b780ed93ea03b625880ed84d203b611d80ed81ae03b607380ed897e03b625e80ed87c203b622f80ed89b603b604580ed89ae03b61aa80ed819a03b610c80ed845603b62af80ed8cd203b638780ed8c7a03b60a380ed8fa203b60d380ed80ea03b6076825e8ad326b42b4cb6d0ad3089426d4567937e2b7226dc10309b72b4c26dc2a509b71294170433789b60cde5688337937e0cde56e83378ab20cde22f833793ea0cde4d58337866e159e53e856784c2159e25e856786c2159e4c48567848e159e56d8567825e159e1b78565861a12a226dc9bf09b7156426dc0bb09b5146e35a851b959213e6044830089b72b7426dc45f09b727d426dc55b09b707d426dc9ab09b726ec26dc33709b729f426dc26109b7039c26dc3e109b7146c26dc98909b7089426dcadb09b70dbc26dc4d709b7040c26dc74b09b72b4c26dc18909b70a9426d44e986da13e20fec50b030503560fb80d595a6035606a81fd8e3207f608181fd83fa13a604584e98cc613a627d84e9829213a627484f284e71ae4139c6b3033d087625b821d843a09ce10b8273865209ce1398565833e1596569856594a2150229bc1d515a50d6605e83598a6e0d62186c177061b0a1c186c30d0acb0d642b2c0bd0305135e04584d7828a135e18084d687070e0c5734563872206ba2b0c0c90461157e2cc855f95b6157e2c5855f9592157e064802f8b3600be2c5802f959200be175802e8abb1a3456f455b95be156e34682da8ab323dc56f45578a7e00ca174c18f05d1155621f85558ede067a2a9cad30aa7094423f455186de154656d855189fe15464ba82248a1726ec285c9ab0a171304285454f87c22b72260c0bd098326ac1d740bd856e02f206bc0d709811536126854d8efe11d211ac185046b07e411a454b95ca152e50b84808a931d242a4c7450a931ae42a4c08b005d15160ff8545830a067a27fc4ff0e1915065738541899a15060fc8382891b087c246c48d006514ee26480328a7328b423a453192fe14c2164c43105910ebe21a83af854a0eba299c6b30a0105f656d817d886205f2298ca110a6327bc525452b9c8e14ae5a28e4485fb38cc17ec2fd1c69149e56a8521855e0b8228fc2a505c1144e2898ace898b1aac1b8443d98fa10f63258c7a87df0f6c1f7cd3507df0f141f7c4c51b350fae78383eb9e120fae1f783eb87d604321d7c3af087b10f428fc2fb0a3f03e408b451d9cf614765a58e788a3303bc0784517938a0c8219dce330677210c71a432f9cf60cbe73c832f86760cbe1978ae881e303c419e442188422b4a078c0f104b1144e192851386e2144e3b8851192de14464bd8116860f391c183c3071c89143e56a850f83ea0b6a286c7a514ed142e1268ad08a030c94280c24d09ff2dac38744fd8342052227bc4d909ef1d0427bc2d709ef053427bc4f70671086e10d818889f7051427dcb27029d13e623484a8829305340a4cb0b029113de036803e89eb1c3c27ac70509eb25ec12644f387ae13ce1ee810c89e3295c278ca4d08e10ebe21e83ae89db294453e44eb94a213ae52684eb826e2b4a274c65109d3195426f44e38606103a0d3c17f034f00240d343f183620fc673783f19d160fc620183f1872a0fc673583f19d0e0fc2270cad509c307bc17144df8266043a26ecf0709bb248478444db83ee0a3a26cc08b0e8103d638680f581ea1d2226bc5b7159113564b9848089a303bc12c432795ca0c9e19384cf8e1a133e50b822489172b54245c163030506ae4d581ab9376045a05ec1ab15cd028e52780a3949a028e12680a388ea028e24180a3814602f605e810e84972b94125cae704972b44125ca11049709a4125c3270497092c245c929091725cc245c97f09170964245ca4d02e907f60fe848b83ee122a238cae708e30aa4569446988e211a62348110898f1c34263cb610e0d13161c58d848987120c261c0a308e90d0e573834392360d0e4eb834285db38cc176c2ed1c69028656780a18ee202863558460813f028404f43638dae0d8a04fc09f06f10b3e1b082cf859e0ea2061cad101872864061c0c309050c36143830d82ee0c32174c2e90525130606f8260841b083456d44b59a5a)))) (q (q (ReplayFast.packedGroup 6 0x10e0cf80438086065a089c7cf09010306060811285f7294412c42ed86020bb619383f0858b0c04162c32707e90a66193829883c70c9c0f142ad85da0ab617d835283970bec0e5c2ed0395054617d815185da0542048c2ed01230bec1624015802a0242001c2ed000506ee17681ba85470bb415141d185da0ab20e6c2ed039b0bec0e6417985f605e20b5c2ed02d5048609081d087f70bb41fd4407864e101a091c2fb02470bb40914297864e0a5a14fc301053d0da617d836888130c04204429b86020a6a138c32704e11036193840c82970bb40a5c2fb029512fe17d8cee897b0bec678401f803e343a25dc561159d12ae23084ab8fd61d22252c0610e090a3614684a58d662b3a250c0bd09430934250c3af15a112661a3837888df27d4237c4bb15c90ed621883b488bf07d43a4421195a20846508821088bb23cc56f443f8e3e10fe38a8aea88570224215c3e10289109e04584278b760f962a781448787141c1e1c3d90a590ef657383bd942212121d6c46f075b109c25342f1897a0bc621582f0874f2b541d3c2e3074f067c1d3c0bd09310d562aa83558ede2b3a19dc3ff0677079c11bc32b0759080e21984a083930f840e4c23715bd06f652c8a7a82e3080c0b8c43f15a5005600f8015839200566898015802a05c667d8171966233f2090c2ed024304840b8cc9702e332540b8c17103790cae748832b8a3a3a4a193cee5064f0c9c195cadb06573b9c195c3bb15bd0c9e7728327877a3b9a180cf590603098c7ab401f803e0bee67282fb8d72339a176cbc905db166c5e340159a1a00520dec3fb03790ba617682e986762b6a137cadd04df1ad4137c6a904df2b24137c43704df037c56d417782ee09be25b833684871d842874235877200ca115c58b04571ad438241fd94220f0a040c9b5010103561268326811b2d2422240818ab602060f7808183ea0206040808d84c602364d5808d9376023606a808d937e02360fe808d95a20236126808d851a023656e808d81da02361b0808d89fe0236387808d82ee023656d808d8b160236572808d86de0236564808d848e0236254808d811202320fec43503fb07f4170408d825e023656d808d95ba0236387808d84de02362cd808d8abe0236564808d831e0236175808c83fb1a3456f40d58ab6035604080d584c603564dd80d5935603560f780d583ea035606a81fd95ca07f614681fd83fa08ae568822b849a08ae4df817683fb03540fec08103fb2b940fec55b03fb07d40fec1ef03fb0a340fec26303fb26ec0fec9bf03fb05dc0fec4c103fb08ac170417795ba05de1178177866e05de27f81778e1e05de56d81778b1605de1748ac881bf0dbc10c40d584c60352046c357011b09f4046c08d07c903560bb80d581be035606a81fd95a207f62ad81fd83de07f604081fd851a07f60fa81fd83fa08d651b82358e1a08d64d5824c83fb05dc0fec0df03fb03540fecad103fb156c0fec1f503fb07bc0fec08103fb0a340fec33103fb2b6c0fec9bf03fb2b740fec55903fb0dbc0fec4b303fb26ac0fec1ab03fb09340fec12f03fb09bc0fec0ed03fb2b240fec36103fb0ba42b241778ab605de0fa817783de05de040817794fa05de4df817788ba05de1468177866205de56d817795ba05de1b781fc81ab156c06ac1f501ab07bc06ac08101ab0a3406ac33101ab2b6c06ac0d502ef08bc0bbc9bf02ef2b740bbc45f02ef0dbc0bbc4a902ef07f40bbca7d02ef27cc0bbca3702ef28b40bbc70502ef162c0bbcac902ef03240bbc2e902ef08d40bb41fd95ba07f64dd81fd935607f614681fd866207f656d81fd87c207f610c81fd959207f62c581fd8e0a07f61d381fd848e07f60fe874a843313e456e40d78486035e0fd80d78a06035e1d5810c81ab156c06ac1f501ab07bc06ac08101ab0a3406ac33101ab2b6c06ac21901ab117c06ac55901ab0dbc06ac0d701ab12cc06ac9ab01ab045c06ac12f01ab0c0406ac9f101ab035417dc36105f728a417dc4a905f705dc17dc2e905f72b2417dc26f05f7142c17dc2e105f71a3456f4177850e05de0bb82fb85f60cae1a8832b90520b8206ac0d701ab26ac06ac4b301ab045c06ac48101ab03b406ac70501ab08ec06ac24d01ab05fc06ac50b01ab162c06ac19701ab2b2406ac1fb01ab032406a43018ab60c060f7830181020c06146830184320c062ac830181ae0c0622f830193560c060fa830189660c0608b830186620c0656d830186de0c0653e830187c20c0626d81fd937e07f604581fd860207f656481fd894a07f60fe826e851b1ad4146c32b02e50876719821d85e638d210cc9bf15b9069e0c782928103156c040c1ef010307d4040c081034f2b940d3c4b1034f12ec0d3c4b7034f29f40d3c9c3034f26ac0d3c9bb034f26fc0d3cadd034f069c10ccad10433093410cc0ed04330cdc10cc36104331ae410cc6b504331aa410cc22504332b2410cc437043304f410cc0c90433022410ccadb043309cc10cc36f04330bac10cc4a9043300c410cc3570433012c10cc08d0221069e25b81a783de069e0fa81a7886a069e14681a78432069e0d3821d866e087635a821c866f2b7419bc22f066f13fc19bc70f066f2b6c19bc59b066f162c19bc36f066f2b2419bc4a9066f022419bc2eb066f0d5c19bc55f066f09f419bc08d066f06141f241a7849a) (q (ReplayFast.packedGroup 6 0x29627980a584e60296020803080f32b6c03ccadd00f30b2403cc1f500f30dbc03cc0a500f301e40cbcadf032f0cdc0cbc67f1599018e1b08063894e018e254806383ea018e0f7855080ab28ec02ac36100ab2b4402ac25d00ab133402ac2af00ab00cc02ac44500ab065c02ac05500c7018c0ccc4b7033307ec0ccc10d033306640fccaad15bd06660fc819995ce066626681998a8206660388086830310c411a40fb9a5a03ee3918d2a80e73afc039c29700e709c4236403b936a00ee4df803b935600ee4dd803b938600ee26b803b874e00ee0c0803b807601ce359807396ea01ce1128073959e01ce03980fb95be03ee55d80fb955a03ee57380fb899a03ee15780fb81f60666383819983de06662198199894e06662228199896e066207dcadd01f72b7c07dc6fd01f703b407dc67f159901ce0bf80738dd601ce07d807380e60c06157830195ce0c065568ade80e72b3c039c30100e701cc19acadf066b23cc19ac933088101ce56e807386de01ce2188073895201ce0398ade86032b74180cadb06030dbc180c431060312a4180cadf00e72aec039caad00e72b9c039c4cd00e7065c039c44500e707e4180403b830200ee1d3803b937e00ee4d5803b937600ee4e1803b89ae00ee56e803b875a00ee0bf803b88ce00ee377803b8b1600ee2cc803b845e00ee564803b95b600ee186803b86de00ee1d9803b875600ee56f803b955a00ee573803b899a00ee157803b84ba00ee0cb803b807601ce0868073885e01ce17f807380e60cd6035833488cf119c270c3a709c3133c270c70509c320bc270cadf09c32ab4270cae709c30abc270c25b05b9119e1d3846795be119e5618467955a119e57381d8875b0e9c1d6c9b5075b26fc1d6c9c3075b135c1d6cadd075b0eb4233c1ef08cf2b7c233cac308cf2ab4233cae708cf0abc233c25b05b906061d38181936a06064df8181935606064dd81819386060626b818195ba060612681818302119e1d6846783de119e56f84679586119e556846795ce119e15782e2875b1c341d6c709075b07d41d6c599075b0b2456d4181936a06064e18181937e060656e818189ae06064d5818193760606126818189c20606359818196ea06060c083ad81da0eb656683ad8cfe2b7a0c0c1ef03010e9e4da83a7937e0e9e4d583a793760e9e4e183a789ae0e9e56e83a795a20e9e12683a789c20e9e1d383ad83ea0eb60f783ad81da0eb613f8ade874f26d41d3c9c3074f26fc1d3cadd074f135c1d3c9ab074f26ec1d3cad1074f09341d3c2c9074f2b6c1d3c599074f141c1d3c4c1030326d40c0c9c3030326fc0c0cadd0303135c0c0c2c903032b6c0c0c599030326ac0c0c9bb030309340c0c4e10303299c0c0c4330303129c0c0cadf03032b0c0c0caad03032b9c0c0c46703030eb40c0c181074f143c1d3c711074f1ad41d3c739074f2b241d3c3a70a3719fc56643a785c60e9e06483a785520e9a287c25b0485141e164850795b6141e2cc85078d66141e388850784b6090a270cacf09c31acc270c25509c30b24270cadb09c31664270c71109c3096c12144d795ca135e55d8ade89831c1c260cb750e110666568819988ce06661438199833213060fc819685fb058c04042e985fa0ba61748ac888db3c84204430984760de2101cae70407294426841d9855e13820e4cd7b039335f40e4c30903931dec569416f9a5a05be69580ad8e4602b60ec8ad2814b07bc101409b95a2026e23d809b96f211b204cc0f101330e7419e40938a0e024e0fa809389ae024e2cc809389f2024e0f780938d66024e27f809392ea024e43280938132024e31e809384b6024e04d8093814a024e04980ad82de02b618d80ad88be02b605681c995be072604a81c9914e2baa0b7c08102df06ac0b7ca6f02df02ac3d940998a0e02662cc809989f20266432809992ea02660f780998d6602660fa809989fe026626b80998f4e026626080998dae026636880998db602660d58099813205be18d816f89b205be22f816f815e05be04a816f95be05be453816f94f205be575816f839205be305816e8983135c260c79d0983141c260c599098313e4260c97509832604260c4c10a1f2b44287c2c30a1f096c0c142c3817a0b0e21a82c3854a0b0e21082c385862b4a283c4c10a0f096c16d44f98d66133a196c6d7065b1b6c196c32d049902767b6809d852a103a04cc099013b02743a044d7959e135e56f84d78982135e2cc84d789ae13e60fa84f983de13e635984f98e0a13e627f84f992ea13e627c850787ea141e285850784b60b8227ccacf09f3166427cc8b109f3229c27cc6b309f307bc27cc1f509f313fc27cc70509f3260427cc97509f313e4283cad10a0f1304283c41b0a0f2b4c283c2a50a0f096c17044f98da213e612684f9835613e622f84f98e4a13e633c8362874b10d417140af8e0a02be3a480af930202be4ba80af82160e92056c0ad015f02bc3a444d78982135a26dca7b09b729dc26dc4f109b7280425044d784b60b6a269c63d09a71e6c1bc44cf83ea133e0f7870489831a3456f42e5854a0b92240cad309031dbc11043f594de0fd60d583f581561182102c20502190fc623783f1896229da1a9cae506a726241a9c8fd04c10c9e2668ae680872b44021cae500871334021c043064f1114180c4b7050d010e568804383f2) (ReplayFast.packedGroup 6 0x3e607c81db94ca076e1ba81db821e076e51282c681f3053407cc48101f32b4c07cca0301f30d6c07cca6b01f30d1c07cc1db01f303e423d435b829a0d6e036835b959a0d6e53d835b86ea0d6e1ef835b821e0d6e099835a858726fc161c29b0587096c161c68d05872b54161c2db0587149c161c2e1058707d4161c2dd05872b9c161c0bd058710d4161c2a505870b0c1c0c2d7070305341c0caad07030dd428c427b81d602a63a580a9815209ea1bdc70506f707d41bdc76d05b50d6e0a6835b959a0d6e0b4835b821a0d6e08f828486a3096c1a8c2db06a307d4212430d8b6e0c3214dc0c9053719fc566404f83de0b6a015c02b009d056e14d815a803f007c6924345803e348a090c121097906463658191959206460c883458d8e2b3a12dc68f04b7096c56a4337817a0eba19ac3a515a90c362138acc85970b2c56a41a7834e2b92180c42b15990bfe2cc830c85e3115c17842f98a8a2b3a119c6b3046507660ec8ad485bb07d426c414982922b3214fc40b053f005c150426d9cd209b6735826d84da3982132c91104c90a5e174829787022b720fac76b03eb07d456a426b88de09aa149c70b0527165c1bd41fd83fa2b9213fcd7b04ff05c46be4257959a13f2062c0c504af095c23d425d81920972136ce5f04db14ac1ca425d959209762c6825c84cf022c3a0425d81920976564825d8b760d6a11acad1046b284411ac49d0331058608f8160843303ac08b420f83d6083e039820f9d7a083e200820f83d2083e1958e8083f712cc20d41f992e608920edcad103b706f40edc7eb0931061e0c381db83221c32053c0a703b702a43a441cf868e11ea0d3ca0f034f239c13440ab8156045a0ccc49b15a1065e569819794a211fa0c0c345159903de0c08ae481e703cc07bc0f706a10656074819581b2045a0c9cae503270ee41da417f810e099a062c475018b031423d4169959a05a60a28169829a05a61ef81a080bf121c02fc05f0889057e0078080809f2b24027c11b009f00f4027c115009f2ba4027c04f006d02be2cc80af815e13fa097c1f5025f133c097c70f025f02ac123408784da021e4f9844480e3021c038c071070502961b780a5886212a203ec41700fb3a2403ec40300fb3afc03ece8500fb100403ecebd00fb0a5c03ece8100fb0ffc03ecebb00fb0a6403ec29f00fb3c647904079822201e6211807989921112035c3db00d7076c035cdd500d706e4035c0fb0ac5018e0af80639e3e018e14d8f6680372b2400dc40b0037006c1504055839e12fa01dc4230a7500be2ab84a8803301ac00cc06705fd003e4da800f937e003e4d5800f9386003e537800f89ae003e56e800f8076003e51d800f80aa003e567800f8326003e359800f819a003e052800f95be003e561800f955a003e573800f805e003e007801983de0062017c1f500330b2400ccadb003310dc00cc0a100332b4400cc2af05c5003e56e800f80c6003e23c800f88ee003e567800f8d66003e230800f86c2003e03c800f8e1e003e56d800f86de003e164800f83e6003e186800f8756003e0ca800f841e003e2cd800f959a003e564800f8432003e175800f8112003e279800f84fa003e01a800f805e003e00c800f8072003e007807d802601f601e807d850e01f6574807d80fa04be0ae812f856a04be092812f8a7a1112052c0eb07e901e621b8079815613fa02ac05500f32b9c03ccaad15bd015626b8055807601564da8055937e01564d58055937601564e1805595ba015602a807982fe01e6031807982d201e625b8079850e01e60978079886e01e603c80a5936a02964e180a5937e029656e80a589ae02964d580a5807602964dd80a580aa02960bf80a580c602960b480a5896e029614380a5825e029621b80a595b6029651d80a586c2029635a80a59592029617580a5832e029601980a58756029656f80a5814a09fa0cbc4b7032f0a1c0cbc4e7032d05a64d58169938605a64df816995ba05a626b8169807605a651d816986c205a62228169899605a60b481998d6a066635481999592066621b819995b60666175819995be066605281998cfe2b320b4c4d702d300ec0b4c36102d326d40b4c9bf02d326ac0b4c9bb02d3270c0b4ca3b02d311140b4c4cd02d32b740b4c05502d305fc0b4c06302d314fc0b4c16903332b240ccc1a703330a1c0ccc12f033310dc03c416995a205a60fd816995be05a6561820680ab135c02ac03b00ab28ec02ac36100ab26d402ac9bf00ab26ac02ac9bb00ab270c02acadd00ab01540b4c24d02d3018c0b4c19902d30a1c0b4c4b702d311140b4c53f02d307e40b4c1a702d32b240b4c1fb02d307bc0b4cadf02d32b0c0b4c16905b907ee12681fb83f608d60bb8235905e08d60fa82e283f709340fdcacd03f7162c0fdc83103f71a040fdc70f03f707d416e41a785f2069a0fcc6b903f31ad40fcc29303f30be45644199936a06664d58199938606664df819995ba066626b8199807606664dd819980aa06661268199947606660978199886e066656d819980f2066635a8199959206661758199832e06661d5819995be0666052827e832f04bc0cbc437032f2b740cbc6b5032f2b240cbcadb032f0bac0cbc361032f00cc0cbc4cb032f02940cbcacd032f19fc56f40a58d6a029656480a58d72029656e80a584de029606480a58112))) (q (ReplayFast.packedGroup 6 0x5fe0bf821986c2086621982198e12086626d82e082ff29dc0bfcad502ff0f940bfc24f02ff0c240bf40a78c5a029e12d80a78826029e56a80a78bce029e2fd80a7937e029e53d80a794ee029e52680a78f42029e3cd80a79402029e13680a783ea029e0f780a78e1e029e1be80a7814e0862136cad504db0cd4136c2df04db02f413644138d1a2b7a1f2c4cd010d00c60188ac884db2b44136ca4f04d90dd652c8a7885872b44161c347058728941bc426d821e09b61a3826d94420de20e4c1c90585087610e826c80ab0f9402a407d86ea01f2035c1c900d50bb610e82ed86ea0bb2162c37505890ab610e82ad83920ab61f282ac839707240e5c3e5039708740e54151839205461f2815081230f9404841cd87ca07320f2c37503c905ae1f2816a82770f9409d4395843a0e52203c375080d048e0e4812387ca048a0d8c21d0361052e0e4814b87ca052a005c21d001506be0e481ae802b0054209c1c908250aee0e482bb802a0aea213c1c91b09109610e8e3c88470dd475d401f803e34f2090c1211a15106600f8d3e882f07246c343f5839236221f7c21d1c7d0efe10e8e40875b0dd475e439b86ea3afa1a2c1211a110c8e723832390b6391218ace6d062b393c177ce8b062903f613580fd896203f2141c3b30505031e1d583ac811b02341df40bf818e02fa16acac905ab00f4191428385de0a0a032c065041901ce1ba80739cb201ce72a80739ce601ce7448073880601ce096807380e60b5616282d59d7a0b5608f82d483b7076c10a433b95be0cee78c833b89ba080218ace6904030dd410042fb878e0cea174cadf0cfd0a6e568829b95ce0a6e17d829b90320a6e1cd80ee841f0484107c3e5041f0724107c21d041f0dd4107cd09041f347c107cd39041f0e34107cd87041f367c107c3cb041f06ec107c2b9041f0154107cd05041f346c107cd35041f0e2c107cd85041f366c107c3c5041f0774107c155041f38fc107cad3041f3754107c4ad041f0f6c107c003041f054c107c13b041f38f4107c369041f3954107c391041f39b4107c1af041f3a2c107c1b9041f04b4107c1c1041f06c4107ce6904033a1c107411d95a60476100811c852f106c14bca5704490476569811d823a0c5213fc0ef04ff2a6404f41a38116068e2dd81a385362b72081c10303472db43a44135826a2b4200ac01f002b350c00a401f8242007e00f81a39a12068e13f81a395a2068e1a281a38346344a13fc12104ff007c13fc3651a1107260e4827f84fe2b3a10ec297043b2b6c10ec2e9043b087456e412182420f9612d8cbe869b06ec1a6c2b9069b071c1a6cc95069b12b400140fd959e03f635980fc843b0d3410ec21d1591045618381158696045608a810c805700ac08643c182620d1a1dac09d079102fe05f810e873f2b3c1cfc6ab073d0ebe36b83af8eba1c3a00ec40b003b007415042659e0e09961328f08875b132c22343a79a860e321d2ce59074b39c41d2ce73074b397c1d2c52b1ca50e0652c8381949e11c21bbc45106ef115c08843759d6e0dd611f8eb4804f009c20c41f9935607e64dd81f9849a07e626081f983f21c3a1adc26b06b712c453b435183220d46286823085f72b9c17dc81905f50d2656f834995761152061c0c30693130c087432784760c9e1b0832794621112071c0e3064f2d9c20d40e38e8a038e3a080e381c6094207fca7701ff03fc53e42d59c9e0b5620082d59cde3a12163c51f15a90b0e56982c39ba60b0e07d83ee857f2b3415fc103057f106c15fc08b057f2db41f2410991ee098201bc109006f041c23f4031806e00c657d8030856f0afc15bc2b705872b44161c82515cd0ac60c882b18d66067a133c6b505a908fe11f837683b70f0415841cf91f62b7a095c26b0885023e148808f811e0c5208fce61023f14ac72f40f9949e29ea02bc11f00af076c02bc0f900af2b7402bc25b00af27cc02bcae500af1e9402bc79f00af11bc02bca0100af04ac02bc26700af0b0c02bcad500af093c02bc22f00af2b3402bcae500af111402bc48700af017c02bc23b00af0a6c02bcad300af073c02bc05705090b0e56f868c8257096c095c1f502571d8416d40d395a6034e069812b94ae154a08fc1db023f2b3408fc25b023f29bc08fc081023f2b5408fc68d15bd015e02b811f8292047e0a3811f816a13ca02bcacd00af047c02bc12b00af13cc02bc10d00af015c0a2429b959a0a6e1a4829b89e60a6e1ee829b816a095a127c25b049f20a4127c0bd05c1076e56f867e839f295c0e7ca51039f0c9c12740f984b603e63d280f981f2073e56481cf85aa073e0fa81cf8ec20b6a07ccadf01f31e7c07cc7a501f3280c07cc0f9039f2b440e7c29b039f096c0e7c9bf039f1a340e7cad5039f0b6c0e7c527039f0b840e7c351039f07d40e7c2dd039f2b9c0e7c0bd039f10d40e7c2a5039f0b5c0e7c14d039f2ab40e7c22106b503e656f80f98d1a03e623780f98f3e03e63d280f993e603e650180f9940203e656f80f9858603e64df80f9853603e612d80f995aa03e616d80f983ea03e622f80f985ba03e617080f986a203e616b80f9817a03e607c81cf8596073e57381cf955a073e0ed81cf94d6073e52781cf89b6073a0edcae503b729ec0edc16903b708bc02f40f9829a03e64df80f9940203e650180f995a603e624080f984a2) (q (ReplayFast.packedGroup 6 0xaa4062cad3018b0abc062cad1018b1dbc062c0a7018b02f4062c02b018b2b74062c5f1018b17ec062c5e7018b0334062c149018b0884062c10f018b0314108c2c30423136c108c6d10355080e26f8160814f073c053c15b014f17d4053c02b014f2b74053c5f1014f17ec053c5e7014f0334053cadf014f2aec053caad014f2b9c053c25b014f0aa4053cad3014f0abc053cad1014f1dbc053cac9014f0224053c203014f003c053c0bd014f0514053c149014f0f74053c481014f043c053c347014f04cc053c2c3014f0a74053c4f3014f0584053c23b014f0b04053c4f1014f2994053c227014f0b6c053c461014f07d4053c1ef014f08bc053c0af014f1114053c0a715b5080e5618ade839f2b540e7c68d15bd05a63468ade82b7056c0b4c25b05c1056e3468ade822b293c540410781ca095206fcadb01bf0bdc06fc3b305e9024606f8adc80570244015cae500572b7c015c02b020f0bbc083c5f1020f0334083c107022b096c08ac62d022b1a3408ac2db022b07d408ac6b3022b133c08ac97f022b25cc15f410384a2040a083c091020f2b94083cadf020f2b4c083c25b020f18c4083c68d020f0b1c083c48f020f0b84083c10715cd01d603a8e7881230bbc048c115012307bc048c6b3012307d4048c09102b717c40adc0cd02b7096c0adc62d02b705140adc4cf02b71c3c0adc08b04f5045612d811595be045634682da8123096c04840fd87de03f60a980fd9ca603f621280fd9cda03f672780fd9d160df2054c1f501530c2422f40259cb2009673880259caa009673680259d160096202802580e6009610080259cf200967348025804a02a608a8e4e812300ac048c5250121019656d80658756019603280328123073c048cad101230bbc048c02b01230244054c1f501531acc054c22f015303f4054cae70153056c054c0bd015307bc054c5f101530334054c631015318b4054c61f0153133c054c70f01530c9c054c6dd015302a40b4c37902d3022c0b4c76f02d32b4c0b4c10702d1073e01581cf8a4a073e17781cf8122073e2f381cf8bf6073e35981cf81fa073e0ad81cf85a6073e16381cf95a6073e05e81cf95be073e31681cf899e073e19381cd95ce0736556820282b72b7c0adc68d05c103f60e680fd95a203f617780fd812203f601580fd839e03f617080fd891e03f656980fd81fa056e359815a839f1a3456f41cd95be073634685268387073c0e1c8f7006505a602f816882b718b40adc61f02b7133c0adc3270539024612d82a080a70d14029cd1f00a71064029c1bb00a70ae4029c05500a73414029cd1b00a734ec029c1b700a70fd4029cda300a70f3c029c3a700a7105c029cd9f00a70f2c029c1df00a7055c029c3bf00a70734029c09100a706cc029c42700a7366c029c3c500a70774029c15500a70fbc029ce5900a739c4029c3db00a7054c029c42500a73954029ce6d00a73a2c029c40300a70e6c029c01500a70784029c00b00a71054029c40500a706bc029c1b900a70704029c26d00a706c4029c21d00a73a1c029c40100a70eb4029c27100a73c84029c15b00a73c7c029c40d00a7108c029c2fb00a70e54029c1cb00a7391c029ce4500a70c2c02941078bce041e56f81078bf6041e077810795a2041e1778107817a041e0e181079566041e10881079422041e1de81078556041e08383b58c5a0ed630f83b5848e0ed62698a4a86fb39a419d42a185b60a863468ade802f109c00bcd430715004656480118542004620580118022005e00b8ae886eb06c41bace6f06eb087419ace8b0669007600e8ac8866b04b410040639e42018a184cb6d0e950bbe56a82ef8d1a2b7a176c3ff08450b561da836a856705541f7429f98fa0a7e0b08c7a84db0bb4136c1b104db047c136ce6f05dd014e69680539a56014e0eb8052845b0e2c213417f800604ea053c22d05a901b60a9842480a7074c574402b814e00ae56f802b958600ae56a802b84b600ae316802b85c200ae015805386c2014e27c82da8057029c015cadf00571a2c015c6790057187c015c62d0057096c015c5e7005717ec015c5f5005705fc015caad00572b9c015cac300572b54015cabb00572b94015c5f100570334015c2a900570abc015c2b300570a74015cad3005708ec015c08700572b44015cad5005729e4015c3750057043c015c13300570b6c015c1f500571acc015c1ef0057117c015c31b005707cc015c0af005712ac015c3af00571c7c015c08b00570ce4015c445005700cc015cadb00570d74015c14d0057014c015c06d005708b4015c0010055052e1a2814b9a3e052e20c814b871e052e1fa814b9b46052e1e7814b8376052e15c814b80aa052e682814b9a36052e69d814b871a052e20b814b9b3e052e1e5814b83be052e0ab814b877e052e69a814b8716052e213814b9b36052e1e2814b83ba052e0aa814b87de052e72c814b9ce2052e00a814b83c2052e005814b882a052e564814b8006052e09d814b86d2052e035814b82a6052e212814b9caa052e736814b9d16052e096814b8402052e734814b9c9e052e0d8814b8696052e14f814a84330e440d7417f95be05fe561817f801e2b52053cadf014f029c0bfcae502ff26fc21c40a78826029e56a80a784b6029e31680a78c3e029e053817f95ce05fe4df817f94ee05fe3d0817f8f36) (ReplayFast.packedGroup 6 0x26e573809b854a026e0b1809b85fa026e183809b814e026e1dc809b95b6026e2cc809b95a2026e33f809b8d16026e33c809b8c4e026e0a6809b8292026e045809b95ba026e1af809b9156026e21d809b906e026e196809b81360c36387830d82e209ca098c13104910c1e183830d8d1a0c3656a830d959e0c3617e830d84d629da184c0fd081d0c1e5728307890e0c1e0b9822e85f70eec24942f7814a2b72178c23f06910bbe78c820e854711a4151cae9054711cc15141e584d607961b081e5946e11120f1c1e503c50b3e203840883cf079c21141b7883206da00fc01f059d0b4e20c82ce824304846904179868a347a09dc13b02f105ae0b5836883d707ac1cd41e983d20eb20dbc1b707e90b3e1c783f4836b06d420b41c7871a105a02ac1c700a90b160fa84f68087010c56741db83521522032c06515c906fe0ed8ace834706fc56740d38b6e068a068c0d101a5013e0278ad480bb017425242c3955214c2160c26308c502360468ae4857f013c56a403b80762b9215dc18f05e10ae656d82b99cc20ae61838314854711ac08840758b161c3a012c2c5004b01d401242a19ce20a861d28e60836706cc213429584a60a563e2870e80c73a14031c40100c70eb4031ce8900c7100c031c39b00c70a54031cf6d00c50a76085824c84932b9c124c60704930d1c124c0ef04910a3e0b8828f848a04d213dca0d09a909c63b2822a84db100c1cd415782ae0efa094ca4f0253293409441559cd20cd207ecdd501fb2b4c07ec34d01fb015407ec12101fb347c07ec41901fb0e3c07ec3f501fb0aec07ec3d301fb002c07ece6101fb341407ecd1b01fb34ec07ec38d01fb105c07ecda501fb0f3c07ec3e901fb055c07ec3bf01fb105407ecd9f01fb0f2c07ec3e701fb055407ec3ef01fb396407ece7101fb04b407ec4ad01fb000c07ecadb01fb2b7c07ec4dd01fb3c6407ec13b01fb083c07ec36901fb34b407ec0fd1a5509560c08ac884a72dc431e424191c60562094c347025308d408b406b9a8601ae0e4806b80d604a62568128844f3c1c113cf09044f248c113c91d15d5023e04781108433090410c42218b56088638f874281c709ac071c0e30443106c110cac90443064425d42198b561d1a101c25b04071a3417041d9930a0c3a0e8c02b072100a61518029805207420e9c74903a7106c0e941d5959e07563598442825b1014096c12d03ab0cac74441d383120a3a0e7c30d0e8106a63a281a996ce1d220d3c9f3088506360b8819882a7007c0a9c38f02a70fd40a9cda302a700540a9c3cf02a707840a9c00b02a70d140a9c3fb02a70ae40a9c05502a734140a9cd2102a734e40a9c38d02a7105c0a9cd9f02a70f2c0a9c3e702a705540a9c3ef02a739640a9c3d502a7346c0a9cd3502a70e2c0a9c42702a7366c0a9c3c502a70f6c0a9c153031b10940c6ce55031b01cc0c6ce73031b0dd40c6c1c1031b06e40c6c1af031b0e440c6c369031b04ec0c6c003031b311c0c6cc49031b185c0c6c61b04a505fe526817f934a2a02029c1a900a505a653e816994f605a64f9816981022b3a07ec1d301fb075c07ec34b01f9056e56e815b9d26056e197807280fb0ae402a406380fa018e7408063813a018e1ff80638792018e21180638922018e1b580638532018e7d6806389ba018a097c3851591018e206806380c60e22094c17f06d104060dd81018572040602a81019a0a040668d81019a6a04061b981019a5a04061b481018fe2040609d810198fa000a07fcae7018b03bc06240fd86e603f61c580fd884e03f66cd80fd878a03f60ee80fd80d603f60aa80fc81f3075408840c595ce031619e80c5890a031652780bf9442043a053c3b1014f0edc0d040a18382028610c81b881130154044c2b90113071c044cc97011310f4001402b82760da2002c5f5000b2b24002c02b000b2b74002c089000b17c4002c0cd000b0014050c3e10143096c0a24005800a028657280a193e602862fd80a18bce028606280a18142029e57380a7834e029e08780a7949e29f2050c00501432b94050c9f301430314050c0a70143179c050c5fb01432b7c050c8f7014309a4050c18d0143039c050c0ff014310e4050ca7d0143096c050c62d01431a34050c2270143098c050c1ab01430204050c0bf01431184050c0a101f30d2407ccad101f30b3c07cc1d9025d031600280c595ca031655d8ade814f05a456a40058bea00165648005805600162f88005819a001600280a795ba029e12d8300800b0314002cae7000b0334002c5f1000b00ac002cadd000b17d4002cac9000b0224002c005014f096c0a24005819a00162f880058056001656e80058bea001656480058112001600280a784b60532002c02b000b2b74002c3dd000b029c002c15b000b073c002c0bd000b17ec002c5e7000b001407ccad301f3294407cc4ed01f31e6c07cc28501f3088410140058056001656e800587ba00162f380058bf6001656f800581de00160538005839e00160ad8005854a00160948005834200160998005821e001607c8005949e0016002810194fa040608082558f36095650082558942095630f809a8423096c108c68d05b503162fa80c59592031601580c595ba031604480c58be2031606680c5818a084612d8144818b00ac062cadd018b0f84062c25b018b073c062c15b018b))))) (q (q (q (ReplayFast.packedGroup 6 0x246c07ec9ed01fb2bac07ec7130a21029e56780a7824e029e13b80a78342029e25c81be805b2b6c016c07f005b00b4053c1ad04f9027e573809f89ea027e1bd809f938a027e0bf809f89e2027e19081e4813b2cfc1444049809202763468ad48093012404ec1ef0421012656980498d1a012656a804980920276568809d854a080a024cacf0093012404ec0bb013b1a3404ecad5013b2b4c04ec0a7013b2b9404ec8f7013b096c04ec09d013f02dc04fc119013f027c16f40b7959e02de05d80b7819202de56480b78b1602de06680b784a602de57280b793e202de12d80b795a602de0fa80b78d6a02de11580b7852a02de51480b78596092204ec68d013b383404ecdd5013b364c04ecd13013b0d9404ec179013b2b4c04ec4ad013b0fec04ecacf013b012404ec0bb013b318404ec367013b000c04ec055013b341404ecd1b013b34ec04ec1b7013b368c04ec0a7013b2b9404ec8f7013b04bc04ec0fd013b12d404ecd35013b06d404ecd9f013b0f4404ec3e9013b055c04ec015013b0fb404ec00b013b032404ecac9013b162c04ec0cd013b19fc04ecc97013b00ac04ec391013b06cc04ecd9b013b0f3404ec3e7013b0acc04ece59013b0f5404ec253013b3e5404ec0b5013b033c04ecfab013b07c404ec269013b0d4c04ec1fd013b1f4c04ece61013b2b9c04ec36b013b36ac04ece71013b0fac04ec3c9013b350c04ec2ef0139029e56780a78092029e05d80a78192029e56480a78b16029e06680a784a6029e30580a78d1a029e56a80a795a6029e05380b784d602de12d80b78d1602de10880b7840602de04080b7859602de0fa80b78d6a02de11580b78e1e02de06c80b7864e02de36e80b7849a02de05b813189e20d0a053c211014f2b3c053c049014f0324053cac9014f162c053c1f5014f1ad4053c70f014f1b44053c6dd014f06ac53b40498092029e57280a791ee029e34680a78092029e0538ad2825f2b94097c9730a9504a60f48129859e04a67908129853204a61768129846e079a07ecae501fb25fc07ec9ef04c102de2c580b7843202de1b1870e813f2b4404fcae5013f0aa404fc2b7013f2b9c04fc24b013f062c04fca11013f09ec04fc2c3013f27c404fc249013f04a404fc483013f0aac04fc6f5013f03bc04fc09f04a5029e12d80a795ca029e56a80a7959e029e12780a78596029e16380a795ce029e56880a79422029e134817a80931a34024c049014f07d4053c25b05b50126346804995aa012656980498092029e56880a7854a080a024c049014f2dc4053c68d014f2b54053cad3014f080c04dcacf01370a9404dc2a901370adc04dcae7013705ec04dca1101370b0c04dca7d0137292c04dc4eb013713c404dc24701370ac404dc24d013708d404dc6250e1d0126346804995aa012656980498092026e568809b854a080a024c68d00932b4c024c04901372b9c04dc25b05950126346804995a60126024809b84d6026e0b9809b845e026e222809b8476014e567805384d6014e10a805383ee014e0b8805395aa014e12d80538cfe014e34580538cf2014e1018053849e014e04080538596014e13b805386f2014e1998053829a014e0a480538492014e045805395ba014e05b805393fe014e196844e80933e5c024c09b00932dc4024cd4300931a34024ce0d00932b54024cad300933eac024c1f1009329f4024c20300930aa4024c41100930f24024cdd50093364c024cd1300930d94024c17900930b4c024cda300932b4c024c4ad00930fec024cc6100930d9c024c00300930154024cd050093346c024cd3b0093071c024cd9f00930f44024c3e90093055c024c01500930fb4024c00b00930a94024cdab00930f2c024c3e700930acc024ce5900930f54024c2a700930adc024c2a900932934024cacf00933db4024c67f00930844024cc97009307cc024c02b00930dcc024c22d0093366c024c3c500930f6c024c06d00933954024ce73009304b4024c0a700930854024c19f009309cc024c4b7009312e4024c04900a7162c029c59900a72b24029c0fd00a70be42714049845e012633f8049992e01265268049949e01261b3804986ca012663080499a2601267b680499b26012638780498e0a01260248053849a014e4c08053950a014e7b18308809319fc024cc970093096c024c36700933184024cd1300932b4c024c70f00931c14024c24d00932604024c0db00932b6c024c131009318f4024c04900a70dbc029c25700a704cc029c065025d01264c0804989ba01261b280499d220126730804995b601267b6804995a6012625680499baa01266c980499e32012607e8049881e01267b180499ec20126181804988fa012617c80498092014a098c61f0261029e6d580a7856e029e68980a79eda029e0ff80a784ea029e69580a78722029e0d780a78372029e0e080a78362029e10e80a79cde029e74580a78676029e20780a79ec6029e18180a7950a029e003828e81372dc404dcacf01371a3404dcad501372b4c04dc48b01370a9404dc2a901370adc04dcad101372b9c04dc09b014f0b0c053417b95ce05ee568817b942205ee4f8817b82f60636124818c814f2b9c053cad1014f2844053c627014f0664053c483014f05c4053c24d014f05ec053ca4d14f9026e346809b95aa026e569809b959e026e245809b8552) (ReplayFast.packedGroup 6 0x2b24016c0c9005b096c016c67f005b0c04016cadd005b2b9c016c68d005b027c016cad1005b19e4016c68b005b008c016c8f7005b013c016c091005b26f4016c6b7005b0af4016c05d005b1d04016c08b005b16bc016c339005b0534016c35d005b0f64016c3df005b2294016c455005b02c4016c44b005b0384016c2f3005b00b4066ca4b019b00d4066c431019b08ec066c03d019b140c066c31f0219031e0fd80c781a2031e0b8823281231a34048cacf01230024048c25b01232b9c048c09f01232b44048c04b012308ac048cac901230324048c67f01230c04048cadd0123008c048c23101230a34048c18701231b74081404f8046013e025804f95b6013e14683308047096c011c2cd00470244011cacf00470024011c4b1004709ac011c04f004707f4011cad100471a34011cad500470b1c011c8f700470824011c081004725fc011c0e7004719fc011cacf00472b4c011c2510047008c063c0c9018f06a45644023828a008e045802281231494004404f8d1a013e573804f809e02462478ad2809f0024027c525009f148c027cae7009f1a34027cacf009f0024027c4b1009f012c027c26b009f013c048c8f70123039c048c209012325fc048c09f01232b44048cadb01230944048c0a701230244063c049018f2b24063c1f90351029e4df80a7852e107a04fc52115a9026e568809b8a9a045a028c05101370fac15c4097959e025e10a809782e2025e05e80978a5a025e111809784f2025e0408097850a025e16e84fa81070f84041c45b0a59013e4c4802c80971a34025c25b009d0026004868c80471d04011c74500470374128400984b60026004802395aa008e0f782da80131a34004c25b0013008c004cae500130024025c04b15a10026011800995ca00260048083959e020e56a80838102020e53b808393de020e47b8083825e020a047c2d515cd020e16d808383ea038a025cad5009705a4025c4350305008e3468023959e008e56a80238046012e12d80808093162c024c59900932b24024c09115b5008e011804995a2012612d804995aa01260c18049886a29ea011c02300931d84024c023009307d4024c25b05b5008e3468023959e008e56a80238092008e4df80238102008e0ae802382ce008e56e802384c6008e5678023936a008e4dd80239356008e126802382ee008e07680238322008e35a80238d52008e1468023886e008e13780239592008e25b802395b6008e0a08023827e008e1758023814a008e1b78023833e008e0188023833a008e1ab80238096008e01182a28093020c024c0090093023c024c4bb00930a34024cac900931d24024c7210091023e1ad8ace81070644041cacf01070024041c1bd01071d24041c72101070124041cac901070324041c22f01070d6c041c25b01072b3c041cad501070854041c1710107060c041c0bd01070914041ca770107020c047c445011f08ec047c28f011f0de4047c9ff068d020e4f78083849a14e2024c58b009308ac024c70f00930934024c0d914ed01164dd804593560116126817680130024022c68d008b2b54022c1ef042100ee0638ae480130844004c68d00132b4c004c00900772b4401dc25b058d00b60848ae4801307d4004c04900132b3c004c009005b0334016c0c9005b02ec016cac9005b162c016c253005b00b401dcae50077261401dc8f70077044c263402d8d1a00b60fa802d801200b656a802d959e00b6064802d959200b62c5802d809200b6569802d936a00b6138802d8d6a00b627a802d808a00b6540802d83ca00b6016803a808b2b54022c4f10077096c0c14009959e0026024800983ea0026004803b95ca00ee4c2803b936a00ee53b803b84d600ee4f7803b94f600ee1a8803b8e1a00ee14e874880131a34004c0090077096c0c14009959e00260248009801200ee56a803b85a200ee040803b846200ee1358428801307d4004c191001308bc004c19100132b54004c1f500130124004cad300132b3c004c009007712dc01dc18f00772b2401dc1d90077162c01dc445007713d401dc097005b0aa4016c2b7005b13c4016c51715cd00260c8800995aa00260fa800980920026567800995a60026016800985f6002647b800991e600260e18009890e002611d800984d6002610b80098972002604d8009801200ee2c5803b959200ee17c803b893e00ee569803b80ca00ee106803b834200ee041808e80130644004c4f50013002401dc2fb007700ec022c17f15cd00ee569803b807601162658045822201160d08045808a0a4204dc8f301372b6c04dc8e3013723b404dc2fb013707d404dc2a501370aa404dc2b701370b4404dcae70137092404dc0810137045404dc48301372a0404dc10f01371b4404dc6dd013713c404dc175013713d404dc5110137162c04dc44901372b2404dc2f30137018404dc49f05e9025e12d8182805b2b54016c1f5005b0124016c49f005b07b4016c1f3005b0124016c9b5005b0644016cad5005b2b4c016c25b005b19fc016c68b005b19e4016c24f005b080c016c2cb005b0a9c016c09b005b2b9c016c09f005b162c016c585005b1664016cac9005b2b6c016c2f9005b0194016c061005b029c016c149005b0534016cadd005b022c016c02d012f22b404bc747012f044404bc33f012f002404bc09701fb115407ec42d01fb)) (q (ReplayFast.packedGroup 6 0x260048023804600b6572802d896200b6346802d95aa00b6146802d809e00b60fa802d8cfe00b612d802d87c200b6029802d847200b60e2802d810200b6041802d805a018e0df806380be018e1b0830e805b01dc016c02d028d014e004805387c2014e5678053807e014e06480539592014e2c58053819e014e12d80538d1a014e011805395ca014e56a80538306014e2588053851a014e1278053809e014e0fa80538cfe014e0b880538102014e15f80538106014e111805384f2014e56980538e82014e0458053850a014e0688053828e014e32a80538ca2014e0b080539506014e099805380be014e087805386c2014e4ff805389421c2a01fc25b007f1a3401fcacf007f008c01fcae5007f2b5401fc183007f002401fc4b1007f0a3401fc04f007f07d401fc67f007f085401fc053007f2b7401fc081007f00fc031c22f00bd00fe01f874080a707d4029c3e100a7025c029c14500a7098c029c08b0e81013e12d804f8d1a0b6a011c023009f07d4108404b835e012e64b81d0807f0ce401fc3df007f16fc01fc08b007f0ce401fc14d007f0f6401f402d81161d02011cacf00470024011c25b004700b4011c45b00472b74011c2630047008c025c52900970ce4025c28d0e8100b6016804b8046012e025804f8012013e12d804f8d1a013e345804f8cf2013e56a804f809e014e048805392e6014e4c2805392fe014e4c4805395b6014e02980639462018e1018063849e018e146806380c6026e154809b858e026e568809b8136028625780a195a2028601180a1959e028613380a19592028606480a1842a02860b880a1826e028627580a1866602861a1836281372b3c04dcadd013705dc04dc0830137029404dc24d0137088c04dc9db06b1018e56a8063851a018e027806388362b4a029c68d00a72b3c029c25b00a7018c029c2c700a72b44029c02d00a707f4029ca1100a7026c029cadd00a7099c029cac900a70324029409b959e026e004809b84b6026e346809b80c6026e163809b805a026e568809b9422026e025809b813602860fe80a193e2028614d80a1812202864c480a195b6028656a80a1809e028633f80a187c202861b780a1830202861d480a19592028605b80a18d6a073a031c09100c7096c031c68d00c72b54031c04f00c719fc031409f8d6a027e2dd874080c725fc031c97300c72b4c031c25100c72b3c031c00900c7018c04fcadd013f06a404fc3e104a9026e048809b9312026e56d809b930a026e1b0809b8d1a026e56a809b84b6026e016809b8046026e47b809b959e026e004809b813e026e568809b9422026e0fe809b8136028628480a18552028604180a1891602864f880a195ba028613380a19592028606480a1857602861c380a1850e028625480a185e2028648780a19532028613f80a1868e028606180a18dea094a04dcacf013700b404dc25b01371a3404dc04b0137024404dc09f01372b4404dca11013725fc04dc9730137008c04dcad50137013c04dc8f701372b4c04dc8190137031c04d40918d1a024656a809184b6024601680918096024647b8091959e024605080918456024656480918192024604880a7858e029e56880a79422029e52580a7849e05ea048cacf01230024048c67f0123096c048c04b012300b4048c68d012308ac048cac901230324048c30101232b74048c02301232b54048c04f01230244053c339014f0a343a04091959e024602580918012024634680918456024656480918192024656a8091804602461ec809187be024604880a78406029e12780a7851a029e10a80a78662029e38280a7845e029e0b880a795b6029e31280a781ae0662048cad301232b3c048c04b012323dc048c22b01232b24048c0c90123008c048c27b01230984048c2310123064404840a18d1a028656a80a184b6028601680a18046028602580a1959e028604f80a18456028656480a18192028612780a1851a028610a80a18e0a02860b880a18c4a0662048c9ef0835018e569806392e6018e4bf806381c6029a02ece6100bb374c02ecd9300bb005402ecad300bb03ec02ec01f00bb368c02ec3ed00bb002c02ec3cf00bb0fa402ec15700bb105402ec17900bb34e402ec1c700bb367c02ec3cb00bb0f9c02ec2b300bb396402ece7100bb04b402ec1f100bb06ec02ec08900bb341402ecd1b00bb072402ec06d00bb395402ec07300bb39b402ec05100bb0fac02ec06300bb0a7c02ec01b00bb39a402ec16b00bb02840d8402d95ce00b612d802d8d1a00b6016805d891e2b4a016c023005b096c016c68d005b2b54016c04f005b00b402ec97f00bb25cc02ec28d08350096730802582f2009616980259b46009600a8025879e00960f080258016009669c8025838e00966cf8025879600960ef802582ae009620a80259ba600961f380258566009672c80259ce20096096802595b600960dd802580fa009668280259a3600960e4802580da009672a8025804a0176736805d80a20176783805d9e1201761f5805d9d16017614f805d87e6017600d805d82360176136805d82a201760e5805d824601761a5805d843a01761e3805d855a0176743805d83d20176176805d83c60176167805d85323c8a027c081159d00b612d802d95ce00b6346802d805a013e2478ad2805b2b3c016c009005b012c016c22b005b) (q (ReplayFast.packedGroup 6 0x66016801995a20066157820280230024008cac300232ab4008cae700232afc008c01900230044014c2e3005314fc25340118012004655d801195ca0046567801189720046556801195ce004600c80118996004614f801187f60046266801195a200461b3801186ca00466d580118992004625b80119586004656a8011957e0046706801183e200467cb80119f56004604780119b26004600a801183de004668980119a8600460bc801185a600466d18011879e00460f0801180160046008802995a600a66ea8029859600a6154802987d200a60b18029828600a60ab80299e3200a66308029992e00a6001802980fa00a609d8029805600a668d80299a7600a61b98029838e00a611680299b3e00a66cd8029879600a61e2802987ce00a60358029856600a603680299cb200a672a802987aa00a67398029805200be1c8802f835e00be0dc802f838200be1ba802f9e0e00be1f5802f8a5e0472014cd2d005334ac014c16f01f100460048011957600465728011955a00465738011803200462658011959e0046029801184b600460048011958600467068011957600465728011955a004657380118032004626680119b5600466c9801195a200461b2801195aa004655f801183de0046689801182f200466a1801185a600466d18011879e0046567801181f6004669c8011838e00466cf8011879600460ef801182ae004600a801183c200460058011801e0046135801194f2004652b8011805a00467308011882a004656d801183e600460f68011897200462658011853e00461fd801189ce00460f880119f2e00467d58011811e00461658011830600466e98011856a004629f80118a860046017801187ce004605280119e0e00461b680118566004656e80119d22004678c80119cb2004604f80119ce200465648011802200a60968029805200fe02a803f9a0a00fe68d803f839200fe036803f9caa00fe039803f9cda00fe73c803f9d1600fe034803f840200fe086803f9cd200fe727803f9c8a00fe1a5803f862e00fe189803f80fe00fe0098034805b16640164019809e0066004801995760066567801995ca0066561801995aa006601980198972006625b8019957e0066556801995ce00660f6801983e6006602180198b1600662cc80199592006656d8019819200661d5801980c2006600c803f95a600fe165803f855200fe17c803f82ba00fe0a0803f80e200fe143803f89d200fe086803f895200fe18c837e8033002400ccabb00332b9400ccacf003312e400ccac300332b5400cc0330033010c00cc59900332b6c00cc3ab00330a7c00cc58b00332b2400cc0610033032400cce610033165400cc585003307bc00ccd13003307cc00cc1ed00333c6400cc4b70033003c00cc26b00332ab400ccae7003329e400cc3290033006401fc365007f0d9c01fc03f00b70aa402dc2d100b500fe567803f870600fe01f821280b7002402dcac300b7383402dcd9300b7350c02dc0fb00b7007c02dcda300b7005402dc17900b734e402dc1c700b7367c02dc3d100b7078402dc00b00b70fec02dcabb00b72b9402dc3b900b7318402dc08900b7341402dcd1b00b734d402dc22d00b7366c02dc3cd00b7077c02dc15700b7105402dcdd300b70f9c02dc2b300b7396402dce7100b704b402dcacf00b72b2402dc0c900b72b5402dc00f00b707c402dcf9700b73eac02dcabf00b72ab402dc08f00b72b9c02dc18300b7149c02dc2b500b736ac02dc1c900b701b402dce5500b739b402dce8b00b7016c031c37500c70804031c1c100c739a4031c1b900c7393c031c1af00c7391c031ce4500c70e44031c30500c700440b5405b9e0e016e784805b8a8e016e491805b923a016e254805b887e016e18c81da80870024021cac300872ab4021cae70087010c02dcad300b7096c16540538192014e05a80539592014e279805384ce2b72021cacf00870024021cabb00872b94021cac300872b54021c00f008707bc021c26b008729e4021ca5700872ab4021c32900870064021c02d00873984021ce0d0087364c021cd43008703ec021c01f0087368c021cd1300870d94021c179008734e4021c1c70087367c021c3d100872b9c021c0330087014c021cc6100870d9c021c67f0087325c021c101008708b4021cd9b00870f34021c1df0087055c021c4b900872b6c021c3ab00870a7c021c003008700ac021c391008706bc021c39300870774021c2b300873964021ce7100870054021c1e10087002c021c41500873c64021c25b004d00fe0c2803f80ce00fe102819e804f0024013cac3004f2aec013ce0d004f07c4013cf97004f3eac013cabf004f2ab4013c08f004f2b9c013cd93004f0b2c013c527004f374c013cdab004f0f6c013c1b9004f01b4013c1c1004f3954013c375004f24b4784401995ca0066019801995ce00665688019855e006600c8027843e009e02d8027804e010a016c03f0059014e56a805383de014e082805381ee014e16580538a4e014e56d805395a6014e568805394f2014e057805394ae00fe35b803f8d5200fe126803f886e1302016c705005b059421b402395ba008e12e839680132b3c004c25b00131a34004c04f00132b54004c1f5001300fc004c0c900132b24004c00900472b74011c081013d00265678009807e002606480099592) (ReplayFast.packedGroup 6 0x1054014c2b300533954014c00300533964014ce73005300ac014c391005306bc014c1b900530704014cf1906e9009e56a80278916009e07b8027817a009e1548027855e009e11d802795a6009e53c80278352009e20d802794b2009e3f5802781b6009e1bc80278c460f0200dc00900372b0c00dcaad00372b9c00dcad10037096c2934019800e0066004801984c600660fa80198d6a00665618019955a006657380198022006656d80198b2200663828019930200664ba801988360066569801984b60b2a008c00900232b0c008cad5002307bc008c25b05b5001e0048007800e00465568ae6800f0844003cacf000f00bc003cae5000f009c003c019000f0234003c4cb000f0044003c3c3000f10c4003c487000f0ecc003c10d000f02d4003c01b000f00a4003cad5000f0a34003c4cd000f2b44003c4c9000f07d4003c009000f29cc003cabf000f0b74003c45f000f0ecc003c431000f2b3c003c28d000f0a04003c215000f0e5c003c031000f14b4003c509000f1414003cad3000f0444003c721000d00c6567803187c200c61ec803195ba00c6086803184ce00c60208031959200c615d8031850e00c62548031863200c618e8034805f2aec004402995860022013c019004f0044013c01b004f009c014cad500530a34014c1f500532b6c014c009005329cc014c45f00531664014c70500530a34014cad500532604014c9750053106c014c18900532b4c014c2a900531424014c2cb00530a2c014c1390a59009e56180088037006400dc00900372aec00dcac300372afc00dcae500372b5400dc433003707bc00dc0290889006656780198022006600480198962006655d8ae480273984009ce6d00273a2c009c12d00272b6c009cac900270144009c29f00270434009c01b002705ac009c391002706bc009c1b900270704009c1b100270874009c37500273a1c009cf0700273c24009c1eb00270064009c3f300270e54009c34b002701fc009c013006100661e3812880230024008cac30023004400cc1f50033096c16d40118032004600880278012009e55d802795ca009e146822e8033002400ccac300330064013c1f5004f096c16d40198012006655d8019802200665618019955a006600c802784b60b6a00ccae50033139400cc4ef003309ac00cc43100332b6c00cc43300332b5400ccae70033003c00cc019004f2b4c013c25b05950066573801994f20066194801994ae00662468019855e0066568802c80230024008cabb00232b0c008caad00232b9c008cabf0023004400cc445003300a400cc1f50033002400ccaad00332b9c00ccac300330064013cad3004f096c165401980120066561801995aa006655f8019801e006655d801995ca0066556801995ce00665678019802200662228019899a00666d5801995a20066243801980be0066706801983e200667cb80199f56006604780198032009e56d80279cc2009e013802f819200be564802f840600be04f802f8a7e0bda013c3b9004f0d9c013c3b3004f0a7c013cf19004f3184013cacf004f0a34013c749004f1c84013c2dd004f03ec013cd43004f07bc013cd13004f07cc013c1ed004f0d94013cd93004f08c4013c215004f011c013c007004f0a1c013c4a9004f0294013c319004f0c74013cadd004f027c013c2d7004f0b14013c035004f325c013c15d004f0104013c3eb0295001e0038027831e009e126802780ea2b2200ccad500330a3400cc74900331c8400cc1ef0033133400ccad100590046008801984b6090a008c04f0023004400cc26b00330064013c027005f0024017cac3005f2ab4017cae7005f2b4c017c25b0595009e00480279576009e5728027955a009e5738027899a009e56880279586009e56a8027957e009e0f78027801e009e567802794f2009e52b8027805a009e56d8027804e00be064802f959200be133802f84b600be56e802f830600be29f80a4804f0024013cac3004f2b54013c00f004f2afc013c1ef004f2aec013cae5004f2ab4013cae7004f1334013cad1004f295c013c02d004f2b6c013c23b004f2b3c013c203004f02f4013c2d1004f14fc013c0a5004f2b74013c339004f1d04013c6b7004f0a3c1394019801200665618019955a006657380198032009e569802784b60b2a00cc00900332aec00ccae500332b3c00cc4b9003300cc00cc019004f2b6c013c3ab004f0a7c013ce61004f3c64013c25b004f0fec013c009004f2aec013cae5004f2b0c013cad5004f00cc013c3b9004f3184013cd93004f350c013c0fb004f007c013cda3004f07bc013cd13004f3834013caad004f2b9c013c015004f0b2c013c527004f374c013cad1004f36ac013c3d3004f0d94013c367004f0f3c013c00b004f05e4013c089004f000c013c3e9004f34e4013cd05004f055c013c1c7004f346c013c415004f367c013cd35004f0f2c013c22d004f0f9c013cd9b004f0acc013c3c5004f3964013ce71004f0024013cac3004f3834013cad5004f2ab4013cae7004f0b2c013cdd3004f149c013cdab004f364c013cd43004f03ec013c1ef004f344c013cad1004f0d94013c179004f34e4013c1c7004f367c013c3cb004f0f9c013c2b3004f19fc013c04b004d0066135801980120066561801995aa0066007801994f2006652b801983de0066556801995ce)))) (q (q (ReplayFast.packedGroup 6 0x98c00cc74900331c8400cc02d00332b6c00ccf190033017c00cc3b300330a7c00cce610033006400dcc6100370d9c00dcdab0037132400dc1f3003707b400dcd930037096c00dce0d0037350c00dc365003705e400dc2d30037368c00dc3cf003703ec00dcd390037071c00dcd9f00370f2c00dc1df0037055c00dc1bb0037022400dcd050037346c00dcd35003708b400dcd9b00370f1400dc1dd00370acc00dce59003739c400dc1c9003701b400dce55003739b400dce8b0037374c00dc0150037078400dc00b0037105400dc12d0037098c00dc1830037150c00dcf070037006c00ec375003b080400ec453003b116400ec1c1003b39a400ec111003b06e400ece4f003b06bc00ece47003b391400ec391003b0c2c00ec16b003b009c00e4019959e006656a80198176006624580198326006610a8019817a0066154801995b600660b8801995a60066068802c80270024009cac30027004c00cc25b05b5004e12d8013959e004e00c80139592004e0648013800e004e0048013957e004e24b8013892a004e0fa80139576004e57280138972004e13580139586004e56a801383e2004e7d58013955a004e7cb8013811e004e706801395ce004e00880139a26004e13180139b26004e16580138306004e293801395a6004e6e98013817a004e56880139b56004e53c801386ca004e52b8013805a004e0328013853e004e014801398c2004e009801f8476007e2a1801f9e0e007e00f8025804a00be78c801a804b2b44012c191004b1adc012c3550269007e78c802480270024009cac300273834009cacf00272b54009cabb00272b94009caad00272b9c009c2cb0027374c009c527002736ac009cd930027001c009cabf0027350c009cad3002703ec009c0110027344c009cad100270d94009c179002734e4009c1c70027367c009c3cb00270f9c009c2b3002712e4009c01900272b24009c49700271254009c263002707d4009c26b002729e4009ca57002700b4009c06500270a7c009c3fb00270d9c009c183002702f4009c02900273184009c08900273414009cd1b00270724009c06d00273954009ce610027007c009cda300270f3c009c3e90027055c009ce59002739c4009c01500270f4c009c00b00271054009c32900270324009c1f3002707b4009c489002701ec009c1f100273eac009cf970027023c009c44d00273c64009c02500272b74009ce9100270174009ce7900270214009c06f00270b04009c013005f1194017c191005f0c44017c741005f0f8c19c40258012009656180259c1a00960038025957e00966a18025959e009656a8025957600965728025955a00965738025859600966c980258a4e00966d5802580220096689802595a200961b2802595a6009625c802580320096564802584c600960fa802584d6009653c802594ae0096016802586ce00960c18025817a0096014802598c200960f9802583da00960f880259f5600967cb8025811e009633f802595a6009607d8025959200960648025992e00960a4802583020096012802f869e3a4a014cadb00532b44014cae5005305f4014c05900530ee4014c0f700532b74014c0c1005308ec014c60f0053120c014c37900531b74014c7eb00530894054401b9d22006e56e801b9a86006e07d801b803e006e6d1801b879e006e1f4801b82ae006e16b801b8e82006e3a4801b992e006e2da801b8e2a054a00cc0070033002400ccabf0033350c00ccac300332b5400cc1f3003307b400cc495003307d400ccabb00332b9400ccacf003312e400cc26b003307c400ccfab00332ab400ccf970033023c00cce0d00332b9c00cc0110033344c00cc2630033364c00cc01500330e6400ccc970033006400dc92700370bec00dcf1900373c2400dc033003708ec00dc4cd0037132c00dcad1003736ac00dc29f00370d9400dc3fb003705e400dc07d00370b4c00dcd050037368c00dcd1b00370f3c00dcd3b0037078400dc1c70037002c00dcd9f00370f2c00dc1df0037055c00dc367003723cc00dcadb0037398400dc4150037006c014cc610053000c014c02b00530dcc014c22d0053366c014c3c500530774014c06b00530acc014c06d00533964014ce55005339c4014ce6d005304b4014ce8b00530804014ce690053393c014ce4700533914014c30b0053096c013cad5004f060c013c2b5004f099c0ad401b95aa006e245801b8c56006e05e801b8552006e1bc801b95a6006e53c801b8fd606a200cc0070033002400cc263003307d400cc6b500332b0c00cc26b00332ab400ccabb00332b9c00cc0110033006400dc01b004f0d94013c58b004f0d9c013c30f004f1c3c013c3af004f1b6c013c6dd004f009c014cc610053096c014c00900532b0c014ce0d0053364c014c00700532afc014cd4300530044014cd13005305e4014c2d30053368c014c0150053098c014c1f500530e64014cc97005306ec014c07d00533414014cd1b005334ec014c1c70053367c014c3d100530784014c00b00531ad4014c1f100533eac014caad00532aec014cf970053023c014cae700530b2c014c52700532b4c014cdd3005336ac014ca7900530884014c741005306a4014c0fb00530fa4014c3cb00530724014c0af00531fc4014c5b10053055c014c3e7005301b4014ce61005331f4014c2270053) (q (ReplayFast.packedGroup 6 0x2b7a010cadf0043096c010cae700431574010cad50043001c010c9f300432b94010ca010043280c010c2c700430b6c010c2e100432b4c010c0bd004310d4010c02100470c84011c025004700dc011c19700470cdc011c719004707d4011c0070047045c011c0e500471acc011c1ef0e1900862ae802195aa0086003802193e60086572802185c2008621a8021817a008616d802183ea0086163802195a600865738021940200861358021801e0086046802183ca008656d802183de0086359802180ea008622f80218836008638f80218e2a008639080218132008603b8021866e008648f8292801f1574007cad5001f0084007c045001f001c007c9bb001f26ac007c6b3001f003c011c25b00470134011c0810047110c011c12b00470dc4011ca03004729a4011c023007b2b7c01ec193007b2b6c01ec03d009307d4024c1ef009313fc024c33705c100f656a803d800e00f6172803d85c600f6569803d817a00f6034803d8ef200f6210803d8a322b9a011c55d00472b54011c00700471acc011c04500470084011c0510047003c011c25b00470204011c443004729a4011c9bf00472b74011c9b5004726ac011c9bb0047098c011c03d00470b94011c2e300470b24011cad3004702f4011c06900472b6c011c02300931084024c05300931174024c599009310dc024c0f3088100f62ae803d95aa00f6003803d8d6600f6022803d80a200f6007803d84b600f6040803d86e200f6095803d809a00f64df803d95ba00f64d5803d937600f6131803d83ea00f60f7803d845e00f6037803d80be00f62c5803d8b3200f6024803d95be00f6564803d95b600f6585803d87ae00f6279803d85d600f6030803d816600f633f803d806a00f601e814c80a3096c028cae5009b001c026c9f3009b0114026c55d009b2b54026c15f03a90116003800480431574010cad500430134010c021008b2b44022c263008b0144022c1f5008b07bc022c9bf008b0164022c9b5008901462ae805184b60b6a026c55d009b2b54026c05d009b2b44026c007009b2b94026c0b9009b0014026c04d00a3096c16f404d95ca0136003804d93e601362ae804d95aa01360fa804d83de0136359804d8f6601363b8804d937601364d5804d801e013612380d48043001c010c0050043001c010c021009b2b94026c6b300e100865688021800e0086028802180b200860358021834600861b880219402008600980218ee200864da802180c600862ae802195aa008602e8021840e00865688021800e0086131802183ea00860f68021937e00860f98021845e008656e8021935600860d580218a6600861d08021864a008609e802195b60086024802185fe00862c5802180520086074802186de0086052802187ba0086585802187ae00861d58021959200860d0802184be00860598021821a008617580218522008601a802186ae008613e80218042013601c804d801a0136026805b834a016e574805b82da016e0ae805b824a016e1fc805b8a6a016a028c00700a30174028c55d00a32b54028c0b900a301e4028cad100a30e7c028c05900a3110c028c12b00a329bc028ca6900a3018c028cae500a31574028cad500a301a4028c0bd00a3001c028c1f500a308bc028c44500a3014403dc1ab00f7041c1904079800e001203bcae700ef246c07840758d520592038c1a7159d004e3bd801280df1c14037c70f00df03ac055406b959e01ae002844280d30abc034c2a900b9019e0458067829e019e0a6806787c208a2013c3df004d017602e8067800e019e568806795a6019e3b7806780ce01a602b8069800a1eca033c0050345019612d82da80c71574031c25b05b501763598006807f395401f405b95be016e573805b92420fda011c023159d00ce0198ad280b31acc00340538126001a028c00f0a15006e1b2801a809f2b44027c0bd009f136c027c2a9009f0e04027c483009f02fc57340058be200160028acc80970bec56f40478f7a094a021cad500870abc17140419cae010672780419ce2055201fce6f007f39b401fc11f1c9d00c60518ad0805f00bc0184033813a0a42018c0ad043500be3918536805b396415040298b1600a60308ac8804f032c1414025847600963bc80258ede00960cd81cc80471ddc262401f8f32007e3da870c803b0b9c062401984d600664f984868027082c5694007800e2b7a008c0af15b5002604781f0800f0024003c00700232ab45734007800e00460fa8210800f2b3c003c01d000f2b94003c019000f0044003c0070027098c009c013003f2b6c00fc08d003f132400fc01f00472b74011c09f00472b24011c0c900470e5c1bb401f8022007e22d800680270064009cacf00270044009c01d00272b94009c28d0027001c009c45b00271144009c4570027008c009401d9576002200dcd050241006600880198a46001a008c00900232b0c008c0110033096c16d401380f22b92008c00900232b0c008cad500232ab4008cae700230044009cad300270aa4101401180120046556801195ce0046561801195aa004600880138552080a008c00900232aec008cae50023004c008cac300232b54008c00700232afc008c4950023121c008c0110033344c00ccaad00332b9c00cc1f100333eac00ccf970033023c00cc1f500330a3400cc4450033133400ccad10033) (ReplayFast.packedGroup 5 0x97c000c1a1000319e4000c515000300cc000c0b300030434000c02f00031c5c000c1d7000300d4000c45900032bac000c00d000300e4000c0a500030004004c53500132ba4004c15d0249000e01080038aba000e56a8003809a000e568800386ca000e0f780039a26000e1358003800e000e4f9800395ca000e218800395ce000e01d80039406000e56f800384ca000e010800395a2000e0c9800386ce000e630800380ba000e7cb80038096000e7d5800380060022005c0470e1d000e2ae80039c1a000e6ea80038042000e6d5800395a2000e02e8003895a000e1fd80038006002e02a800b8036002e6a1800b85a6002e6d1800b879e002e1f4800b82ae002e682800b9a36002e69d800b804a002e6cf800b8796002e1f3800b8566002e016800b802a002e1e9800b8016005e20a8017807a005e00380179402005e501801795ba005e748801785ae005e64b80178056005e1b98017802e008e6cd8023878a008e1ed802380da008e01f80239e32008e107802380e6008e0208023896a008e1fe80238646043a00fc007003f008400fcad1003f0dc400fc013003f09ac00fc9f3003f280c00fc05d003f011400fc193003f2b9400fc431003f0e7c00fc03d003f280400fc00f003f2ab400fc0ef003f007c011c03b0047014c011c02300632a9c018ca4f00632934018c03100b30d1c02cc10f00b30c9402cc19502b1008e5568023943e008e01181d280a72ab4029c00700a70dc4029c01300a7068c029c00f00a70a54029ca9100a7162c029cac900a7012c53d401f9406007e077801f955a007e07f801f8682007e3dc801f803e014e3db8053949e014e5268053821e014e0ca8240809f03d4027c0e5073901362ae804d95aa0136003804d93e60136572804d88620136010804d95a2013602e804d94060136007804d817a0136034804d95ce0136043804d8476013656f804d955a0136028804d84920136535804e806f001c01bc55d006f09ac01bc9f3006f280c01bc021006f2b5401bcadb006f011401bcad1006f0e7c01bca01006f013401bc0bd006f01a401bcae7006f00dc029c34700a7043c029ca2100a7120c029c24d00a72934029cadf00a32b9c028caad09a101362ae804d84b60b7a025c5090097009c12f40498d66001a022cad1008b1acc1d1403d8aba00f60fa803d84b60b6a01bcae5006f10c401bc0bd006f0e0401bcadf006f2b9c01bcaad006f03fc01bc0ef006f0b6401bc259006f128c01bc23b006f08fc01bc447006f012c22a40259a86071a011c3290047142453d401d957e007600e8ae680431574010c0210047096c293402195ce00860108023955a))) (q (ReplayFast.packedGroup 4 0x2944004c7ef00131fac004cae700130174004c45f0085000e2ae800384b60b82000c0070003000c000c0570001000e0038004800300f4000c55d00032b54000c02100030174000cad10003001c000c9f300032b94000ca01000309ac000c00f00030e7c000c00300032b6c000c001001310c4004c04500130064004c05f00130ecc004cadf00130684004c00900170b8c005c2070017002c006c6b306e1002e009800b8f32002e3b7800b8522002e22f800b8e52144a004c00700132804004ca0300131574004cad5001302f4004c0690039000e00380038042000e5688003807a000e2ae800395aa000e50080039406000e007800380ca000e359800383de000e22f800386e2000e27f80038a02000e3b980038f7e000e3da80038216000e12d800385c2000e034800380a22b7a000c02100032b44000c00700030e7c000cd91000300f4000c55d00032b54000c05d000327cc000cae500032804000c26b0003003c000cadb00033984000c4310003064c000c04500030124000c3710003068c000c013000300dc000c1f300030c6c000c1ed000307bc000c45f0003022c000c09500030134000c04f00032b7c000c01f00032b9c000c03b0003002c000c595000300a4000c5850003162c000cac90003000c000c36f00030bac000c0df0003) (q (ReplayFast.packedGroup 3 0xe0058003800e000e3598003801e000e00a800383ea000e3a080038002000e0358003800a000e3d980038012000e001800d8aba003656a800d85a20036569800d81720036572800d80d20036573800d97160036009800d81a60036564800d883a0036006801194ee00460338011847a00460d08011838a0046013801080171574005cad50017001c005c6b300170054005c1f500170004005c06b00170014005c7b300170024005cad30017000c005c0b900172b94005c06900172b9c005cb8b001708bc00540158aba005612d82da801b003c1f8400b95ca002e007800b87e2017a004c55d00132b54004c00f0013) (ReplayFast.packedGroup 1 0xba4000cacd0003000c000c001000b003c002ca83000b2b7c002c55d000b2b54002caad000b2b9c002c0690405))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000010000000110022020200000100020001000000001100100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000010000000110022020200000100020001000000001100100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000010000000110022020200000100020001000000001100100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 56, 60, 96, 113, 128, 153, 161, 169, 173, 184, 188, 220, 253] 0x2000000010000000110022020200000100020001000000001100100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
