import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ce1dc37867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3ac738af)) (.fork (leaf 0xee1cc33837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb5563234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x12223c46889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeddd4254)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61b43584b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be36c4f89b)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23d4798b5)) (.fork (leaf 0x18624c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba372)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61cc31833) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11f88e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfcdf225c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd219c32863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11d80a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10615d) (leaf 0xf55e3258)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1b435865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de39c678c7)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe6dc6250)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xea1cc32835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcd593242)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1025fd3f8)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e43b859) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0xd85a9248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021c436851) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb956b236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13625c49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61ec35863) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xe3dc037e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13466127c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x120890)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x19222424809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f73ec)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a432849) (leaf 0x110619430))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdedb624c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61cc31853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10413f) (leaf 0x11e88c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x6b056)) (.fork (leaf 0x1722644a889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf95eb25a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb155b2b4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1478de))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe9dcc252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1d42a835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd159b244)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1318b2)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x720dc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3ac678af)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd65a5348)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea39462865)) (.fork (leaf 0x1de1bc3382f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11b806)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1a228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12b826)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d61b43582b) (leaf 0x114621440))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x17a2ec568ab)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xe2dbe37a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc758730c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfe5f525e)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x143856))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdcdb2362)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc05792f0)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf75e725a)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2444788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe7dc838e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21d432835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xcf597242)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1f23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1161ef)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12581a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ee39c63867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbc5712e0)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12c8a8)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1288a0)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1d439865) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcb58f240)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c629c51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x130830)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12622c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb836e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4e89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb355f2bc)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10d18f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a824)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23bc738af)) (.fork (leaf 0xf21dc39867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x106605262)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4246)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde19c2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb6565234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x112a23)) (.fork (leaf 0x1a224447889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee5d53a8)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13224444809) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe25bd24e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc6d8623e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12f82e)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xdc5b1360)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61dc39833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbf57723a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12d82a)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e18d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe75c738c)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xce595242)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd95ab248)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c434851) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba56d236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2644a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf25dd256)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61ac2582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15623c45883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x101153) (leaf 0xe45c1380)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xca58d240)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xffdf83ee)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 22 6 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdf5b736c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc357f23c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x79072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb255d2b8)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeadce252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x104147) (leaf 0xd1d9c336)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105e04262)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10a177) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x124898)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca31452865)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb8569236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x10ea1b)) (.fork (leaf 0x12e25449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf05d9256)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61ec3786b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17e2ec578ab)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe35bf37c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc8589310)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4681d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfedf63ea)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10317b) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdd5b3364)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc157b2f4)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x6704e)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10815f) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee3cc738e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1298a2)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d432855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x122894)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21a433865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61d439853) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbd5732e4)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf45e1258)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba15429845) (leaf 0xe65c5250)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1d439835) (leaf 0x13666527e))) (.fork (.fork (leaf 0x103145) (leaf 0x121812)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x101dfc260)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2b45288d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23d4798e5)) (.fork (leaf 0x18622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d239c64869)) (.fork (leaf 0xe618c29833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfbdf03de)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e63ac71863)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb4561234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x11218f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xecdd2254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb212423809) (leaf 0x123896)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x107607262)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee19c23827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2bc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd55a3246)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb5d64234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16224447889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61b43582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2dc578a7)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x18628c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12789e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1e61cc29833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfcdf23e2)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xea1cc32863)) (.fork (leaf 0x1762b45588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11d88a)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x85)) (.fork (leaf 0x16e27c4b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x10815d) (leaf 0xf5de4258)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe75c7250)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ea1d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xcdd94242)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x102dfe260)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x20230440841)) (.fork (leaf 0x1d22c454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e43b839) (leaf 0x142854))) (.fork (.fork (leaf 0x10714b) (leaf 0xd8daa248)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1de39c71867)) (.fork (leaf 0x1021c436831) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb9d6c236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf1ddc256)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x116a2b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13623c45883) (leaf 0x14585a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xe45c124e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc9d8c240)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xffdf825e)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21a432829) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdf5b724c)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc31833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc2d7e23c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x73066)) (.fork (leaf 0x1b22644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea5cd252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc758cf)) (.fork (leaf 0xea1942a835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101147) (leaf 0xd1d9c244)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x105603262)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x106a0b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb7d68236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a22c448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61bc3582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac568ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19226444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x104151) (leaf 0xe35bf24e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf625e)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023e440879)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x102a03) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x5b036)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac738e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x129822)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21d42a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x122814)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x103e00260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xd219c32829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4778ed)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12589a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbcd722e2)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa25449815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf3de0258)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba354668c5)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19a2444688b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe5dc4250)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x102145) (leaf 0xcbd9031e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xde13c1780f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1308b0)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61bc3686b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14622c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe05b924c)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc4581300)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62744d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11a804)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x11018f) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a8a4)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23bc678af)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123816)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x106e06262)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd5da4346)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3b472865)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb6d66234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a224446889) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61b43584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe2dbe24e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc758723e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12f8ae)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf61cc3583b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61ec3b873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbfd782ee)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x87)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12d8aa)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d639471863)) (.fork (leaf 0xe21b43282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10f18d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe7dc8250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21d432855) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xced96242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1035ff260)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1101ef)) (.fork (leaf 0x1021e434839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd9dac248)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1de39c63867)) (.fork (leaf 0x1021c434831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbbd702de)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x102159) (leaf 0x12c828)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d61ec3584b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15626c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10c153) (leaf 0x128820)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21d439835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xcad8e240)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1005f93f0)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 11 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043f871) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdfdb824c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc29833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f2fc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfb5ef25c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e639c718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb2d5e2ba)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeb5cf252)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x107147) (leaf 0xd259d338)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105e04406)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43b869) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd7da8248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x108a0f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb8d6a236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x110a1f)) (.fork (leaf 0x13625449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf0dda256)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61ac3184b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac578ab)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe3dc024e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x120810)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xff5f725e)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x110619268))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e638c59873)) (.fork (leaf 0x104a07) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12689c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x6a054)) (.fork (leaf 0x1b22644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf8dea25a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe95cb252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1d432835) (leaf 0x140850))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd0d9a244)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbdd742e6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2644b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf4de2258)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b43582d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be35c678c7)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3545a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe65c5388)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xea1cc32855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x105145) (leaf 0x121892)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xba1540e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1025fd260)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61b435863) (leaf 0x13583a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba36c4e89b)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14624c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31853) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfc5f13e0)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x1de1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb4d62234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x11518f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd45a1246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1328b4)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec45b950039f622dc2800cfb116dd3ffe7e48b669ffb3ecc58a4ffb9f662c4a7fccfb316213fde7d98b0e9feb3efc5794fb99f722b8a7f9cfb915c13eee7dd8ad49f5f3eec5694fc3958a3f0c7d78ab69fe33f0c5594fef934e1d8a7f6c9a70aed3fae4d385749fd3268c2b14fe7934a0bc27f2c9a505dd3f8e4d282ec9fc3269409f4fdf934a02427eec9b312de3f6e3ae889c9fb3210c40f4fd7993a327c7eac76113613f4e63f8f8f19013f4636286c70d921b2c7c387cb0f9e27027e7c1ad13513f364d28fa902793eae48088ff13523e9602589ac9f4f01ec0394fb590f221ec7c14fb196d63e345b64fad97122e2c7d4cfa90c0618144d5813b13653ea64d48137027226ac30389b29f6f2de44fb8b7a9f8f2e5c7ca8b989f972d645ab89ef165d3ef606b8b429f933f245a98b431f7a3f247e08fb316a63f2c5828b15164e3f247d98fbf16a63f2c5aa8b3b167a2cbc5918b131f8e2c0a7decb1913da2c6a7e5cb4315f6279c57e4fc99f923f2c7d98b171f822c247de8af91f722ba47db8fa91f5a3ec47da8fa71f4a38ec71c8a789f4b3e945434fa79f4e2a527dacfb5153d3ec67d88aac9f5b3eb455e4fa99f522b327dbcfb715b53f2e7d98fc11f7e3ee47dd8b2b165a2c6458d8b15160a2c1c57d8af515c62b547e58faf1f562ad455b8ab1154a3c4c5514fcb958a038455f4fc99f663f047df8b3f16822cbc7e28b27162a2c1c7e3caf315d627845764fc5965e2c644f58b1a9f873f0c5508f8915453f0e7d58aa49f672c2c7c98b0c9f833efc7de8af69f7f3efc7e08fb31f5e3eac5638ac915822ad455b8ab1154a3c445514fc19f762b5a7dfcfb915c93ef67de8fbb1f6e2b627decfb915cd3eee5678f9115a13ee656e8f8b15bd3ede7d48fb315953ea67d68fa915753eb67d88fad15553ec67da8fb115393ed67da8fb71c7238dc53b4fb79f4a2a127dacfa715253ece7d48faf15713ea67d68fa915513eb67d88fad15353ec67d88fb31c6e38d453a4fb39f4a2a0a7d8cfa715213ebe7d48fab154d3ea67d68fa915313eb67d68faf1c6a38cc5394faf9f4a2a027d6cfa7151d3eae7d48a971f563eb47188e2f14dd3eb67d28a7c9f573e9c5454fa99f523eac7198e3114e13eae7d28a7e9f532a347d3c9a515113e964d08a7a9f470024517800a9f430024516800a9f3f0024515800a9f3b0024514800a9f37002450f800a9f330024509800a9f2f00144e880069f2b00144e780069f2700144e680069f2300144e580069f1f00044e480029f1b00044e380029f1700044e280029f1300044e180029f0f269c4d189bc9f0b26944d089ba9f07268c4d389b89f0326844d289b69eff002c4cf80089efb002c4ce80089ef726640054f79932e002a7bbc99300153dd64c8800a9ee726240054f71930e002a7b7c92100153db648f800a9ed724740054f699236002a7b3c85700153d9642a800a9ec71ddc0034f618eea001a7afc773000d3d763b880069eb71dbc0034f598eda001a7abc76b000d3d563b480069ea71d9c0034f518e6a000a7a7c73300053d36397800a9e971cb40054f498c2a001a7a3c613000d3d1630880069e87183c0034f418c1a001a79fc60b000d3cf630480069e7717640014f398bae000a79bc5b5000d3cd62d980069e6716c40034f318b5e001a797c5ad000d3cb62d580069e5716440014f298b1e000a793c58d00053c962c580069e4716240034f218b0e001a78fc585000d3c762c180069e3716040034f198aae000a78bc55500053c562a980029e2715440014f118a9e000a787c0070a9a0012786c0070a960012785c0070a920012784c0070a8e0012783c0070a8a0012782c0030a860002781c0030a820002780c0030a7e000277fc0030a7a000277ec0030a76000277dc0030a72000277cc0090a6e002a77bc53100113bd628c80089de7145c0044ef18a2a0022777c51300113bb628880089dd7143c0044ee9892e0022773c49500113b9624980089dc712440044ee1876e002276fc3b500113b761d980089db70ec40044ed98616001276bc30900093b5618380049da70c140024ed186060012767c30100093b3617f80049d970bf40024ec985f60012763c2f900093b1616580009d870b240004ec1858e000275fc2c500013af616180009d770b040004eb9857a002275bc2bb00113ad615c80089d670adc0044eb1856a0022757c15500093ab60a980049d5705440024ea9829e0012753c14d00093a960a580049d4705240024ea1828e001274fc14500093a760a180049d37042c0004e998212000274bc10700013a5608280009d2702b40024e9181560012747c0a900093a3605380049d1702940024e8981460012743c0a100093a1604f80049d0702740024e818136001273fc071000139f603780009cf701b40004e7980d6000273bc069000139d603380009ce701940004e7180c20012737c05f000939b602e80049cd7016c0024e6980b20012733c0570009399602a80049cc7014c0024e6180a2001272fc02f0001397601680009cb700ac0004e598052000272bc027000139560028025000d394e0028023000d39460028021000d393e002801f000d3936002801d000d392e002801b000d392600080170005391e00080150005391600080130005390e000801100053906000800f000538fe000800d0005) (ReplayFast.packedGroup 6 0x18ac7c14fb1882e421a7d6c9ab0bf21b1c35d4fc791b6219c8b74fb799de0d1c678519fa33e3edc7e38fad200e2e1c7d88ffd1ff63f247df8fc11f662d9c5ab8b6916323f147de8b1916ae02fc5754fbd95e62c1c7de8b1916ae035457d4fbd962a2c0c5898b2916763ef45a74ffb9ff62c8c7ff8fcb166d3ff67ff8fcb1ffa2cec5a88fc916d13ede7eb8bb0a33f2f0c5e0919f1f6e2eca8cfd0071706403c80b8fbb9fae2eba803d0071f763ee45a8919f1ffa2cf27ddcb651f722d2c5a18b6316b227c45ab4fb9a33e2ce459b8fc523433fe458f519f9ff23fec5924ff99ff2467c8d08fb91f7646747e151a1a3262bc28cfd1851601467655f91251581466e6388f9918e546666558f971959446e6b8911b1add465e6e888e31ba542b68568dfd09c637ea856d0ad13693fd670e8fa11c3d46567128fa31c4d3ff67fd8b291ffa46147e08b049ff73fec8ca91931fe946568c28b02a3272bac0438aec9faf2e9431d8ba6a32326c48c88c9f193a3f5c17589b2a32326b464e875f193d463e11989aaa31b0ee4831518b9356180438f86bea31304ac0dd81b4a30f26a40df803f209d461657d906915f9460e6748cfd19fe33bc6788ce31436336283bc9ab0c021c7c83b5181935206b474f81b0a2ff3e4c7c25165a2ca26d28becdb5085e36da8bdcfa920d21ad4119517993660eec20e840aa2ef1fac4d7517583aa26fa8b9c931136945c611e89aaa2df233c52788d4a2db132c4da516b936a25bc4368930a2d3218c4328f82a2cf07640ed8f80a2cb252442d8938a2c71d74403516193c6080a8afc1190376068a8aec241023208128adc4eb048a08028acc1db00e54496892804d1351455e23183c307dd45561de83f122a7106420d8f84a2a302e405d8f80a29f0f641eb8f80a29b117c23289bea29726b419889d9066945263e487d31f0d451e4d787491062252489f5145935e1fa452e87eaa28726cc7508eaf081945060e1864b135144fe3f289aea27b137c1e084d09ec726c44038f630ff944ee120823aa27308cc11c8ea1226f090c7c25135810a0322899cdb5116636da898c8db119d44be0ff89dd040544b608d9086a257198c4d451298836046c1fa5127882227f42055125809e15c44d651238b8e207a890c9a9135a433423e90b1065606b47648e9f1f09447e4b78973136641844d550ad9bf637f4856894f135d4476390868b0df5446e42489b0a233206c40b8f86a22f21e446751158eb226ca889c9fb0365444636c89c0a21f22d445c89c0a21b20044d8510b90e221bc7c15109865e26b2883cbdf17e9441661482471855440e39f87eaa2031d147c350ff900e28e440050fd8fda26ba83fc3c120fd43ee3ae890f2105430e1dd90c2a1f3201c51d8804a1ef10d44df50f59352424c4fe904ea1e7228453088a4a1e30a8407750ef8bca176a876cde51f3a379a7b1cf311ec543ae1e084cea1d336d46db88bd117e3e1a873c2a501dd43967c387450fd9438e4f280e8a1c3187446950df9a22349286ec97d1361436e6bd8f9b1af9432e70390caa1b30a8407450d7943a133286ac6c11355434e1e084c6a1a3123c17b50cf8b7e1bea866c9ad08fa0cba853d0a71c21432e8538e0ea16b42d44d750c99f3e2702863c8ad11562702862c96b12c2270285dc3bb2175430e26f84cea183133c50584c4a17f228c4d950a992de42a284fd09f135542f633f85daa17726d4280907ea13b25f484e50b9891e050285bc5bf104942d61be8a1506fd42ce48488d0a16326a423e904ea15f36d420e8db6a15b37ec27a8dfca1571ecc51a87b0a1531d743fe50a79c163e7c70650a588ea26ca851c6950d263e0a850d0471261427e4b8909d8c021ada79bcf371f0d426e348868f1f0542667d4822120cd425e00c8092a12b187446b5093836e26a2848c9ab0d82296435c508f8f721eec4e04fe59fca42367ea89b2a0cf419c4d5508b92c625b44e050898eaa1eaa843c3f3142a0fd283fc9b503ba41fa7b1cf631f0d421609a84770371420e3d589aca103189437e5027a04e26ba83fc4e1099941f64d990471fb941ee4218828a0f31c9437c507793561a2c4b886b6a0eb238430e907392122342838c9ad20da285c197506f91f224344e0506d866626b2835c68b136941a604789ab0b5226c2833c68b20bd419626489b49fbf26ac4d885a91fbd418e1f783f71d5210647c25061935204d423b8fcea0bf26ac4b986b6a0bb3e3434285e30bb5416e09a8406a0b326d43429057929a24ca82acf8d0bc618842ed505393621d643fe5051900a298c401504f836226a2826c94711de2652825c7ad14c21ec2824c08504f60332823c87510ee3e0a822c7bd0f6e3e1a821c96f136941064208845138140fe2818983135540ee406903aa07b20cc41689c0a04f409c3f4903b90223e1a81cc9ab0a0240de0468232a06b17f443b85daa06703c40798f84a063257c4a684cca05f26ac11e89ff047140b604689ab205725cc4d850298f5e26b2813c9af0fca3d6c3f45025869e0d347c0502387522092810ce2d1c793f4e7e98c8aa03f3f4c644501d9fa6321a80dcfd3190940667e98c829f8f3f1c5d150179f8e2e8280acfc7173d404e7e38b9ca0233f1c5cd4fad9f5a2e52807cfad172540367d68b90a0173eb45c750099f5a2e327d8cfb116ed401e7d88b74a00b)) (q (ReplayFast.packedGroup 6 0x31447e952dd984e30ea96dcc2518754b666138c3ca5af2ff4607519fa33e2fb296ad19f17d53fe65a39010a00f401c7fc8b20a00f2c7459a50219c2a4082802ce132041403e70a8e18a02f384c70c52d3a5a62f527ddd2d317a5467e969919f17ad404e8098bbaa5a74b4c7dd9017201e40148038b84a5a7404c5df52d1a0262ef2810ce172041429e70490a6a15b37e485652cf9bee42b28f3cdf523cd4b366f991e6a1db373c87652cb9b9a43b28cecdcb2339446e6e4919c9fe3371c7f84faf9ada3eba7f9cd6b1fe5436e6b490db223635d286dd0db1b014b2669692c79a2e4b1668392c399e64b0666e9191a39a331a801cc9b2005402e64c900aa01b325c8065199992640528e6d019239a46646489191194146668cc8caea39b32e465d4fd398c23f4a80fcc5f203d407662e901ca337316480d5019a57e40648cd8c57239a319a8cdd19b18e94afe62092bd985a4aee60b92b998024ade5f992b597ba40065e490099fae2ed2808cb5d23093f5e8cb8fd7202240245be8b5b20013f5e7eb8ba8a32f2d147facb1d16613fde5588ff6a32b2abc7fb5021a04246547fa8e22a32b46547155021a042465c7fa8e20a32f465471450eda1da378c8cb8dd8a1db43b46f6519da33a37848cb8dd6a33b43b46f54ff19fe2377c8cb8dd49fe343b46f44faf9f5e446c6bc4fafa1b636127f9cff3223635da7f9d0db1b05464e8c9911b1ae5464e86d8d7ea007400c8c991911951464e8cc8cb6a00732e4661500ba016400c8c88ca6a007466465a500b99723302806d00d20164644652500ba33232ca806ccb9197d405680a900d2322328a806d1991961405665c8cbc9fa73f4c80a91cd18dd40568cd8c7ca03f407c80a91cd18d940568cd8c7aa03b407480a91cd18d540568cd8c78a037406c80a91cd18d140568cd8c76a027404c80a900517024032809cfd7175946168c290132016400c5bf51859fae2eaa7fbcff7230a464c7f98faf1fe24672959c86b0bce1a1491452b1875226b442889b0a55f138427b8934a27344e44d551599f1602348ac52ad9f1a05bc097810ca55709e408f8202a5533e3c3ab8736a54f3e2c2cd8592a54b3e2c03c8072a547238446852a18e4a470294fcf8d077e0454086529d9f1602c40468072a2c3090408c916122b943ae4da84df21d543be7c690eea25b106c896513b935604a489d529b9f1a05b4098810c9f473e8c4cd50fba1f626b294cc96f136625cc4ba905b13554a5e7e182aea52b26d44a58869126540d67c69034a52720845208828a5233b3c76b83f2a51f3e5420d812b0376046c0ab528d833e27cc0d0528b936a133c50784c8a1c7438c07650aba15626b2944cf93015d4a1e26689b4a50b13144da5283899e26d2940c407136549fe35f89aaa4fb1aec4d5527b8d7a26aa93cc6b913553e667cc8730a4ef199c4d4527586f226ba939cf8f0e6d49c644f89b2a4df229c4d9526d914226ca935cf9f131549a67cb8778a4cf22744d95265914a26ca931c7ab135949867d08532a4bf1fac4d7525d8ffe26c292dc807136149663f389ae9fc33ea47f052579f1e0b3292ac7e9135d412e82589aca4a71ecc4d652518f6226b2927c7ad135949367c6810ca4970ddc4d7524986f626ba923c37d135d49161c089aea4870dfc4d752419f2a185a91fcf8b00e548f67c48030a47706cc4d45239881226ca91bc411136548d620789b2a46710344d952319f2a055a917cf9d093148b60d789a8a4573e4403152299f1a176a913c2371355489611c89aaa44708d44d552219f320afa90fc23b1355487619689aca4373e844ca5219866a26b290bc32b1359485640189b0a4271ff44d85211926e26d2907cfa31335483649889b4a41724e44da5209926a26d2903c9331369468626389b4a0a341444d852039f16164a7dccfa30a69481620f8423137d4016802920516c22d6407c8b56a40b48147dc920323422cd458e8ff7230a464c7f98faf233a3fc455789d5156148167dc8b2f16664684901cb19016e2c6a900c1d723ff0a7413b51fd9a7e44646a051fb8dee293437d51f9861a0c3c7c051f7936a25c43459172a3eb26a40b7812f1f9d47ce0e281aea3e326a409481bb212547be5ec866917b547b61e28f80a10b39c47329084a3d73e242b68558a3d32404466519da33a2b0a856d0ad1c01479e8568dfe9f733ee45a65193a3262bba8c2d18515fd47964d78749107e1f928f1c665135147866ed8ddd23ba121c4d951df840227e410251dd9bb6240c6ee51db98521b3461551d99a7e204c6a051d798521b4c61551d58ba6039a8e9c8391041474633781d31f0e473e7cb8f84a39b31947e18c62a39730dc61c8c29185630745088c14a39333bc3df8cf0a38f1adc4d551c5819227a406351c38e4a1bd28e0c5c50de946fe38386f6a37b11fc4d6891108f226ca8ddc135081d3a5e74b8e951f9d46e64d5823b231e103c7429152a36f237446751b5836a26a28d9cfc30e3e26a4242804b1f9d46c6099813113561c7c4d451af928e25044e051ad921223328d5c80f101627028d4c9ab047e08ea8d3c47d02be116a8d2c55d0f11468e4c685649f870ab439489a89fff07e40fb8f80a18343044da4fbd935218048954fc5824244ba7d9c38d102626ba7e0c33113593efe31b86391f053f2620589b29ff73e242ac4ffd8c66) (q (ReplayFast.packedGroup 6 0x517e6de8dbf215e368c6d4545d8e7649caa2dc085285d51666d48db8a8af3ea493f545598521b5c6155453825648d2a28c4ed24c1513e9e99126a30b34746998d469f97168c8e35007a00e3f2c8c24ff7807215840645195a32a00e47fb544d999a338aa25cbd90ce62f6aa24c15b2889399e0668e670191511e5ec81c317b551167c2934d006e4e5a9edd3db13594f164d687bd27894fc67da93f09e8f26a42fb92651e8e49da87fd0ff1361510e4d98fc9142e48d2a20cd971b5150fe36d8f86a87b26bc3a589a105b150ee4719428a80350044d45439a02e40129ffc9a91f7a18049ff543797b219bc5ed543597fe301a7a2c9a9135617d493b8f4521a950ce4d489ab0bea49fc7a29276a86300d49cb542f823e07f2a16c879284950ae61486db185550a608f83f49e7b49ec79e91c69f4724147d1542791c2233a79ad0fd1e6a44faa12c73f24e5508e24489a8a8430a4c15193d2a83f1d2c790541d83da07bc7c0541b83c2078c7c0541981164a22814c9ad249e297c814541797b219ac5ed5415807e48b2a09c9b31b4a42bc97c8dad1b7a4f52a08cc8d05ae323aa07c96f0a0e26caa06c2d31f01502e81980cea813358c9a28d64a80f32343a58c8ea7a7105c9e95405a4b63cc490954038bba48a2a00c60112023ef49ffcf1d24ed4fb636293eca7fb28cc3c753fb93561b1c9d153f99d7a490a9fbc5991f054fd65ac8b570202040c7c253f3a4523e0a9f8cf830bbe48a29f7c2a101c94fb636589c0a7d734dc6a553e980ea48fa9f3cd4b1ab54f962d28f82a7c70ba492b53e1935a26c43a8925b1ebe494a9efc9ad208a3e1c3a89252a78b4f144d653dd8b4a471a9edc75d11fe494a9eccfb31f094f5e6ed84891bb94f56980911b214e4b3480b90cb20094f4e20a89bea7a31d543a0886324e54f3e3648f86a77b4ef44d953cd91c2187448088d0a797301c60e53c5a78a297c9e553c98abe4f229e5c9ad0ad6242481453c991c24f1e3c58a5b0f194f164d6856b1212493a9e1c77b21554f062b790faa77f16743f753bd882a11c491a53bb8d92168493d53b98ab63fea9dbc9ab0bea1b1c93f4f499e923cfc93f53b591b64ece3a48f218f123c843c850e5935e409c81d859d21c94ec681d8f870e8a497a9d7c4e523414eb623191a6a75711b422d53a9843608747e751e5935e25748f253a7a44e27ec91253a59f064e447fd53a38bf249fa9d0cf6d1ede23429cfc8f3273b236446a539b8e0e4e6630c8700a6cb137c9b25397833e27d40d2533da08a1b5499e53958c6205a437a53938dea292437d53918c5a18a47c1538f82ca3e02879d0f313654e3614d8276a717188c30f8f82a71315747fd5387877e0ef47c05385806a44d29c1c87d136a0f5443989b2a703044c9bfc13124994df6317890911994dee4d7859912ba4de2877c61f21dd4de64d78749266d4dde4178837218d4dd642e885f1f054dce3a09272a6e31c1c3128700a6df4354523927aa6db13d426f9208a6d739a473680cea6d33e048b392aca6cf22bc4588f86a22726a4889904ea6cb13d490353638c4a237446b51ed878647b289ac28522694d8614a82a7137d430e86189b4a6bf26d427281eb22d94d760fa81f31f014d6e4da84e103d246829acc28500f203229abc2d324ad4d5613e828f0df54d4e097924ca6a30f4c1e88f80a69f066c500819ca69b06ec0df8f84a697021493a5349853609f40ad8276a24f449c4d951b78c4a46da9a3c17524794d161ce883f135d4d0e5188039107620c40649341810a26ba99fc86910d63e0a99ed08f0d9e411299dc86926731d549395337935e20c489f53358c321c1c37e53338c5a172437a504d84b607ea7d0c8371f421c54826533181a2277c065532f82664a02996c08101994cae6ca8daaa65336546d351939b16359c8c953279a863552992cd191a694c8e68c8d2ea64333d468452b79992337a8ccccc919c9466e8cd9198a57f30bc6215019985e312280ad2b51831406e6018c18a323300c60f5001a0022fd27ebcfd717a14b165db8bd0a58f3f5c5e552c9976e2f2a961d2c325923512961d2c3258e34c2961d2c3258a346a961d2c12586342a960d1cd258233da8e6d1cd232233828e6d1cd2036405480c8c94a39b4734665501ba57a406c95f8c5aa57b4aec95e8c44a5774ae495d8c30a5734ad495c8c1aa56b4ad495b8c04a56b400495a8bf6a63f3e3c4d687570f661df439b5001a01240045f0531d9c9a393c7c89033008203b418b8062a0133f5c8048bcc9f4f3e2c72290251f4d3f5e8088fd717714c6e95883aaa3a319ac0e591d0a17b18a442f8f8d0bfa179c85e5099a0d23f0c84c53198e2a3e8441e88ef12b6265298bc8530afd4c564c28764a627263c48b5311931e15ea987c98f0fad4c364c68718a6170acc04c5309875e025a983c48f06254c1628582dea60714bc1a550ad8a5e0bd27fac52f0561465e29583969ff314ac16d5007a00e3fe28c2d007168e46148cb8b5ea023401c8088ff5169143b687690aca5974b2c85652cfa1da4b3a980d2cb259d4bfe6d98dc2a5fb36c46e152fb9b66370297ccdb11b814bde6c88da0a5eb36446cf52f39abe3eba978cd3d1aa14bbe69d8d50a5db34f46a752eb9a76353a974cd111a4d4b9e6758d00a5cb33b468052e399da340a970d00319a93f4e6278fd2a5bf) (ReplayFast.packedGroup 6 0x51d2ac4ce950c4a1be437b91b1125e1a2c4d989ab255a26a44809474ab0f238446b55839d323a54ac155859d323a54ac087070e1a560ea8481a31d3e55caac0c28b03f93ac64708788a3531a0c34589ab235208fc7588200aaff3f0c1529079a9ce4e4a7eec90f1fb9458e4219162a23b44744d592ad1352186483c5569903e4ac442189ad2212557c0209568aaef26fc4d88ee11db60e147c2881f108626b40209108aaeb1d643ad9236aaf720ec4189274aafb1c1c3418e951f1a54441b4957d0d063e34aaa89a9026226ccabd89a91f8600fc8278e712aea207c9589576aaf755ec9c9557d93564ab4a8689a9136647ecabdc5c90b8e55e67c190470eb249caabbc843221155d62df85cb26d555ce74a8f8513623b4476c956d07e155c60918125135255544d5556f8b7e172c07980d0aadb3a547d4894b0d06554c49d885b136646c4099813120be26ac4d485a526664cfaab5c7090b9603ccaa855699d963e12ab3c7532219559601f9563854a3f3aaafc9ad1f82276490c555d82ca04541f7894b2aba557c49d55618e3e4ccaaafc1652aa626c2aaed24d1f523e34495886910b626cc8d8950d0262471c4d589a9136216949998f82aaa725cc4b79552aab7216caacc96f1275555e8fd86fb1f86424aaaac71f2669554e4d9950d1355554638680370195553e8fd86fb13523f0c0df81a11d2a46d2aa6c1210341552e383870d033d433e86794131f86413aaa4c12702ca4932741c0e91d060392aa3c0eb21c6022c0209152aa8b18bc4d455438f223c847af8f86aa8326d4a829208aa7f40cc211952eaa7b25c4906553b81923a2406553ab88ba4eaaa9ccbd917b6072c0e98f84aa6f0674752819eaa6b20e4411553383fa3a9c10055319f5218047e4552f81ea03dc4df50d3936a137c869552d9d1e3a240fd535f82ce0672850c9b512e24282a95c9b52a560f649af914eaa5726d42729287250607a4812535fa04a4d7aa94c39d1051549e3af82eb13595496a489010a8c71384a3155239f861c7c90f552189ca49d2a8fc84b0b8a207aa8ec83b256220a283cc5c520f1546e4d4812b037648ea8c9d33f26e54bce4d688fb0f7640a2a09c5bf23f5404e8ee8bc713522ecca239013179e2f8a8f0d1e128254f568f093d4a59747849655409a8124bca9ebd3d72812464a7f8d1e11fe1436ea0490daa5a34774968519ba80e466a806d40720194aee8ee919525763122805d40720154b86a0392e09f7747747dd5519a3ba404a7ebd19523ba3f5a969d1dd25a547368ee9407232a473280ad1dd232a405295cd1dd232a4ae2960d19523ba501c9608d08a58f46548ee92c6a57b47748ca92bcaa2f46548ee92bb188540068ee9195200140268ee9195201140468ee91952021401e8ee9195200d4ad68ee9195256a307a96bd2d525ad4c068f09300a1db478487652cfa3c24b3a8ced1e12339446e8f0911aa5ef4f5c97b52f5a7ae4bd27f9d4091fe53ebea048d611f5d54569eb8d8caa274f5c6c755118e960b5c4d7550f81e600dc068550d82664932a85cf8522a60b541f85509833a39a40d1550782da05c47c05505a81e26c2a81c9b32a0304d490f54ff82f205ec7c054fda20a30daa7dc6e10dbe3e1aa7cc27d02d20672a7bc0cf13a6033292cd25914b64952a7ac47702623f3aa79ced11f0953c69168a03212553be614825b185542063459080a9db24044d954eb935e0214279924aa9d326d434589732419539e34589aaa9cb26c44b994e38b424432a70c9ab12e2180493f54df96b217545ab54dd9b6a36dc46088c52081536e41a85bd1041536614280c8a9af210c41554d5810a021c89f54d390622082a68c0cb13ba033aa67c07f04860812a66c1352369516e279945aa997336c67f94c999c6331466654c7a7ae50246c98cdb199e338c67f8d0f1a4234dc6a58d5b1fe6363c6cd94c31b2e363486d8d571a8e34cc68e8d0d298b33ec66292b6a98747846d7945f25fe4b3c88d94b9a14e4b3486594b8a98313840f2912ea97f49e452891c69f971c843448fcaa97b3efc46654bb916610a44d9541188fa12348cfc8db11a94b568ee92d5233e511c5e2519f9f76467a9ebcd87270636228eecb7902422dea8f0d1e1135a47744d98ddd27ae51daa03d407282226baa5cce1b20414ec69d889aea96f3a0c74080cca96b05a4a59c47508b552c6822914920e152be05d827d006a0322a56d1ef176552ae23a9280a95300d423194a7823e0672a52c16728f9528e01e80332479528666d8ce2a93f122423b88d0a93b0e641cd89bea93720ec9495499a70a506aa4bc97110da24eaa4ac48908ee2352a49c7390e9e49caa48cb5901f22d5aa47c41b0832454c819803326613d5e7ab9264a91b3ca47898f82a91702f441053dd935626a4a00860127ba3ff2a44cf83221617fc82a541f9062507a9ddd3bb1355521e023947ca90b218449d548392e6260c94154819ebe3d5492d547f9212498aa3ec035247951ee4da8973241151e623b845aa877236ca1d5477921226a2a3ac8e1212951ce465920ca8e31d74454546f85a651b27acc78b1eb21e229f8cf831ffa17bc9f8546d85ce495aa35cf5f1eaa4432a34ced907263e127abcf5724cd519e7568f84a7fb4ff43c85465867a3e12a31c50109a1518622e89be9f4725b47d153e1a4264f8492d8f311f0d)))) (q (q (ReplayFast.packedGroup 6 0x54240d18e9f1f0a3ae44188820ab3707f4acd945b010e451c1f75079a3f61bec4d491b1024626cc42d83f507de3b4c7c2934d006e0682a40c5c90b8e3e0a75cc9af05aa5662a9fc165249a3ea42318f8d0b9617142e485c7208e3e0c99f89b31ea244a41fa83ef26fe54348d89153082a54fcacd89a9135649fc9db94bf1f2200dca848f2f20d23e1c0d08eb91cc64f4c07692b1074a52048554fcb925e24ac493954f0a4e146c290849f096a129c25d84b91f9641e48818087223a021c2e38599248e20ec410511da08e26cc8df911d26fe26a283cd0790b8e480cac689a913624ab4aa45079a2061c1c7c68f83208e3d444d9907926fe26a4aaa9335223a3f0c8d8881d1d32463a83cc6f70c4e41e27e5cfcb2ae65674ad3955caae747ecab9808529a626ba7e5cf8d13524dfc4d988751f963e0c9c585c90dee534c9a09572ab4f021404393369f9726a40b7924d1f524ab44d585c71f96207c9c98fc32b4e41a49018087237e2082ad3d2b11362210c4d6804b2aeb03944f480e6aa9316944d54e99a0d2484a9bfc16f26fd46fe41d8831248d440e2e49102a23b1c1c88e91fb2aaa4cd42e585c913563f0c823933f136620a4a8692b1088626c41fa884308361054a9f95471359567e0e393d2ab2f210c90955a19362568425c84a72a9e3e34acb85c90b8e3e0c25a849f2b3a567c4d684bb24e646fc3ac874d0eb63ea474a8e9913665524aa9950d08ea46c44d5957520ce1a2c76985a124fe3e147c88f870d8e1b5c89755a18972129caa78f8d2b2e17242e38f83096a127cace959f135a12ecacc95a11362569c8df87591f523a644d9950d2362419c3fd88311051569e25c849f2a9e3e34acb85c90b8e3e0cace9272ab4b1a2cad1c973127556867c68f832b3e26b474a91bf24e542968de8475136625bc93751bf936246fc3ac90a4ab3f49cc3aa89b0ab3b17247c685c71f06544439f9598ab3755740428087135e1d2c99b5599935e49144ef9248ab2f553c24f84b92b2e0214a699577248d565ea6989aea2073bfc77d9102ab2b46c40989333135155a602590ccaaef20ec4105591936649bc522926caa9f553cac889af10622082997c9a9265e564e4d689a9008611f48848e7121613ade02090e29fab26cc884906d237a3f5493351038e0e4e2c37b4edb8d06253449d5565aaca26a2770c68b12e224ea83cd24d2a1a46c483c554fab2226bc7c685c90b8e3e0caa790470e7e49cc3ac89b0a22b0104076554faa9e149cac8851b0a42127c25a84a70976118c4d985c91f1a171c7c189af222a4cfc4a48ee11d2a3a6409989ab0d1624ecaa989b0a22b26cc2e285bf0b9644540438edb0d06440c74a8e99024e46c409883f513523b647789153082a4cd4819950929ee0a0c75b5103822e059492651158b923e342e38f83135e445488155238dae49fa770c9af0e8626c48df92729d6f3b744df4edb93663924722811707ea0fbc0fe8ed91de2454c20d8415050240cc4df8edb1dba5344730943d01da438c16e90971fbd445640989b0aa9f56442e48f8d0b8e3e0c4d889af0e7e20c483d8813135a43f423a89272a9d440e4d788312205561608b81fcaa9f502c4d955839f223e1aaa4c9b3024e49347548fc8ab23127c25a84bb08c6564422595490b923e342e38f832b063a54aa78741232656144d8554f87de0fd4a8883fb1366411caa7558382264932aa4d5910896118c0428527093e12d425d955d2a92560c4d4847d135a3f644d8554982264932aa7c9b128171d649395585a6761d6485289acab071a0c8fd958d0e1a560aac8c463010a149c28d8521093e12d425384bb0972564422a9584aae71c1c08b9580a1f7210c87d557190d24dca8dfc759237d489e4d5921f13ca489aab6c9a92476275c8da558593625614aae81132b121a0c926956d2ae20fbcab983692b1e4e4cac68fc3230d5616ac285bf0b965574089924d2ada560c1f783f513a60da47688ea328155616410883b106249d476881132aba1a0c926956d2b0656141fa89d31d46553c7c2511d8b8a4472ac7c5cb01e653daaaec1132afb0a140fe5591ab2255f40b289b10d0655741b48ed12a22563c7c685bf0b9617242e394f71f063ed481992730226552488a558fab1e561475b558f903e3f644d692b102ca1bec8fd958f1f864cbc4d4555d8d065572abec113050a07f2ac4c5bf1072208275bc11324994cbe0259120ab1f39340b28fd90df647ecaa7958f135a3f0c73090b0ab2356449978eb70e0e045cac04eb7ab2217247c685c71f0616fc2e285cb0c4a26c437e8fc31d6e26c40b295891d2a55b4ab883ef2afa55caac4c11524993ade75b933f2b124dca75bc9b1022e07fc0fe83ef07ea3bd475b83691da23abc7c290331dc2033c73080e901de3b6c83493d3136625bc829532f8b923e342e38f83136224bc34589ab265e4dcc93995112353045c1f7532f8eb21d6c99789b2ab131d643ad89b323624a028dfc75b2501564631295910d0646faac8d5910e26045c0fe5591ab2256248fd868b1356186437c8fc3125a26c474c91a92a46463c77a824120d2564cabb89b1103e55a442183431359564e7c28ecb1daa0e3490a884322955626ac48117249956464d4816f2b12045c9264ee1a562210c4d6804122123b841a189beab1f39c4ab4558d8d061c1c8fd558b9202) (ReplayFast.packedGroup 6 0x233a953c9b1254e171c7df56cf8b8e3efab66c67d292d5b26b6489b2a54f1a2c7df85a5023e4a9c14281fcad9748a489b8fc4aa8f03c4aa356c9890a416ab63c9ab12ce1b2c93e52d398aa0a2c62952f7a5ee4b4cb628bcea5a74b4c5f356c597b22f6c5e38a0717895b0e6da95831b6d59f6b3e9423135a23fc4d956c1a67e4fcaa86c1d9079e5432b5fc62f2bbd5af6042828503fa5aee50481faad731e349a18790a37b46f423a9264ad6f3b1c7659242ad6b3b647699242ad6720c441d91bf1da249d2b58c2e324ad416e4d9850120b55abe42c96ad9202236c46b53af936a40949d756ab82d6521ab54d5731f4d41fe83f89b4ad4f26a40af8fcead4b07040de89bead472184851893aad433e1489b80832d3f3a24b08962125115a7646a8a4b11995a6e69b8dad1a96594c88e569997664b145f18be5288e2f14964569792f2483ab4ac73f24e55a4e05b881ea71b075c9c65691ac365a3e6a38d4923b234ac991509592124252a93d52713615a364d986011202499ab45cfab1f9d5a2604281fcad0f211c40f52d989e2498296ed2dd25b230a46158c21182a2844609568584f65a0e0f28276ad0326d49038a592415403605b86f6a537045c94d551399de1f4467851b9a37226caa04d4092a253ebe7d79512a03b40748064fbb9f762f9a97bd2d317d1544ea8992f6a007544c6ce50dba1b6350c6ac500ba016501c8018cd6acff402c6695515a016334286dd0db2a293fce6ae8ff2acfb508c4d98901091a26a2890c9b11306141c4d55423890e26b448994229fab41c47ea5593ab264482b27d1692c9d592e723964aabf33c0cafc55d59dfe3becaea55d187be0f8cae854199ca65062b3dc0f32ae6033a8c9cf032325540e4da81e72a793d1e7a389b29fb73f6c4d9534b935e13cc9a555518e125542aa0c5012a8155fe150957ea81f25cc4d5896f281e540aa43c0b3290d53d60b794f4acf30ef4a37538182b24e02b3bc9b30a0246ea7d3ce3f1f4d59561869654a9133c14a44562b808a58aaad5c55d2b55560e21c9582a6ff0f3c9bf5259a4b226baa78d4f11351529605d94a4aceb19ec2ca859f24053e8e4268fa2ace726cc7648ed7081159c633f85e30c3e48a2962d2d1258959be04580eaacdb3e347c056338cf658caa5fd4bf135559ae4b7920aabd30a84af456698e92236c3c45667929a4822b32c9732411598e3419206acc326d48a791a0acbf26d429391a0acbb453c92b565b929226d2b2cc74912ba1fbab2bc3cb136543e687c89b0acab0f34a3655fdabfa366ab29cd5b1fe541664da887b20b15946024923cac9f3e0c7fe85fb0cf25902b26cfb52419592e9a8946cac8b59144da5649a6ae3e02b23c8611292482ab22c94d0cfa51eab21c5fb2c83179c914563f9eae3e1a90dc95b243558f63a994011f0d4a2e4be928b136558ee7da9639929a58de33e95a2ac6b0f1c1e48f80a517260c4b9928b077626d2b19c5992b7952267808efd0cf25222b18c0390f1158be07589d701d958b68b4916ea5eb502497a55ed823e57b2b13d627104158ae059815d28f957ee89989b2abef57dcafd89beac5340248009107288e2f12b13c4b7093a57b44f98e89022620ec03f8839018e00d48128831135d5826b0489b123b226bab12c8351049588e07589d901dd58867408e850401587e42c88ff26c558766a3961baa2a355c86d5619811626aab0bc70f2bfd5856b0686f4ac2720c441050d9809643629d3d3a7135558467468e9304013a267448e8f0401583e7298e4b13560a7489c560d8d121a1c7c1560b9ca6394472591372831582669f83931a81581e5ac80fd16ad581640f88431361580e4ab921aac030a1caffc6f914ae1bdaafed51327cf34dc9f38ff2abf733bcaf88cf0abf345a43a19272abef33c467783412beb47244d655f399de286c67855f18f7e0d144d65327a64e4f5aaf7c6190e3e1bf2af6c07f096e127414281fcabd71bec8fd8fc30e4226a4af4c04b01cd579e4d481731d3d57962e485c72215578e31b88711199578647188d4abbf1bd451e86fcabbb26ac2d086db2bb749ec521927cabb326cc20d812d28853f6e47f8fdaabaf058c0b38f80abab24047fe88ccaba73b547c255d1a2a6573e0fe8e8b040557364d58c1323b6572e60e8c32a99713cc0428206aa4b2cbca925183a306532a8c4d189135157267ec8a3f20f5571e01b81bf034d57164148a3f103d570e7da9272a83340cca0c5137848244daae0d2811d9a48d284ed09d135556fe4d585a50d22417aadec5a5240556ee8d891b2a3af30a461591d70dba2702adccf832146171c37a55b781ea03dc9029032ab6b1714ad8546188c251828e5cc392396304c60e55b390622082ad8c847103d56be0eb915aab5b4ac440f5455a8aa50ac7c355ab8c3647aa87bc835104145f66da8db722fa43daa7dcc2929f630aa846c27d033d549ea93908c9e6f3cf493d8f37221955668239558ab5355cc998559d839a07444df5573816202cc7c05583883a10dc4d98f85117a560aaa4cd4b1b7a356c6d68ff3223b544c6cd4e9f88fa3f3aacdc70b11d2486a9a0c831268246fa83cc085228d54fe4d9847725013f2e4d984772469568621388b31365553e25c84bb096a127c29385210a36553cad08117125e24ac4938fcb02ca118c926953f20f20a1cacd84630e1a)) (q (ReplayFast.packedGroup 6 0x3e1a961c12d2461478608f91e0a3bb1d64a1657a980665ea28cac8b711762702a1cc8410ff64fb493e52cda33a4b3c96690a7219650e2b7cc9b31b4636a4b7c5407a59a432a9ebc4d309b226fab14c5b9108e209aba7c7552155478627b894907dd5dd6bba900323c15d9ebb3974f2c514b4e682974f2ece4b4c9eb9407232a47749618d54a9875dd4a6154c7aeea3414a6357bdaeea47829ead77527a94c866829320a5775d3cbb392baa5d3341497450df9a0a437a7ebd74f1fad4056ba7976720294ae6ba7976725714b1eba792c6a57b5d3cbb392bcaa2f5d3cbb39516a0035d3cbb39000a0135d3c8045007ae9e401a883d767220d4ad6bb3974f25694b5ebb392d6a5ab5d9c96a8bfd1821429ebba90a6a1975dd486557bb9a0a3432bdcd76717f55edebb38bf8af6b341468757b389ee138490357b19f7e235abd7c11f09c20fe2bd6d12520515eae3ae926eaf5300ec91e57a7936a4a0c50691a0af4b0c8487157a3aeca07c48fd53cf8d8e4f3abd0c8350b7e2082bcfc11524995e7608f84e107dd5e6e14b80fb2cdd5e66092924ca58316fc38051cdaece3414ba791cd264257cc96054b9aeea4b3ca5c5797a20a304abcacc3517fe406aa5dd79129755e4e46e8625119d5e464a48085135d508ea11847711995e3ebb3974f258e511c8835019a0324072bc6c8e3119d5e2ea88924aaf1326d44a59662af0f045cb86578591b621844675783a41229a490657819db23abc7c255d39d2239bcae9577f8e925d0abbec127021e4932bbdd66713695de608f970caeef4e0c8859280abe73364af98cdaaeeb26c4bba89b31c0625fc70257759c06448470251cb9846472abb9cfa92242226ca215569aad226b2bb8cfc304ce1beabb7c4df136a13dc9b28a6d24115db6366824f13555dae12d82571f095da631a816113514d4e08a9352aecf2fbcbb28bf0a9fb26ac60a8c2129f95d9634681df13555d8e1fb89f907e55d8689b91de9cdb39b47c2575fa23a36b2870c8e121c15d7631791e8a71f05ac9c7575ba57e466abaccc29049630aababc4e104055d5614e816904fa02d42938276a99f047ca67575387821384a1454cf850a533aba8d74f168652448045525a4e63e0a956c117255945c689b9170a0235d3c8089524ae9f2c6405b8b1aae9b302460e9704ae975454673542988c650a2ba4d6a91f015d1e08f96bcae8b19fc3408f82a9bf39ac90e5011a022401ca6f8b42ae8726bc41890fcacbf079cb2f57418c6e48a2b9fd0bf14c649929afc03526bd5cf601c878eae773e1416a9062ae7303ccb8e57379cde5c72b9ac70923f55cce34191faae6340746198c46ae5f07941dd84e12b9e454ca1d5725ae4a4832922c11507dd3a3693a8e8d24895cb6099929ea03b4b4c80e519ba5a6466a80fd2d3203d4b7e96992de9fa74b4c7e951cda5a64732960d2d325815cae279811f07da28841f7572989be0eec1fb572792e619f4906513f935e253489f572594aa482ab91c9091ffa235ab90c86d11fe2352b8fc4d509b65a92930c4db24c15c7601b9330ae37448449d5719845e08a47e7538d84f24e328c1cce92305415e82b89b4ae2f012c9f75715823e09e4a0d807d03f95c4e4329640ae23047420d83f4ae1f47646955435986e472c8ed9434a78f157c9e3570d89e607f2a5dc4f7129607f2ad0d5a129763e12a19c8e310fe4e0c1f74f4593563d1451d9432ae1726ac38f960d1f0617ec86a570997b219d45ed570799de1f0c6785705a20a30cab81c4dd24c15c062b69262adff26cc9338a6524e15bf64188828adf719dcaaa56f99b7236ec8998d9326515bde7d495bead8736d46db88bf2d855bd66778cf11f6e5192b79c9492ab55bc6410869329015bbe49393369e173c2c78693b0addb1c1438889c0add717247ec56e99f2e3e1ab73c9b3295611d4b72cea3246d5b8e23a8412aa8f3aa41fb56e1a902207ab05c07f2c1552aea5589b2ad9709e4ae7560f8116583a9f8d06924f954fe4d981352a7d5a8e4218826ada7091411f89bea54f26c41a689af254e20c483d56adacfa23fc82d56d78116588a953c34d135e20c441492b129a64a9c4d68ec11d863e3cb6b886d094218bcb5696d2adaf26a402592172cfa11f4af19480a06320c49495227935609040969226a43326b490c89d91f814a9e7628ec1254e26ac4d696c9135226cc25684a1098626c41a689af1d7e3b0c7c7883129a620a4958862f206252042e4887b0d265b5c4d789492d461d249f856d7adae4a0491b92171f52106402096caa7e31fcc87e5031869a26bca6989b1106220a476284b9095a130c8188f8f290221ec76d87f321fa1d247628ec1254e26acb6489a9098612e41a689af29a602dc3178f8f136212b48188831290221ecb6e8edb12c617242e3868327e2439441492b12526128475f96e11f2218bc4d9829d04fa09dc0b488cd119e59f447192372a8e418ab70d6e111be5b7c82056e190f63afc7608ec511ae233cb3e92811f5248a40909156adbf1c0c38e86fcadbb236447a88d6adb71c0c38e8700a54f0d344d792a729a55b66677914919e1426e4d684850096485a953c5c91f1e26c44b992a7213624ec43d9480adaf11d4b3e88d111c6047c1f752a78942130c1a689af1f1e25344a48927254e5b4ab6ac5ff24515b4e75f8ec5023e0fbc8ab96d191c6) (q (ReplayFast.packedGroup 6 0x56dc07457c997b25f245ed5813a00636b48578dbd25fe604aa1cc7f9108a50e2b8ace471c7e5c52b54ce451c8e5aa2ae1ceff1e06570abffc8710cfe5ffa94dc3bf03c24a6a96fd2df20153f4e7e9900aa5c34b7c970500f9fa64b82853d0a7201d405e8539016af6b5ed497458f3af6a348abdcd7b51a413eee7dd97b8a5ef4bdcbdc501f989a407abdbcbe52f6d62d6c5a89b4b00723fcc01575583e25d52bc1d78313693c2e7878f0ab1e3210c4d692b100964422b80d701135957e677f95f8ac97390cb25558f8b7e563aa0cce512831464e77f9192b1df0ee40af846328f163b61458716a6a70f249a9564190be5902be8c6792fa15dc605b9770ae7f5cfc4d954f5a9ea26a2c75c68710be17fc8774fefaa4e3fba7f5d1251fd53f8ea938fe29fcf549c7f358e9a24a269c2b9517fa2fe5e52bc0ce932f01466e01b80f3037e00fc91552bfa57e466ac73c08b2c5d639621884332065638e88598a2a3ff07c48ff58e19062535ac00d52f300226fac6fcfbf11a1637631798bab1b726ac34485a531b31c7c84e4eb781e63adac6bc4e52d7963560f5807903f94ee62b493b8b1a701e494e4f4793521c7c4d9897d1e8d6346142942eb19f01e4ac05195a32a36dac66c4e12341632e6a58d291a6d63261709256b18f40cc07458c5851609f437b57c1936617fcbe0581b8112606a9c6c15b2719630e0ae81591f01545ea8b919ab087610c6da58c1987e607ac4bc9ab12fa1c7cc4b58bf8e3e19dc38058bda31e3a1490f57e192ee5f82c5dc71f0cee1bd2ba6cc33203145fe8bf974cb173351cc5bcd291a65407685196f2aa9334a4aa452bba5764072c5ac4df204a5e9ac59c4f7310d62c64d585ff0cf249f2c57c84327b562b68b084e52d4162ae2dd85bd1f0562a642195c4ad1b211cbf74f479e8e5a32c53c7bd0ad61ed2c52d52f2661559e4be93cf2076559aa17c4e1285d50e6a1c89aab1475f9c7c158a1ac6a5e72c4dc9b509be5e9cc4d83eeb13f441c8c8589d90865c0295fd015220a4afac4dc115204962664188828a3cf446c8f358978c0252fac4ac26904e2463ac32d86530b1473659791ccb127068c4e981a0a027404cbdb5699ad325edabddccfb2f75619646d863930c962462db872130b9623e7e186fcb11b40ccb17588b8e3e577ac44c9b51f6a598abded11d2f795dd69c183bb2cc547feaeb91feafab18bcbea517fa2fe30ca8c2cd4b19c6594c67c8faf230a5dd2865d153310d479e8768ff1214e479c80790cb2041621e1fb89f507e162161508276b107099437a5425a84a3efac40d10b119961fe7ca96f4a2ff476c60a5875b0ea466a874cdb51b6e43a421c843722fd4d4e0ac9352b0fb0a940725185af764614b0d5705ae0a26aac0ac43707ed530e6d694c325fe365c6c99133302961ee73a80c8b0f31a943539254a3831c848e05807837a601ac3bd0031b5945f68be82991d053fb68928fecb0eb60d495f56418cf25902c39c3f314460fb2ac1c8bf2b0561365d989a9178e511cc26587199c66142c37d48129a561b608f846909de0fbac35c4e9082e0fc2c34d795220a30ca8cfd67d10c2467ac33c0351f0161968b488d4b0c720c4410586184ae48c2c2fcc4b203d56866da95a11b6d617633b87090df55d5e08f9756b0b72f8cbdb585991a2299c466585782c65cb2c2ac3bb2f39614e8e88bdab0a333e4bdd584f816e534ac26d2c9220d612e0f481eb1f0161269588828b08f00e43c450f78b7643dac22ca092445610ec068db6b0831a2caef52418bf222c42f586c72481552697c8d372a9160fe0ff89f3040160f60f28c3eb077441c6045433a8662342c1cd19f11aa238c1f7583783ae4aaac1ad107203560ce6778cf12a261f344e058319fe260be8f390cab05b333c671582ba0365d6ac14ccf92f763472c13ccef067a33c2a62d4c52f754316862893aac7f4ffcb1f582597b22f6ca9c8f932f915e566049794aa9355249ea56bfaeca07740f289ab0e3e5afac0bd11d1be2605ac11d01d1812311cbcacc132b9a3074bca58219a665872c0fcc47203960768838c091839606e03b923eb03344dc10358179b5a60566de9813a23652e2c08cef1137d603e42c919ea57b4af48cd563f9e8e58fac06c43708723e12c05c85911fe467ac04d4811fb1601e141819e9f3f1c0c385954b13823e7cb5256418bfe5902c02c08b01e2439ac01c86d2b0f1894ac35801853203a2bffc5df0be65d029a9c1f326a55ff69888566aff726cc2fc88bf24e15fe67c79480afef579441057f5a9022082bf9c84310515fc605a827b240146a627091a8afdf20c441557ed92b625544e051c38e4a470c52986f8afd721b44b78edaafd34adc99057e78e7e502ab46c9b312fa26a4b1e968cacc726d44a69662afcb30a4bb68c2aafc717f482a57e18e4e483abefc6250d061bda966cda31b325be46d492ccafbb022c7c2550383ca075ca8189aaa49b045c92657db83ca1bdabecc5fb24514b366df92cca9c726c440894e2afaf25944e057d58e3e1c02be9c6250ded5f2e5e297cb13515f06be089b2afa318ac2fd9712af974b1cbe553398e86218c99c57cfa33a52e2be6c8db11ad5f2e88394ad2ecd531666d8ccf19c65312be4c66b0cde3e1aa86c1132a195f1ea82850124155f16614976b18555f0e089924caf8325f47ed57bf9f26) (ReplayFast.packedGroup 6 0x4d1c7c059b5825606e293cd27924fa295c4d559b389f613e44d599af136566c60f592a4b35f63acc97593380fe03427fbc0cd1fee40ccc998786b26f17242e39936b35b3fe4179569f80fe5a7acb2d52732ca485acd5c1e903d647e279bcf370b8a207a7e0d5270eba3f02cd4c4e107d244bacd3c37306c64682cd1c9ab0a02537e09a918eaa0326ac2809500a9631c1cba286f69e6f211c4d855cb980e572cc0f5999878266443129998b33b411ca0558c7a302631acd2c83130914da69b498c6b323149c05a9990a27704748978eaf07e96666a6985bf016e6664025951108fa20c489d868b334a20a4958999d1f860a9437e828b0e0e26c44b9990d3342138479b868b0b8e1724823940b29023e34a0196d49e6f26ccc9891f903d601e4a9991df206658bc0688e851e6d667641899a510524ac489d94d30b8e172405b99990096544423e95751d0603a483480f701ea26c4c8699273342667481984e12962171c2e484e112e61a2c823940b29023e342ff91f924fa07ac12b9638a96326ccccf84fd29625c4279bcf851e6e549ca6f593182de07a4098924ca80747e409098d4a96313e4a3059a5a2761a2c41894d30b8e172405b99990096544423e99a51f860a9437e89b112e66434c9394b10b8e17244d8990d12e61a2c025847d208e500c9589898a80720c4a889569242e549ca719695290217fcb6a94030c7e18f4c9854b1936652c49589898a963485ca5895271f2603c4b179069221a3cf44709542a963138423e999b1062012ca8892172a4e538c79b8f952e2252c447187909e6f26c48198f852c5e3e448348f37101a4432cd2d4d3227626c423e9999321a666c02599a51f2a668acd2c0b7206603a49589898b34726c4c86804b08fa668c9589898b34726c44b988312a2255d4ab4921720d2549ca71910d229240ec2af878eb33b171c2e489b109c225cc345804b03ba66741208129023a44bc4a695552ab248b47569676b33b02dc0259033333a438cb1196c9256241a4a939212a6d33b1c7678336a27720c4a6980b73332012c23e89ab054a26c4c8696d722763af41878829256255d407499a1011a40cc08e9368a27711f4ccc804b13560a94a6989b1321a666c0ee85c70b9202dc270913b0a0254144d990471db66654cce513b93560a940ee804b227640cc87192b131315b5e07896d6b33b02dc8198f8521c6588c7c892b120d266748299480b33f667c4d959a19d8e3b3c90e5639a08e58e47e296d4b33f04ac20d9442b24f1a2c99f9926b32b0904cca599d906226c42e385c9208e25bc82990512de240ec2f99402b3373b1c7679218b3331714c31599782de3e02ccac11d225d664e27c84fd300166460b982a12d09663e43095a4af63236c42c97b0b31b48245369206acdf03c4b37500d84ea4032cc5c709331316fc37b59879866407acc2c6d72dd25daacc1cfbf310166069c188ccb123401c8088b4331222cba85fd26f148e42fac6fc87931bd6476a8a991cb2ff1bcc466597dab9e3e12c2ec5b730b94dbe9b789aab2f7169c93d5979ac223e12cbbd1d72e615d465979750a9f30484a7c59759c9a392c7279444b2e733f4bda5971aeb6476ca8b596faa2e40548ed975ab2db475cbad596b8e925e72a19d433119965a63a48788a9c326cc43694e0b2cf21fc3c44f2f935226ac4d9860127fe471c797927eb2cb1e543c84f57935a33648e497e8a9c326ac4d989711352180484f94e127fe3cbe7978f56b2c750aca779852b2c31c7c14586fcb2bf5bd47c996d8a5831c7c31792c0a41f21144bd872b241d3d2646a88d10c663ed2a53c285294d3d5e9328f571e923e1acaec463023e13cc1fc50218e161bf2853d0a72041656e27b90e4a42b485452f910ca5831c24960568d8b8a5a32cacd0692c5d655e7ff9884b2ab411c77059538e1216fcc94595192de3b6c410887710ea5202ca7d7650d064a12ca6ce5b1cba438aca5c1f32e5965264d5871f0cee4eda9e0c9ad109e4f02ca3cf352a8643f2ca2c1e5310b02d4c425943acfe339ac3fd87f2db165067c8903ab22320c4c88593f83ea4a72c9ec28b2a1d49861469260a76f26ac2fa86c7276d4efe40893beb27726b482293df0ad640a29f9d39127e5645626e9914a1ab28ec86a59398b8e45a2c9bd37526e63e0ac9ac5f524fd64ce7ca9148b21f2524c87550d82ca5432c98d1490f0d64be2e485c729024dd4c96c7432815401633b93cf0d5d5eae4d9896f2f55405e80b9004a8271a0c3849412b25717dc93859298cee1c7c37f56ff8ea65bfac93c9492b4564961419330a76f435451d93b6b2475734c0f5921944a4682c42c27d02b66212c8fd00725916476673991b99fa5ee2c8ccd292645645e27280850401645626b952eb227219434385e10be25d02b83d8512f765c1c95b94fb2eb55e9618e97a4b2235bccb788759232564166629904ad234c94b4851e581a2032c998808723c9643e42d8ee0b21b210cb7e590b873253dac34cbff180e4644c34542d8eaa50b2c84cd391a955286a509850b20f2f640e78bdab20b4664c2897bb2392640e66d92b6b2033e34a40551797fe4ae4bad97972a2d63fe0fa9038b1fb20c4ba198fb946e497ac7cc28327a563de0459574a273394c0459138a6734ce47df503993560a9481c5853b0a62f62c7ac07f040d4ba64b99484a017))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf42e38fc30cbe3f3c7d48e7d21de4ac4cb29524b347252449d903f02e61bf4cd78fc309a24a9cccb89b1205a5694b7999a3136540fe81f89b0b35f07744d595a5136167be1e089b109c2468405b804b08fa6434cf692b11cf967b607292171cf23b04ccb58eb83ba612c4d58f8f290243bcc758fa9136667b417384ab250167c602584e107820a2c388870533e267bc0ba804b078211f40ee984b135626c4c8699af1d82485c9588e7cb35f26c49ad99ed136666bcc3159ef878226c40ba816f275e67bc41887490e0a1c4473e904111ae3db43c859f18e9220c446b93fd32d23db401c923d33e226c40ee89ab30c666bc79b89b2b3e346844d899f11cfa67bc820523d816648f2d07d68d1361413603f904cb38b671481959ffb3fe55d2d06ce8533ed682e09a89aab41326d4903920b2eca503ad03d02d231d68168519206b40707746095a01a1be4baabedd7652fb567fe958881ea8a7612c9d759c593666714a2959fd85563ee2cfdc1291f0954feb3289ab136626d4a9f92992f8e482434a933eb3f344dc19f96d2a07326ac15281dd009611f44d9905b05ce0b9409a90392a02665c89b81b9210a072483883a52da567de0af99f5a69a06e2cf9d6ab1f013cde05b883111da1d2423e81eb1cfa4ac479b996905ce00e4c259997247966660259998b2b74684869995ab3e340941b39786b3df2544407977eb3db26d4b2599deb3d70a948fa59e989fe0e9c7dc59e79f861c7caba94f51cf247e2c96c85d32596796b3b89aab3c720c441459d585166752cf0c94d21c9677ec2598ccb3bb3ea4b9f50ad8e7e42b49395037826253d475a923aa6b74d6ca8889b1206e26d4a6985c70b9220c49c183b9136625bccce96f122e540de9ad9037136a20c441494d30b92171c4d892932562676c4d58fb529d1676e02582a5255a55d404691f8a0af26d43419056a6d326d4341894d33195a7e89b969f1f0967664b79172a55b076495659cd80fe4a22ce7cf8122ce4ab2cebc973223e0a944d55665936a1a2cb325037a06e11449ad89b12a22675c41899ceb3af675c81b99cd26b626d423e99d926b626d44d982a5009611f44a484f710621114c27971130924da2b33c9b50d06599acecc83113660a94025951111c2618c8d2984f3092171c7da93692f8e667acd6d9ad2879675e7fc89b0b3ab5aecac059d3811a665ace8ced31d8e66f2ce7c9b511c246948b591dd214540dece6935b136a26c4a888831206e4e0c1dc89b312de4834a0596f0a06f11f49ad9511106223848d2804b136a40dc34986951f6a5494ce79964a06f26d48b5903710f221ecc375037936604d415289b508fa4834a7492992a0a3aeca2183e108b605d4ccb9167206d673e9588828ac8f591c4da59a9937e5b4c1408200b3973aa40fd59bd936604d49194eb19f86588ace6d51126b626d44d889ab12e61a2c906847d009620c4ce68f372a4e3ac29a3c255225d673695898989d63618cae18ff790f65202b00d88f01c93f96aa791f8a19b42bc6dc59c382e61bf2981c2a520c158ce2e39632a15b502ca9396c8a97352e4a2c919ca1933fe44188e7d0f226124c788841108a1f4486495f09ff3211c2e2881ea8b326cc6d290af28b1669e92f86ad21f9666641889b10f2220a495898f132ca538c8a458fba1ca40ecc7d599782ea665a79bd217066e1efc9fe535ba6b602dcb09535ba6b6115c79b59b39d463ab4ab64eeb89c20d1caf88f851dd666cc08e83f49e6f3cdc23e804b26b626c4c86883110524ac4cd099ab1d7a13841e099992a224684cd3943d1ff20d541a980791cf203b48198f9511c23c8481d98fd050a54ca9add35b0b7e618a982cfa90caa3f3ab18d6fb178d4d6e4d8935b0a36149c27083c11e6e012ca88847d321a20c4ccd96311d7e0d8c25184b7287a0b747fc9305215a4c0c1aa83a106a602c403c8e79338643349588e7ca19b485c86680ed2a4e3f9407b80f320660e7c7ca999f12fa538c8a4834908ba1894b8888ed335e58047fb5631a6b620c44d8990d0a36148427083c11e6e012cccc951108fa58c490b90cd1d763ac483299cd0c4a2384c3191a50f2202dc2e395f1268e3bac27d99bd136626ac1fa98e32fee048434396d4b39b26c41e0999909c23cdc9ad990d2c623ac4832804b08fa485ca9390cd333620c428d85270a42110c471845d339a02dc41059cd8096673487184fb2a5d67364d8903f1062012ca8889ab29c6673401c99cb09f23bbc4d999a90cee5becc638fc327f645243c859cdaa221e22ce5d8012a5e3b7ca6859c99f864fea758c04b08fa485c75d88312a2207a40f595731f0205d491e80391d61671e12c82551f0958c69588e7d906220a29adc83113623cdc1e084e100966664a88847d26b63afc1b1990d333650f47fc835506a607ac73e8e79250e40fcb1892b1105158c686692172aea03b4a9382a5206626ac7ca94e3229223843c8535b878220c44d884e100966664a88847d23424d6c0f5990d2c6220c49588828ac63485c75d95731f0223840ba96312479671621084253001670e4d593a721ce03cc89b59c193560a94cd1538183d24e02cdfd44730b557c602595f106826002cdec4d733664192cddc71b0df966e60959232b36f04ac7e553478a36289c290804b30921e443c490712be200e41a0980109ae13e483281e903d6) (ReplayFast.packedGroup 6 0x41948d0921d08820ff4bb188ed32d200e404495ecb3cb26cc02586fd2de63f0c81990ad05ca13e427e99e52439677e4da830d061e612c270993123f201e4025883108fa54cccef874911da65a49a38790b3bf115c22399df2ec639e420c988ca68f00e406895f181e240cca3282e5243967664d9804b08fa04d48718eb7054a59dc28095c101e255d4cec8f84abdb012ca32921d05ca3e14819934d24554eae4d9804b135604d48718eb70a02570407892271f0961ae2809064a15b26cc74180e901e640ccc75d1532a7f0b9491b59d9811a683eccb9a0eb3df67bcc315039823a106c1f859efb3de26d42e385c920724e0c1dc89b31362676485187592d2940e62e485c733de26d44d8903933de26c423e953f136602dcc75804b215a26c4c8682a52dae4d6c23e986b256239f2c35d0e31d6e3b2407a80f722a60474ccf976330d61414a305039a08e676485187592d2954fe2e485c7136a252499f99652a7e428ca939694b2cb26d44a49964a15b67bc2e489b51356171c4d88fb529d1668e7da9586b1d73fe44d859e5867654bacd2d9952d3d66f64d98243226e454c17299bcaafb047cabe5965a67e481acecc9b5208e6762cf7c47d33de659402599a50cee26ac15289b1321a20c44108829016e4ac4b6b99e51d9204a4cfb59a5b2ca66944d589b133de5d94270999507824ab4152804b08fa20c4c8698eb33466594cd289ab1362643423e99ef2eca1384cca82a5009602dc76492b11cf9668e811921733463b22c75c831104266941e099ef31d665944d589b1215a1484c86851b2072238441882a5009602dc37796d72fee612446b89012b2542b627097652342618c2e490ac9d9303a47649032b34b67bc34486870d161384cb298eb2eca11f441899a51052208405b85c929021cfc9d585210a364ac4270804b2bda4ff43cd910928ca57c408e9346a7574ac4418804b078211f49d5845b250e11844d893fd31e2638c1a09993136566964d899ef2eca1a2c27083c120ca40fc8d0851b0a4211f4c7588e110621a1ccb2804b321a2084cd29109016e52047c7873f09c2012cccc878927fa3e5401c94652be248f412c96011d83045c8975465868e5192856c92f215a428acb2cff91361653e33b89ab0a4213fcca758ebb1d620c4cf786e5104163aec75816f13623fe4025990d02e6189ccf783c126b611f427099651d92485ca938ec12ae6665ccf68e791f860a9415599cd0df226ac2e495f92c1965969588e7cb1d720c4cf798eb0096659433b867f13560a944108829016e520495880e51f1e674acb2d9ef32ca63ac02588312eca0f0423e84e113626434cd48831256220a2cd4cec92ad266a41e0816f02ea05cc31398eb1362138441897650d161a1caff90652342520405b85210a36110c7c7873f2c023bac9fe59a993560a94c6999952aea665c819808b1f1e3e14b78833f1ce20d0c83291a109fe13ec10a851b335226fc4ee9220b1d73fe44d85965b3de1b944188820b3cb012c23e8ec9321a26c2cf8d0331f0a0224b1159afb41e0fc47528e9d0371551eaa383eeb3df67bc05b99aeb3df26c4cf783c133e26794270996502be012c9ad847d321a3b24c7580db20660474d0783f0b1d767bccf2804b01d263ac38399911f86189437e596580964d6c23e9575055626c4ce6990d1d9167be9588e7cb1d763ac05b9862b1d726c4c7599ef1cf265940af99e53322138402599f107824d6c23e990d242e3b2476098d91f86592c25b84450c4a46a489d86fd1f020a2ca519148ac970f04231845aa29358847c259efb2ca6794cc884e1009667c41e0935b08fa55d47e182ab272602dcce68ec9321a26c2cb2d2b11cf963aec75990d136163aec7580b730c55806b008f80b1d726c4cf298eb009611f476483c126b61384cf8996507de5d8c754903301d23f0c31296f321c626ac0af99ef0a42673483492172a4e55a441888e11cfa210442291492c9625a4b76923ca29326ac88694e31e7a40ec8a493c8addb5bb401c87d10f15659622299eeb39b55d4b17829901ee03cc819811d07de0fc4ce69460b3df11f41e0815f08c6116a764cec92ad163ae9588e7cb41f3ab475181b8a34b0e2c1c159cd88663bcc7788431206667347c250c9a08e5b52b25d03f12e625f483289b32c96612ab00d84b2ae6606ac6cc4e1078255d40748e8320d203cc819811d07e23ab475191531d5e53c44d9912f03ba63644d553efa7de5802802c5e9200952dea5b962eb3cb5a344d856f380964364c4780e8a1df4424764cec9242d67c631299f0b35f20c441059f188fa67c438399af0a4e012c37e815f260a1bdc2e3910322d243bcb799480b35f0f049d659f1b3e2218c432948130c567c646e99f10a4e012c23e99af33ca26c4c3199f10e921c14388851b0a4211f405b90c8b3cb1bf437b930521de5bcca4059898e1e6622b79c83126e620a4c2498d5aa4e1e8c90b53059f864c12cd7c45933e1447eb6989aab3473b04ab959f1809613841e099f1129224eccd1894909c20f0423e828b223e252449d903f09c20f0423e99af09a24a9cccb89b131aa5694b7983e733c9447e22d83eb0e92569ccd781fcb347668c46b99910dfa3f0c32f911f136167c6025847d33e24694d0799f107824d6c23e817502e61bdc37e8fc331d667ba8d2c7491062469446b99910dee)) (q (ReplayFast.packedGroup 6 0x26a40af847d2f2d55a61428fe1806e47127ead13f2b5a3f54bb591371f0a462ca998ea11d5626a4145815f0096555a7eac9ad00823f54ace8319068667e44df82531d66462c7f0904e9fab3f54ab49109135211b4300911e9fc3057c4d4513f8b7e02dc14295332a1e3e12852c83b20f626c2a6cc5bf016e5362c88c71d0e4e46aac2ad1271f9226a47d493f2ac9726c4b258ebd1d76127c25384bb0a361484513990d135a6154b258ebd1d76544424f84bb144e0b4c1688e7d3222118cc8689ad10624ac4852883132a14296abe97532276021c03f94d522ee3e1449387f110220104ac190a5242d61564d994ab2dce11d4aaf923729a664344d98ebd1d76615484d92b11cf9615675e990d135a11d4ccd85bf20663e3ca4080b71dce3ea441896f12a2239244d4862930aa171ca4085c9324e5b0495989ab33f23f12c2ac2d307ca6154c7e913f1026021ca7b8edf073e4f4c1d182832172543c7f08f371f096156abe9855225e67e4a6a89ab124a1c7ca91585588c655f4ba99855010e01fca889153328245da79bc2492831499eb3e847508fa499c2fe89a8addb42f48a4d4a30242455aa51c5fd27e546a614291372d3e0464897564b893e636425c8a2713623924723990d322226b44d991f928d9636608f9156a44323acb0151e79b4636646d496f91b7e479ac35d86b13693bae4d4847d009667aacd4c74911b61e22a28c39b28a13f4653588ceabdb57b43e28fd0aca3541cb2859bfa5a226a45e38bcf337d674e60394fd184650d2ce6cfa90c02463acf6ce811d0e4922cccc9ad10861d7493159939d263a2c92458f185165d9412e86f6b19f118c08f934d02be624a961d1531f0a44dc961563982625e7a9d5c9b3025655b47569232a2ff40449688bcf30b6302495a917f220d622e9c8988ab3bf3efcaff595b8d02480acf3c9a9236a57049a6518d936a13841dd91a0b2b307d4c694f319e5a3cc492c53f78bce4fda8cad1951b6961f6046987cb3cb01e4abe5931a0d2039a9adc2d526994f1e5a19491258d559e1dc91532851673e8f699ce9f5b1b4499e524d998a3d5a836c9ad243a286483658e3a0d21744072553d936a1a2ca9e56c79d3a3a94ab659db8d164832bbdd3972a6e39b2a73c04b2de6438ca7359e3809655fcad680e8b3df26d44b7920ca9530a14a545797837e010c889545188d2514295dc8e308c65c82879c925124e43cab51c9b1107216fcb5152b9a2a64f4c01f829901fe03a2a8bcb2f16865244a8b54b99b4a36646d48dbf2971604e6d298131365580e4199602b0d307744d5976503ca57ba883d01125a22f3cc2d92c9220e61a45ff92b925765e5c80c5369aeca07949c95347abf23e0abfbd7f7268e4e0c1e09056a68f5fdc9a3936933de26c47fc99e32562012cbbd89b1268e25f4bfb867733de3fe441888210096171ccf1884510824ac498c8707061a0c3cc25999133b65b1caf698e30c4e1bac9c5936f24fe1cfc83487f51f5263f492696a923f1638e7fc99e32562676c4be8677009620c441085c90b8e02dc9f790693162638ab63c9b112fa19dc2e380b726321c1c41893fd0e7e4e2ca4093ef0dfa17fc834871b2d8e3eb4c5889c12ace239c9e3577b93560a94aba808d26a647e29a3d7f708fa26cc9a394d30d06253405b85c533c64ac4025977b136267bc186934729a602dcbfb99e325621714cec89ab12e6211442085c70b92649cc86804b08fa1a0c4d993190e0e20c49ad9991326213848fc903933ca1bac9c5873f27fa57b4af8995924f567962e2804b016e26cc23e93ef2de6679404480f308c24632bbdd77b2242667c85682a5135659944d855eda7da1f1c7e85347936626d4cf797f7061a20c441080b733c64ac494999d9135619dc383830f26b6612ccc884e1268e1894cf788310e924ff447693b3136264344da993123f25fdc94999912df61384186830f309619dc0258821016e678c958870726b611f437e95ed1f86679c7ca918108aa656a9a3c625268d5fdebfb9612a3ef23b4cb457f7b3de0c3c2e2804b2fee4e0c1dc89b3078247dc4d599e3054a4ac4cef91ecafef26c4cf7830d061e5fdc2e385c92756411c2e299e32562676c4d591f730961a2cbd9990f009602dc9ad847d321a5f9c9c594811f1a5b54b1c91f90242633c1f896f31d5e40ccc46ced7255f3b3490e57f7a75667bc2e299e32562676c4d5868b0b92171c4d889732fee26cc4d899db135625cc957830d061e612cc9891f900f255f2bfbcfb522e54eaecf785c50b92678c95893ab33b626ac2e389b12fee1a1cc7157f7a7565fdccf785c91362678c95885c7311a3c14c71588d936a13842e2830d061e612c02585c7016e4e2ca4093ef1f1a47e473c845723414d1e2e2804b016e5bcc37e80f301e2679c8c6844123415fdecf785c90b8a26d44d899e325624eacced85c710621b94c718a4913561384186830f30963e348fc98cf02425fdcb6a59df811a55d29d5d9ef26b60c3c2e485c5136a678c958830d309602dc418847d136626c49d5990d09c264c48fc99df2c1a1cfc9fe95ed0836047422383f8b3bf67bc2df935b016e171418789b533c64ac44d989b1321a6644186984b09c2677c144828b08fa4eac02595ef0c4a1bf4cf28fc333ce460422a91a0abdb0c3418789b53096012c418847d2be258bc0448e7928ca) (q (ReplayFast.packedGroup 6 0x65044d98fa9236204ccaca95bf1d214cdecf98f8b327e4cdc9f94e9588c6417c9c799f31f1a553c74a955307ea3bc4b96808b13663ad434195610e3e0894b6b80b723f643fcabc4eb59d6a3f0c52696d7244a4034749828b0e0e491c061819c9d6b1a0c99995791e0618bcadc4ef181e226a4a0995110d0626acb7d871f312652fc93f8ee920d21b3494483691de20e1ca7b89bf016e5a4c1418eb5039e47ecad68841108a0674073870b2bda00e489293ed0f1a3da48f15359b3b226bc5138527215a26a4b2584b9094e12ec28d852126b24e3cbcf99f2a0bf5aa4c9f906913561c7c82f5337aac226aa91fd0332c96553c7c295732e394d66a098e4501624fa403d96a9327e41a483b89b32886454c01b80f32e3a59ec141900b87324f4acecca270a4e654485689a91362504ca88964b0972129c25d894d33b226cc23a94d30b9202dc2e3900b29a6171c2e484bb2c96654485689a9136267644d9951109724d647d480b7129a48fcc9f808700f64cda91fc9ab12e61c7ca5f90692d5248fc0439336a6b367cc099963b1355402e91a92812a4e402c9f4883122a63e449ac836f266e63ec043993f32914d6601b80b726b1402ecf98f8d2b863e0acecc96f1db621dc43a94812b656496341862f2541464eaa799f2a15b26c4856847d32a2149c341964b093e129c25d851b0a42289c8c999251366676451385270a42146c25d849f2c96654485684a7232664944d9815f2b6a58e402589b308fa402cab999f32a3a6712805d57333e6548cb5490692426549cb7394ab246e426480559d9935e2534cec8973253226ac763813512e626ac23e804b054a463cd06940eb3b324ec43c887b2902207ac7bc97331ed6496a8895b5324a3e3440f85c90b8e6674a405925aae620a441d8831135e0b54c9299c533e56496ab9804b0d0625bc23e886d324a24ec834940b33b16496ab9962f01ee1a0cca0846312de21b48198edb023626bc1fa96a9085a10ccc9259c580f65aa406e94f6b24b64947c050ad88fa6544a8885270d06592c25d92b11362210c423804b334242b44b799c50a4e26c48568847108a210495899512a2212e424f851b0a423e34aa79353135621b44b7804b0d063b8476d89af0102502ca408fd52aee46bc9238f9d1d0e0e1c1c792572ae96716ab9886d1db624ec4d7940b33b241a4b5499f3a3f267cacecc68333b23f0c15294bf24f626ac2ff869b29021beacecc15f318e03a47419077206604a4cfb5257853226fa856d9511362210c23e92b1108e012ccd0815f2c96129c25d8527144e26cc8569257097665444d8892b108611f49588847009666845138527094e12e48c9815f2c96146c29099d91366211c958815f2c96129c25d851b0a42289cb098821135e20ecb1c804b08fa47e4ab9807b338a53dacecd6ab33b226cc0af84bb144e58e2ceccf812ae667649f4934d338a1a0cb1780e920d23f0c84c86f5297e1934ab650ada15a58e4ab950ad809611f4a88868333b226acad18973333e42b48198fc32c5e41a484c94bf24f64a0434d95270df61bf49398f39290163de4d582a531ed495e2e485c71f69671607b99c4a32720e42df8820b2a365448c9995124ae26b47f28e72a32720c44d74fe5907612e424f883124ea3a3403d8fe49ce7495c4d699511076592c25c849f106249d4746807b2a9e67caca8d95110414fa604493e8b2a3495c4d6964b093e289cca896ab1ce63e048169257135a6544b55964b1ce63e047c694810b8e17243418e91232626c43fc8828a05b118c9224e738b8e02dc2e48683097212ec7398e91205a4a92739ca2708c65e72ca8c5c5016e495c4d684b9093e12ec5138441105261244d899511362495c4d6830f0882171c2e4964b0972127c28d8521144e39cc7c0954f33da022c4d5992724896546ca885c70b921a0c7c69481248a464c3fc8e90b2a347e4b54923f27d226bc043894d32a24de44d990a501e64452739c5bf0b8e02dc2e48683011240b40468e732b3a26ac2e385c9324e5e72acec9af2b3249d41cc8e91310e0fbc76c8ef11d523e1401b950f0082567414189bf1dce40cc9154e9192964cfc49d546dadd6649aa91d02d2d5164960598035137e54bcc9250a588c6418a92bd257106241ec4d85257936212e424f9256ac9712e424f84a70976149c513964b214a548ca3689b124af26bc83d883b010a49d29cac15f272a26a29f1cfc326a951b634189af1c923e3c72389ad23f251b49f19257319226c44d9896f1d2265048ab98871d523e14d0880f30b9216fc05b85c529025bb4b8e887724ce00dc0bf81890082461c91d9099263968464d79577010a49d2ca0c94b2ab545268d7893aa74f1a0c7c190472ab21a9ca5150ff8b4a1804ade86990d853a464d88e471c9247e4a3689b312de4f8c34189af33263a34cf6883b2b320e4c748925b21fe443495893a713661a0c7c785a51042172405b9481208e5564b17894b229226a29d3d3a7244a26a47e1933310425bb63418f8f2902171c43b96ecaa47592c16989ae9e6f5064124824d137d4fce3418f83267e179c9f94fd58e061c6c37d50a5ac9626bc042964b0972127c25d85270a361484513983f214a0b4c4d750a5a4ea664c924883b1dea3b7485298d91c923e3c72389ad23f26324a369257136226cc42d896f135a60fcb788fd4a23f) (ReplayFast.packedGroup 6 0x23c49ce57bd9b265ef2d15d34d312568a627b894b2f225572d13c8ff2f6168968a99676b1fb63f44d7550987ea54240d150c5a35e4312d11d1af2411688643092b2b43f5d744d95a1d90c25e22d0dcff31a8e35248ec8d152645676eced89b4a9631894a585a199f2a47f2d0bc95112ae2702a82d5052a8229a49065a05b40a26d2cc6d98d13694e2e9c594b0b1b313cc16998d8b42b26cc2fe94a3110a4992d09d511310d5f3e6dc8def2f9d63e64d9923713fe48ca996c41920664cb414698f8a4cf1c9c7d156eda15a0f049d652d988ca4b62b7ccda31b325be46d48dbf2f9d684616a98869dcf09049475467823e13ccb5d9778b2bb0ee47c2915305aa65729eccd412c124f62a84d50928cd5676021904ea54b26a41509186a65b5c7499691529ea73d4c7aa878c9ce7062c0c480c89fcb064c0c780c89e730ee49e99086a4af03c499656b1859e5ac292ec5a124b9683616983f0a66f4cdc4d959fba22646d402199fab24b21b4c9259c591fe579446651e38df2294c37a4f69850a047ca538a0103353f467e888d0a1ff4c1475aca012459554eaa989b49f4b3f647d25171a2e226aa778c9b52aa7599453494e8ab7f2524903565dacba3e02c9fc07b327d56567c09507009206e28d8c9b326a24cde17296c8a32726ac9f6867726dd509e31294269d2b34e497892f525f24c04853940722364d666de8dad223a594ccecd8b71a99649647f969c9d1713dc2729210a2c3075c13c9160b37b26cc242938733794ace46d916ea503616c8f79698adcb5b94940517988d611cca9756c78e8255e44d852f3819a5adc819507d81de03a44d89069256225cc9095639aa9e07ec7558ea129e15a2613d84e503ca5a22a91c1e509ca54ca94bc81510322702759cda5200636b4a5c503fa07e25cc942594d8e82502aa9fd0332b6e54faa3ac90110da51d27fac9ad08ea0b9c90b4ff1a3b23452c75c9b331d63e1290cc44108764862866c6832669479e8bf981ea12b3ed44709094b05f60bc8f3932b219a3fc282fc28104a608027a0cfb31f8a3d0482f976aa153210c854584985a667b2cdbc9b31f0a454ccdb4e999d3203ba9e1c84320f61d549e19272a113210c844551f8072033aa1ed07b2a61396e95895289cc70a94b6b505f9f2244628b1d1631361553e74e8ea529e144ee01c878cac973e04cacc2d307dd42b624f84bb215a047ccac8f3b135d6566856849f097655f485699592ea6289c231979d1da6592c24f84bb227601fc7c28079271e592c725954f20be42b4513995908c65e741ba97531da6047cb25849f0976149c2908e63061e397472d89ad287a547c41882dd309203cc8978ff5050a571c074994d1d664a5a731c033023e118c14281a71cc648f282fc0791f014fce4d48f85269a3a84ab65531b336566476a8ecb24315b4e19c96d2a47f021ca995959a15a592c25c849f09766564856964b0972127c25384bb144e021491f9531215a56240428285016e543c25d849f2aba645cb2584b9094e289c7499781227e26c476a8ecb2d6641ecc2489ad20da67cc02596a9011a26a483489ab0e3e4fcaa98d1bf309226c404291bf0b8e02dc2e4955d20f626b4cf996a9011a606c4d5913f0d16649cacc8ec71da63b3c836804b135254c482f523f8976127c8569589050a0214a999917097220849a096b31d2648facacc9af228e534c04385c90b8e55744d8883120f6649c4d689ab32b267ca9f9d53120cd3cee1429688a15b42b44d8595193524d347c2812b2ad954dea9b9950a44b449493152a98b92171c9545951a0664cc2954d04725523e0a856d0ad135a6544a8886832c9612e425d88432dd648944d4815f1e7616fc05b85c7321a41ec4d7883b08c60b549f99951215a26b425d964b2dd648944d48f3b321a26bca88815f2a4648944d490ad135a289c25d849f2c96654479d85bf016e643483d883b135e057c23182d52c7244a481994f700f63e0422b962aa7e726ccabc9559208e3e349d393f3135a26cc3ae896f2cfa41f492985f325e54fceab693f31f52011401f96711f02624c9f496c6a7e726cc4b7956d209e444c7d48fc30d4649fab63d6c71f094bcea029044a74f06ec9a690332cdb0204a7b55238b8e26a43418e912676675ca919481008a59b279dc843103d48969128527282642b44d696eb10866544a888683093e129c513990d20f6207c41b882f135e20ec89180b71e763c1431486fd05161c0c9d389b325e6252c748933f27e6179c4b6896321163ea484788e52156223ca9391789e7702dc4d69511290255e499d89b308c60b548949033010a53da979c49f144e118c16a912920664cb491f52258a4e504c85689ad2dd6210cca895112c96127c5138fc30e3e4894ab9990d20f6207c41b882f135e20ec89192f30e4e1c7452686831e764acc23182d51d1621dc4d9912920660214a7b4e8b949a1a0c38e87271d165b748d74e8b92765b7484552f3a90255e499d89b308c60b548949033010a53da79dc6531e764bcc8a4d08b229148964d590ad135a210c25c849f094e12ecaa78829011648947498e8b237d42b6ca895110a4e1a0cb2584b9093e129c25d851b0a42289c85689a913626494cec89af26b23ea474a964b00f602048c94e959d2a3ea4341894b328226cc99b89732a4626ac09999f2a66f24ec43493370d06)))) (q (q (ReplayFast.packedGroup 6 0x3d1c4d899ad13521bc437996431ec266b482e8f450de61bb437889a913623d1cb558527135626cc1e5816908c6236ca5988d72dba0c344838fff28b6593c3a092730e9a5ca47ff945b0a4e5b1c99f894b2c6e26c2b63c34f27195ca6d378fa921aa4f3cb948f209ec33e0c4d687550e8249ca7aed3bb2089590ebec964302425a22a9bd12112e6435ab94c837284320bc9f64f45a0ba26cc1e58527345202dc0b49a3f08c6137cd398e530b7e09f4a288f4529660c341878fff2cda09dc1cc82a30526508479c9729022a0d749f499f29e8b26c4cd689a90de21bb437989ad12123d14a9b4f47aeaa41744d99a29016e3d1c2df96ab0b8e17248b483cb0a4e05a4d1f846309be52ccd398fb5061a394cbc1966d204a0d749224f47936266b44d486f10dda1bcc4d68f4712123d14a9bd05d13660f2c26f9a2908c669cc7c999ad135226b448489b1108664ea7a3c5c70b9245a282ed05d335a26a437996aea0bb41744da83c109be118c37986ed016e1bc4cd689b10b8e17242df9755221626ac4d4909d0b4225f4300827d345205a4480958b1e8e50047a29a73225a3e1cb1e8e532cda22a4a9b93451eba3d84b9e505d93621bc482e85270b8e1724a7c505d936268a4cd689a90de202dc37686f320ba5b1c23184df07826254ada951d2eaa24044d5909f29c23ef48349a73224a03c40765895ad8e41741e084df08c616fcd1480b702d262540fb979f022a491484382d51d4659b2c4ac0b704fa41742df96c7136221b423199ad13521bc43798169312a5444169949934ea3e2401a90350b8e55e2d3ad0251f023ffc7d38277227a41a41139896b12b0f04231979ca9f3411ccf756c790b641744d886f10de6171c2e499412d125d5409089ab2daa5b1ca40505d93621bc443699eea06b17f481a905d29f140ae48497cc9d8b0214a915a298b7e02dc13e80f32e394e364da8fff21a550f699f940f9296481abe6d1692f99396ea579024b4e744b4d0852c389ee137cb3256839f6a26d2cd6d9ad136169aeae79566b35b66b405b816934d60a84b415a6bb4d626ac4da94e910f621e4a4059ad8b92171c29389b534d626ac7da94e913614296890936caf0726d47ff9920b4d7075cd3589b305361bc405b81690b8a16fc842978308c60ee485286f134d666b413092c30b92171cd3989b51f6a415a961c169258542964d7912d136611dc8528f852cda396cb37578382d269ac4d9829b335a42142e485c72f0669cc4da86f132ca4cfc90689af010a26d44d9813508ee44844d8940f240e44dc27b95c12d66113ca1e59ad816e4d22bc1da6b13660ee414d84770de205a484290a534d626ccbc183b908c604d423b8169335a16fc2e2829b016e3944b3792b1271a171405b8e63135a64344d8538d935e54a4b3659ada69a454c7c29a4331f2046c1f99087335942160df803f01e600dc842922aa58726cc1dc846308ee533c08f95c7214a4d349615783b4e626d4d3589b3026a11dc37880b72f0644849c682610b8e17242df933f32ca5e2490389af22c213dcd1497392d3e42942278ec52c563e04046902b31294e3605b938cb4e702dc2939348b4d769ac29380b702d20a84b415a71a3f2469ad37cf8123da5e7ad36c9ab0bfe5b54350927ea9335264a2d5a6b8de2171c4da85c9208e67bc4d85a698376046c0d35a6785a6455ad32c83132d15e5ebb4967d149e5e5ad31c9a902ba0a9402291f0a97b26d426f83bb30d54f564d9850107765762bd5c9b311fe5eaa9accd1d1a724bc497a92f926b24f52c22d845231d3bfe77f8efb10da23fca5e5a59aeca6962d30c96f2cd629549065707b0a25c1c3e08ceeb4bf638c93e5a5dac36696ec8c8d48b4b313049065a579f860a848f15a559ed226a2d29c2d3339d694604281fd297613949055a4faeca1a0ca2d5a4d8c464e22cd6cebb335a3f9ac90c9b5324245b2d25c3bb3421692640f95c5105202dc41d966cb4233e148a99a10b48f3ea409a91c6ad0709e4b41596baa2265aa880cfb5284d3cc64d790fd1e624402d22ced11db20fb2d21c2a5009606e2d20c5012a0968fe231912cacdb40ccb368f84a14b394c4d9813533a2570428095412a0a13dc85254cd935211dca66545b850a516ad1ec11b0376624ad1dc1f303ea47e2a3cc15f28f168e68fd86f70df626a47e1804b02c23f3ad1bc68b2fa96336c6689b4a24344844d9897f13616276c4e89aca8574414a1589aab46b13840f292aaa1f743ec4d650a9a0d242a44d85a159dfa68527ddcfbb17b24bdca8c8bb3140a2f6a8bfc9b3135626042844fe980723fa2996c41b265957c6af889acaa0b54144da59fbb3f626a2a51cefd294563eec7d89aea8c70774a315001a00245fab28ce432ca1432677e90c8a7574eac4d451e7a002479a81bd0371351675eceb89a8b33b3c0ccce50e187824e0c1dd94ed21c13eb67bf8faca6074c0c4d45797af2e26a2ca6c85d329967aecf589a8a4c30e6c93052c18cee4b02bf0c90d2fc15dfebbf89aea50b59f448a50d7936a435c94255dbabb626aad19c939136964fe1a7993ea7d302c49f45451851a514286ac9ab21aa49fac71cfc331c54ab61e292acb1ab4ac4c6a59858db66612c69c1db31a55aae18796aaa7b34f6469f5281a50266fab35d66b136968c67278e4b2a7168be72a8e512a7168b64718fd0a73b) (q (ReplayFast.packedGroup 6 0x1c0c7e65aa3b546498ad8bd447135139bebb281d728f626aab86c0852e1939967328e6f21c561ae4da84e107760774c3552b789ca45b485683cb09a15eeec2897bb2be64adad8ac0852a653ee61d384811f7153864d9890129c16c4e4d4804b090a558ab64c9b305ce5b22d88d7f7135158567818efb1e0218bca409614b61f1894b0b5b0da23226c2d85ce691cc253c2d84c38b070a5a92d83c04b21616c160af8e551ca2393423b9950af870f64be156178b7e585ad81c28522b96c0682389b49f9326cc096841b1f915076a0e972d1f01456e042915ab5ff02dc05a86f4b5fb23c446c88d6b5f741a40469076afeb21ec43c97f4b5f31b5c12389aaabcf26a402595e6b5ef59f423b9858b5eb3ad47e75af387966a6ad6fc46335bd6bc69718cc52a296bbe08c94baaca33e048fc80352ca16bb619d96d2b5d700dc069597b92e665ead03d12112e6681a8bbc9af22ee4954a8891e0aa0721b4a815ae993522f148f79ad2b5cf674cc2f5ae591b61d043c45ae3a242129c90655cd854a0a84ae6516da2da289c8324e9f82be3a7ad70c03520496b7e1e0996ab5bb1a1cba057cbaf96406ad54daa913516b6e7df88ccb5b318bc48088d6ad5f18bcb5755258eb25492d0cda1927b15c064d6875d121e5c02d43da871a7d565e4d8875d2b2d6b5e4d982e5083263e2972d2b12a3a5714a7b538187a64e02c30c1bb02326182971d2e325ca57cc6735a03986e680c61056ff936625f4b7f9aa0a67b086c10f80e4a223012c23e9216a59340449644fad8f761ee47d691112679608e9d399b52cd94a861f083e531255a66b3e8901121257044d6934d34855afe4d78081070e0e64921584d97666134b5f8b2f29224044b4c92a130455afeb5f984cb5ab16fc4219534b09b404cc11984d200e40445a18b2f136216dc4239534aac726a409a9562ae0b5c14c0f5ad3979e616a950c1e52eca18bc95096bf16862cbcbb35ad18efe42aac60d85f03ca30faae6d5cd318153b69c188cf11ae0f2ca76582383ca077461f9822b59f442cd415acd90b667bad65c4f333294e6638f9398b5931c8c9f64f478b8e17247a35a53935e694c9a55ac7aba640cc767924ab58b394c72a8e4f09be692ad61c211041a06e283cc08720f16b06436975cb57f25bc49d577b85220a7c4df553b819654ecbbd5abda9023f62936c9b324da29ac9385abb92122342d5cc74d0e7a5492d5bc90930b16ad66108c36b0575f2cc155ab3935a33648e49870b56326d40f89a9ab55f4a94ca85913b2263e1ad56cbd917b619b433889c09f9b1c6c38057bfae125efa85cd0b91f9953ee5e389a9176653ead55c8db11ad6aa609481bb23696a9e02181bf03713a9e7538eab03456986d3089b4ac1f583c4d55aa5935a0b9c84d5aa39e3e494ad50cf87279e16843615a9f9352012cd4ec9a9026212147e75a9b936a140486b5a99ac1a5f52c64c2cf31916a5e23d9a96abd365347c14e899a7e0e246a058b9a7b262e2bc6d383087e5e32b10d6211d1257a2d4bc4ff1f716a5627f9a9389163ee2985d30b06ad6a464d68cdb2dea4b9ad47c9b50d2667ba74acdf11d296a36892967d0cc23f3ad45c5ed0c896a2646d8fd0ad8f4e0ccf796c6a03340548829018ac8318dcb20518fa31e487c742934ca81f503c4da568bacfa5a2ad43d2971a8153eea239106a39f23fc4665759aeb2473ca7d5a859282258c9045a838c5e24044665a819da650ead3fc8e122c169f6c5489b0b4f713dc26f9206ab3b26a40df959cb4f3661493f5a77a08e6982bf1c67f10e25f8aabcc9b510da59aa81ad5cf2a1156162709584a37326ac09a91b8af330444bcc514b935a3e14a3282e5229569d6b29961b30273ebcc0955b7ab6e1084212952ea3a32f6c5ec8c2918565f9437091d0a933137cc069815210e046c7c2581585aa6052846cf85269a00dc8464ea3906e4fb284fd22d02fa3f3ac4ac27f04ed58decf789b2ad8f0ee44d95707b0a25c1c6785729935205d402293029ec33474c3f9850ac8748d4890920cb07f392c72780372ef65c7296cc39b25b154fe8969a732d43394cb365673816e207a917c1171c92612c27095cead835cf43c888e3269d585638f9614a183612c1eb90c0a3ef15748fb517989ee1384cc6532fa65e26b2736c86f2fcd3ab67568e6ca78716844088808ab5f1c1caf297d4a36b26a48da89db212552ee0ee912ea2c318947e8543d90de2352a82c9b509fe26d429181f1250d5efea2597bf2a7142fe85f89b2b1cb6394a975089a11226b27a3cf830eaa5492900c9ab0bf61c7cd14d3cf21a9503e430940ea42b48544d851fda3fa3e449ec505d90866262bcfc1f72f3d3d162e489b11e8a26d482e89ab12e61bc42e38fb5241941767a289b520ba26cc4d89a29335a26a437880b70de605a490089ad0b8e16fc421952904fa3d1ca82943d267e458490380852fe2075c82491352cda52ecad7851f0a4a4f0c8bc95b7024239cc0cb952f2d8248bc7d496729e8f26cc23183b9225a59b47299a731f6a4d92a1ed43d13695e2699f9788a403171413e920108a23d144da827d2402171c13885250a3e02dc14e96d720ba26cc23a9a290de23d1c99f97892a0a481c8b084f72f225a84a9f983f2b820844b114f47936611d4d1f98eb342213dcaa05201816e05a49004f45aeaa17242e38f451356) (ReplayFast.packedGroup 6 0x6cdcbd589af35024782d9ace99224a00fc02290831f024ac4b378f852f560b448f089ae9eeb59244d6886d2e426c9c47f88cd0dde26c449d8f750dd63e8c95d875d0b8a02dc4d59b35135659244d6972110da6c9c47f88cd0dde26c4af18eff12763dd43758fa325761d74c5191e129c63caca888fad1ed248543ec973cb66b26bcd9a92b127b650147d65b35935626c43ae9b35206658bc8349596aab7221caad57abae765264bd54e9981d24ac474c5649ac9226c47239b451e3269fcbb4862f0dde66c42e2886d364e02dc2e385bf29024a744d887592b8654447c7886d127613dc3f1804b050a047c042986d050a130426181e903ba612cc439599135600d476c9b2f2b525112c36c20730da12d425f84a928a256649a58ef52a3a0e64d9d82ab352561b61429975023e61b4c4398392f023bccb3e959929d612e4256951d073267f4d9d529db14626ba80ec2ab074e6a4ab24c9b11c8e6534a40555d83d25572da2c86d119e236c4368e4734fe66c472289b1119e238ca4087592b865444da25abf89ee6afa723d9b1009621b472289b10d2618dc723967d1202233c471964910da26c47828efd203a18dc46788e31f1a66c4722929d34fe3da401a8f811d7a628294ece4533623bf44368637119e238c4d88f05203a391c47f967d253a4ac4c4c529d9f1a012c94e9216ac9326bc26f9649328258ac7c69a7f20a66d12b15cf8d2c56697ab24c9af1f1a21b431b88cf11c65924d44945b20a61304bce564990da18dc46788e31f1a5e144d7945b2c564a7426084c32c91697e7c0963532b2427e09096d5245226ac7d482a5213d6d167b480353141414e75e8f8134fe39647b4529dac563e0475d98a09c8f3c147808efd330566c6436975d1351391672289af364e3e2c2e490471db666c47238e3f309601e494e84a1369164b6c96901cb0fb012cc3e59b19c8a26bcd938f8b0b92411c76d89ab1dc213dcda44e4590da01ec71f8e45204a3e2c72389b1364e02dcc9f89ab0b923b8426f99b11362414cda28843135a6c9cc9f89ab0d16137c4368ee10b921714d2f8f8b016e65041e090c913624ac4c9f89ab078221b4770894712825fac42189ad09be01ec71f8e45204a1d64cce951124ea49241cd8edd35f621b4770894712821a2cca08843135a4ac47238e3f1ffe414431789a908fa057cda35afb9f4e13448349afb1dda6d0c88689a91f3a6bf47d9847d009605dcc0082ab318d43267df94810bfe4324d3686a127e166c6cd8984b303641a47a08fbf0eb2667488695110fc644fc1c692489e836c9c4d889ab09be21b477085c91e8226ac34590c902423cea7a0d4810eb2667488695110fc649247d9913ea0a36bf482087030e361bf2829ce3f1c8a409405b905320d266c2829d93f1f166c9c8298fbf13561a2c436807b1c7e39148128e471362520477084df20a217fc86487db24fa1a84414883b30963d049235a6d93561a2c436863721925224d3681211f861c7c231962313520fbc1fa80f102be0b5475692a0b4bf21b44d8993f13561a2c2e29a5f2fd66afc27b9b48b4bf64fc4d5868b10da3e2c4d89b27016e172477084df34be38fc722902510da01ecd93993f13561a2c26f942717663b842e49a831f1602dca88927510765474414939d369634544d4944716862f1c2df8b2f2922391cda28e3f32ae30fc8f3993f13564044cdf92d125ee30346098c21286a5e3cbca901f2cfe4054cb88ccf23065ee496a92dd25be4b8cbda8d291a6e4bc44d88e45204a6c9c34584df2a2201ec93a883b20f6531468e99d91aa6594c7d79193268a41ec6629902a32721044228cdb198a49244368ee10b9237147c587411b2644748c98f750efa475c678932134b64c8cb0d8d971b5e4bfcc17932725a635045ff87f51ee662c28c9d93f1356137c4368ee1016e50f488b967d0dd65da4da38fa733ca41a44a39192b6973efc7c190c92f0a233c09088e31eea0fbc2608fa733ca41a44a098b0b4bf66747df8f8335b6432446788fd11e23eac7ba9b4934da697c38d92b1218a20bc4145b499c8e38fcc2599e4b4bf26ac2ff9a6d0d42697ada3c9a9098239dcc43962f33663b648195aeb9e760a1408c8f8520666baa81ed03d208220a2da2d0ad10da127c25d8f8b13626c9c05b99e50d065fac4d78fa720d2172449d993f1282251cc58c9ab13624e74da1882920a620bc7c18fbf34da6b24c585b4393562114420904136831c6c8c95b3f91c668f2d9ec0852ab96ceeb52980108ce624a9adc11502b249149ad9892ac97137cd1e815d2c6a592ad9ccfa92ad93cce757912eb05f364c6cb945f223643b4c1790a69e5b3cb4799927ab66f68f48195b3589be6b14c0a90beb6676364a548f80ad834ff4b605b3185320aaca305b2fb36610e420d967d217d5f063c6878b2a2255ead96c9ad0b8e17248239b2d13665794be05b2d90864c7ca405b2bb64a5422b47d3252d1d69be9c7813334dd6ca69c79a6eb42b3c143499a1512756c9e4b789b0b64b3b4c1f75b239f0a40cc01d90e2b64302d414e96d6a747551c7c24fada08a3eb49d15477816a3adab56d6ad28ed3ad64d48485026a6c4c152804b1d6950564d482a528296c7e4238828ab53394c72890332b516bced7989b4b63b169c4239212b637047489b94cab4b734549929a5ab6331bc44104fcd8cee))) (q (ReplayFast.packedGroup 6 0x5754d675a8193564d74ce0512b809644aabd5d0252cf1579e4d482a12bcd6cde95899f31362210c7fa4f5f936a68eca5e4f5b9eb63d7c3c65b35816a09da7bad02525755b4eb698343226d67e6c2f9af0ada75b4ccfc5597a00e52b4c2d517ba03253f2d58c9b50a4e6ac2d96da2f32bd4aee28081dd256d556e42189b0b24b1d244188790a1e7210c40f593b935a210cc9d5571982660d28e3c9ab0e3e471ac80c47733ed63b6b24868b0de93dde4d58c15220a4c3660e9986ac8726cc09a96772c853d3631786f4b0f739ecc3d5007a00e616cbdb96c5323d50d6ac18bcf2f6e6ba45d9991eb62f4b14c1d8bb323de6c5ad73d2d735cd49de8c8901925ba46f493b578fa322406496e94fd24ed427e84f89a8a37346e44d94fd7ab063f5abdcccff2f7163ce67f98f2af6b33fcbda52e399fa63cab3fd67f25c5455eb3f8ce8aa2b5454971563faa2a33a280fcc35203d607e61a981e9f773eec6055a159f76303296acfbb25a94bde97b8c0aa0334bdc6065191a5ee4b52bb3d7672321406ebb3901aa58b5d9c6045011a0224b12968d01125a1401e80392c4b5736ae47c1508d82b64232800d001203156be33b95aeb38705dcce1541dabae5072a70d4e1135169ded3b89b4a9f353e44da50c1a18226d2900c67f2401528e78294a2a81721bca054fab92023eaac20c62f30815b4623196d0b63b6c744d84e6f83ca39ba74fce9f13516c1ed8389a8af870594be15acdb59a26d2adfd5bf1369566e4ac959aaf3f0f24bcf52d985124b62a31c3bb28c56876d0e89b4aa7b54f44da504782b2411ab92d72513696c16d8289a8a2db45b44da5a59a7066962917ce41245d4a0661f901125a24bdc5a1992d29224a04d0a963f1fa619dcc2f91572f1e5d9caaa8bb2b37f59f49ea98eab1234e0ca13563fb42a58fabc7cbc713522d0ca48978eb32b30fc5e38fbb1356304ccca98911fa666fca1a5759979e5d64c2d5ae7a5ba6b9ab1fcfd32c7e617a93bd85f1fa56b9ed738fd2a7ff23844675435a86a617ab1fcc0d29f96ade3179ab6a97726ac60a910525b5560e80392d0a2af303460491cab57f26ac60a9105356946f64d58c1323b66ad2bacd7e534625c24bac5a15a5aa303496e553d90da54f2a1acc0d184250d2c96cb4329223f5a954cfbb17fe4b5460592dcb32b304c4d592d525b64b748ed8bff181555667298e551c9e44844be98eaa96726cc1dc9ad6b64f13dc2709a32abab21b4aea504782624a7ab83ccd919c626b46629706af7b364c97692f527ce5ef2ccec8390b7e2082befc7072fbd39269a280cc9c8b06040bf80d09fbb26b484789c111ee494ab45d2b12c5d3eae7d5967d135248b4500968aa1ff26a47e18fa921fd610638f9840b48b0b54d229248b26f52043ac9936ac931714b248fdd135a39144d88e49333a411cb7689a8a08f26c472296491fba26b472485c70b92411cd9389af09be52cc7c190a31f1a528caac812111166556d3399f2a967502c4d85b27b64e59247ee89ad1c9226c4722999d296602dccaa85c70b92411c7c98edb09c20774cca8831255264b4d938e452c923f7472489b1135a66742e385c909c220c4d0a82d523794aa67c28eb7256220a28ded047078226b4a0588291f06428c9588f8d294617f409083f1086e3b348de92a8b42b6c9c72296491fba39244d889ad333a6554a5985c70b92411c76d84e103ba204492f80872af952ce2e485c7208e26c4caa8e492c923f744d68e45364e2404a599a1533e63e347de5a1588c6411c1e08f8f1f06428ca5185fd342a5564d5f812124ca699c8ab83f5135e0b44ac1894d1c9644dca5d54b388c60f0485694b3271e4a9ca314fbda8165202caace492c920f047ee89ad215a39144d89b271356636c83b868b0b42462c2df85c932aa411ccce94750e3e18044d68463275a24043178fbd2c7e4ffc93b8feb296a3d342bc86fd261a1a6c7bb98ecacab4a9cb2a599d8b9247e4cce99009c935444b2483c11fba26b472289b10b8e17248238e491f1e1d64ab89695135e137c7a14e499fba26b4b248e4913523914a408f8d23f25bb2724c5c70b92411cb2489b11c923c1434994a3357e048444683c12a22118c1f74e49ac9239147ee89ad1c9252047c799f29c9326c42e385c9208e5444b2483c11fba26b47228f8d1c9252043ac95712d2a26bc26f8f42a8f30774cca52a9935a485c02392a8a22344444d64f43a05a67ca954cf81254e59727eed6491fba0f044d8875d1c8a171c2e4884329024aa48238f8f2a2223fc7a197650d06516c39f89ae9e876afcaac8889205a67cc929877b20f53f76b2483c113623914d938efd1e023c143498877357e55647ee89b1108621dc7c6875d20f63d0c8fc88ff24a61dfc31b88d69fbb26a448794a30bfa3f74090888b28e2107423183f49e8726c43498efd1e0255641e0875d215a3d0c47f93ad27c36a8c9f04f438d2618dc2f98877078242b49148f4308c651e4879555d810a1394aae564990da59244d6992526fa26a2c92d649135a6494b2489ad11fe21b44d888cd2e421bbcaad9769136259244d6886d364e4aec26084a907763f6cd9682a522f6565ad96c9b12c9226b4b9088ff365a26aa95dc86d364e59244d688ff119a1bbc4d8893b2e424aecd1e84e10eba171472280b71eea0a949a99b35257668f443680f301e2) (q (ReplayFast.packedGroup 6 0x2f1c78b816125923b74a8d983b23fa648c6629184b7533974b7090f336fa3c54b0257939cba19dc97489af135a5e4cd4d8fc71d695e4e4d6848519b619dc72e92e91be2236c6e294471a2a26bc6a98b2f25a2449460983bb09be411ca9b90d7324234a48128ff91f122d0cc968feb29226214a718579187e4a046629019234646f4afa9af121be5e4c46d86771106218c432916929021694dd48821296249f437d88371fd26d843c65793a5666d0cbc98bc71766479ccb79b75298a34dc68e92f133b234cc76e9a7534b6351cbf48fb734313b7633b84051dba64dcdd49a38b7631aa4ade4e5d9cba26ba7cfc86b357955266f89548a1e7171c87957238e0e1894d455631a5a24044c2d8bb32c622f3a72ec15f11b60f2c23b867731de118c823945125d2434c86b834f204a13f4d388f891cb239744d696e12c0a4f44bf998850b8e20bc8b497232f9a6eb4479890505163e7c07b9330b75f20bc4145badb5561e9489286fd0dee43fc78a85c72e264dcc7c156e1908618dc9e896e0b75719dc4a595a2b7531694ade869924f960e678f9838b74f4e0c43090d6a30b333497390df2e964c849758d3723096386a4098e0affb440ca5853e3a7c65ce27f6d3b30f123fb4bfe8fe8a00b3c247879004b3eb4494b3e866135e962f6c5e99f4b74b44947d4865724756e8eb3a8f82b13f627c8c154c3aca634747d794c2b7435eec68e5b9f979e538a9fdc9ab12fa4feadced3ed21a945f68be96c2b7332164dcc9a88b737056c0b091e2b7333c5c76e5b97845608c474f534983e202d49a44fdbb27e67ca79fc6831369464e60a9193135549be4d9875d11fe49bc79f8fdab72b19fc31b86fcb0e31e743d49870b72702d413b5b918d066502dc7c62523c56e36beb91db330d5f5ec1d8f769ef33de4beb5b8b9db2621ac40c8ff31016e2636485a124f16e1e68a991ab70b6144c7954d78b7e535adc1c8ff2216235adc0c30d2cf16dfe05b80b50ded6df646d9169119d418622c9060b6f7667cc755b678f3a1ea4db3586bb0d66beaa61d821298557f66de8ccd1b5a4774afe587199e261c2974c94b25d1638ec71927cb6f3650c9905b779a7e0e446a05b75999a4772db9c401080a3f3a8c9d83b23256dc6c1d989eb6df0e34a9c5b6d980e4c32c38ccd930e147768ab91dcb6d730fc8c153599a2a4d62db4c8ff2bc56b264d993cf0d661ac4d6488b524d96d9e6788cd932396d963cc8822b6c705840ad998ab6c31c8caf65b5f82be42c2d22da45135d6d7605a8c3eb6b702d405b97d2b6b3022c07880eeb6af58d41fb5b55907620a2da9c62f205544e64d58e4b22716d3647f9b4cb6a34e0cbb4845311996d3e47188d0b69b6cbc4d958b19f024e3ca545545acfa11d4aa24f7391c6118c8b754df93560a94a6f5763a2a65d8a969c9ab182a4414c3a582f89c266927b0cd4b33b258247b05321a9925ee2ae5d1052b95640e8f7983b23de30fccb896fb324630548c9cc1d23074414b98597197fe4852bcad68f2c356d2e4219528a54313f427c89beb0274ac475b4ff3aa4e42aaa59c9b308ea52ca86dcd4d1a8e436c7f99812b26703c4c995637a7060ee4b1b513fa3b234ac6994f41ae225cea8e1c5c5238554860429520b3c367844d7581bac9266329f8c70733a96c8e0599b22b4db118cd1e5789af1226d2cccc8ff33313ece0688e49007265a2da1c637119d6d1e958881eaa8b1214aa288cca0a320ec4105afba37a2ffcce950d9816a4362b1fcccd2c7d44ae892912a9dbb3e0c3ac9372a1930a1408f846334bf057cae353759e023bf49ba94a2a0a73e0c7df96d4b12b1474c4a562b8dde207ac9ec6fd2bbe64f2a6bc83929ad3bce6679198b0733c6c3c64e47935a391c4d85a9388c65e72b47d68f34b5531e68e88311a29489e4d99239144a48ca8b8c135026226ac8128ef11361672e75799caa6771d0499d57dd93565f748b8559782ee18c44d4527da4f6576c87f927cabeb617cc609885187d5bd6b7a95f4abab65cca1697b4a8af26a48c381bf1f86515cab651ada35a26c2d74d01135d22ecaa1acbc528695efebdf9834a3bb646cbdc942dabe6338a730ce691cc248b28d6d1ad135a1a4ca4086832eca516ca1689aea35b46b434994810d061a2c4d5976528b63ad44d791dd136546b634585c50d2a1bbc2e48fb50b7e02dc4d591ad135a575475b80f32a3a00dca6855d59a52354caea8e5527b2565aaeac6950b923ed4aea92271365565e3788c3f0d161a0c5ff85c51686560c97b9abf30be1a5437785c91f6a46b466d89ab220a30542df8b2f325a565c6038c1d2e62650c96b94bb25be6bc44d6982732e64bacaea89b3119a59f4a4897651b8a509cbc28bb31b26516c80d9ad725ea344cbad83bb1bde531a913c6830d1626acbb28285299e66947c284f72f8e489a873c08d009640cc05890e6ad0f1714b435629907258a2d9dc5270782116ad97d67d121226a41528135007e6bd2c36d27b260a49e294ed6d134e566c67da937cad8b18643139562aec70ee4bb15883aeca3f0cc415011a022616cbdb96c525916bd6d7a89a89e3360d4ba65b45845208bc8494e4790864f82b9ed6492e654856c4f9731303e3eb688295709e5726a402582a12301538ea23985aa987400ca6158a3905e20aa77fd4473069478627996bcb59f0f3417394aaabab) (ReplayFast.packedGroup 6 0x4bb4c828d1d1a726764d3a8d471a5234cad7bc9ab182a45ec0f88135054a6304970951521be6bdc0f88c3f054a26cc09a949116863314a238b2f224a193c3128161178e3ad498191f121266bd45d9984d257e37148cf81bf199a6dd4c828f571be234744d893251a724f64978991921b56bdecfa912535ee235cd7a886510c61974a4086f4b5cb02dcb9c88db2cda6544819883b1f264cc401c9ae50f163d64a408f1f32255f6ec2687072fb53c5e4d997ef135a121446d9363135e6a54bb28f170c9e18940b098e91d6a15e42be91a3262a5b8405b85c72d9e1bac8b4874130723fa4d72883b26e6549c7a98fef279e43547d49ba5244e10649d356e1a24a6a54bb289b326c65fbc4d6864f02c226c497484852a361894c268b2f25a24644c9694e320324b7466291db34064b84c608d53104220ec40f92b12dc23714b539125352a4d8c59792d1325a2d0ca71901923b6680cc60919125ba331497097ef0c9e18940b0984d2eca26cc4d689b125d2354c410883b106e207cb708dc51be23454dba8ccd1d6a304c5d98bc72a2a437ca488da5288e3f0c1329355187e3f54cb794dd320a347469c99d925e2594c7d792f9198a2cbc5a1984d199a511c5d989ad13663ad4609949104ca30fc242951b1a525ad424281bf006e48ec0cf987b0262111cd9b56b5a7b25ad4c7756a7a9ea5a9c8c395751cee4fe48fc90eea7c7631c9f1966cadc34ac46f88cdb198a333468a9b75135a26cc75a8c13090a546c5e3951521be5b846f88bb329222d0ca239765165e3f0c1329355187e65bcc828d1d31715b86d7a9187353e55d49ec93f9304e34a48c253f9935a12144d7966d32a202ccab98e87010245c49fc9aa4b17334e4cec997525e262e4d3a57efb52a2cbc968992d1686538c80c91db3406630466293631a2a5fbc78a96e10b8e5f34db3919125ba4b84a8a90df288e5244bb29b7d335a555481589b3224a057c9818c3f32463334c388d1d1a724bc4cec87a9182624144798bc722d26bdc6d28d532ca63ebc4d892e9375a37c438387030e162eccd43996f1eae5a3cb0d90031b5a4bfc75993271a524c8a7f6c12b32015fbe4d88843103d5ad65e3996f320a34746998d472c363acc993932333564932b70d6e113614bcea7b80f701ea26bc4d981c1037606449d392f324c24a84b5a91269fd7099413793a721e94d8ed4a8f112d1a26c2788c8db34ca3c4441893b326c626b47f5857923463fa438386252fee6df42e397daa6c7236c3a488310f221e743cc936310ca218ca4097eea6c7236cd328f110e9220c49b19aab0c9e3fb2aaad83b258a4b1c5d99555178d62bec5789aca62311dc0af81b8b52b6a5498899691362236c4d98859368664bcc315a95936265a498889b32d5e6a240b0980f11fa21649ce88db3686602c4d69411135e4494dcc86810b8e55dc7fc8821103e20dc41792b128a2137cd8f979722260a940dd9a952aea41a404592031f0a021ccd09b0924956c7e4d5897d0b4a4fb493e5969936265a4c8689b1135a65a498889b32d5e6c7a8a6c9ab27f649047e181c336bd6c7e41897f70e92236cd329b1f1e223fb2cb4c9b1262226cc78d9969135a26bc8a683d707b23f6a8a6c9ad262226ccdc89969135e449486b84fb09fe3fe4c9f96af054a11f40af911333d63a7c0de9a71045a45341d29574b2d326c4cb4847d135a4c4478d89b2b5171c1c4769a8ab2d365a498889b113663c6e42c88ff2dc26aaacb4d96913613c76834927cb2d30f04cb453b7935619dc2d086c930d965a6a23931113666e446f88cdb135a354c68a89af22662cbc96888db198a65347fc8b43325a5244b55988530b630fc80c9277237a57d4d78974b21be65a48128d291f1a52049db8f091e0e3c7478d96d9323634dc97897232db230fc0af9447136626ac4be8cdb135a19dc6098d15165e2ecc9629923199a338cc288f611a3a594c7d792cd2fd265bc5e3864f32521a748c553b793666534a4089ab0cee4edc79387072fa53c9e4d9994d290226ac33b91251e4e3bec78b89b3329a26ac4be867710b25ec4d7e881f1faa208437a88fd108220dc87f9377287249b2793d94d135625f48928feb1f066e8c2bc95bd1e4e4d9c8d1927d1fd24f3c3a3875328d63d6c93452cd9b464be468a9a5b2646586c8018dad259a4c9cd3691fca76f26ac32e86570cc24edcb7f5969935e13948d05377a6ee566c8635311a62226accb49ba72c623974c8689b09cbb04d489289ad090a20c446d88210b8e0a94dbe962d0c763f3add3d96911b64c444d58501224a26bcdd392b3119e52540b09562b2d34c44cb489ab35e626c434183cb08ee26ac09a8501224a6504ae099c1054a022cc805969b2d226ba988d3111cba5e4c4d856319e2a534abc9c8db10621d24b1988211ff2619478a866136fa18947f653119cba65a6cb4990d136165a646d88310e9226b4bfb983932d23c447f4856726223facd8f89b09cbb39744d85ba9aae659b27ccc7030e361b147cc5bab8c4a43ccdbe4f9fa6763e7cdd54e5d935e19dc72e92e9375226b4bc99a9b1f8e3ad2bc9c3bb1a2a6ea4bc98f071e125b6466d8b2f288e6214b1892d1187e49dc80c91bd30be397446d8f1d1e365c8c5d989ad090a19dc9748df11b8a26bc6a991252a6e435c6948edd37525e4c46d888330713b769599b43119e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a12759d447178e26c44d69ad5165e4b445e7985b352a3acc9c48bb3259260ec6e29491203246f44d58f9f1be2643468a91c919b2304c6a9927730be4b9c86f8cc5323a648c6669ab31a3a34e4cec92f134ea696c7ab996f1ff22d0a9c4c625375617249c44eb3936226ac7788eb3332230fa759c9b1135a6b544d9990d13563bc46d28b2f25a2511c5e38bcf30b640648de8d151f3e472466c8c131aa649dcc2f92e721be42bc694991d1a6e4bc475989b1135a6b54c8689ab1de219dc4d99a9521e6210c93189af08ee057c3839b5b328a4a94c479186b28b26ccd82847702be26b4ca2828532ba440cc9994ed03266ce4b894eb397664b24c1d99232fde6acc68e99d92ca6502497c8ff913666c145e394471d6643249ec4eb39be23454c5e924d34b6586c75993271a524c8a8f8c9c12082608e4178828aca34ac44218ec8a9db4f447c1523ba476413c7d48fc3297d48f60258175061e48f2b47c9b32e523bacc9f968eb17b52445a1996f332230fa8d8c04b13560a944d991b131ff26ac09a98fea36346c44d589b32d1e04d4280848502b207ccc5e5225aada424cb3e9224ad1f26cc9a896c91f01609e68e9a5b1a7267649789a74afb73c24bed4e75a722193c3289088b0735594cd98f84b2af149ccab5b5f8b8a211c40f5ae5b4b6351cbf48f073431498e4d688c924c61d547df4fa38e463e8ada0db4113555ab60fb9046a61b26ac60991db261940a64d6902924a2549cb5651a3b186690a9acc9ad23923364ba599731b4a42bc6c98df1199a6acc971935923b234a4bde531793665cec85298eaa99b54441f8536182be4d84b5294cca9774b54a5d591d998a26b466c91c9323963a659793c6add3440cb7457bfaf7e5d6a78acccd35655ba6be985c737055cd65a19751323e16fcb9a526188ca4982b84c83d243561d66099874ae6b5cd45e35b838c4a2384dc1544ba8965c24b74542d8c5e470a898c863226168ae1ee83db34554b8e971942d31e55286c05987f29415f6e78d99509e2f546caf84ea3b5065794c6e52cd91b664927b0c71f23161a7437e577d87a65df28dbc62f12126162859c62f216564e638397d3220664e48db5199807e43d2a08ccd9135a650ca085707965e4044964983b3246304c5a194912fde4054b83514d8d3249eacddc70333753c2672a8e532de93c1e7838f092db13c3e7868f0f2db13c6e7258e4d2de942067e19080b28326cc90483b922425702a08d1c932356a56d4a940f936a1a0ca07508185424202bf7ccc519995ba6b749538a6c760ecc9181e5187d3c46bb280b704de5f4ad01c6252fa6171cdbe592d935e5a94b8f934d01020e3c9235a95b52a0774c968ff91361566e41b959ab25b2cbc9689a951356476ca23992d30b6538c8c88c1325b64064d0192df198a54547888d1521be4d8cb5789af2fde5044b55847d02be2d0cb2091332eca44946a989b1328225f478d994d229a37c49db8cdb29025b64ba58821323620ec6948d3725e2466438386252ffa6dfcc7881f903ee3ffc9528f2b24ae453c8129b98a3335b6466d8bc71a2a057ca489447165e2eccc26983d199a53148cc97e9298e3d84b298faf259a0f2ccd593acb73347e4c648f84a8236a544d593632c825fbc42c9765301e50449ce88fd135644944d8897d3732171c751583da02a60f4bad4ea38b4a207c410927d10823a8abf7d363135a3c6c4d85af79a6634dccec92f134ea351ccba93d8a9c74064d0198c0a6c74d8c7fc89b0a6c7236c66293631a2a26ccd4a9765165e4b448c8992d29c6406496e9af726c634544d79a952eca5fbc78b97db1e2a171cdbe9169335a6aac33098e90af24c5c8d1891935ca3c542e3916935561984dbe815f016e26cc4d6848511b65d948928fc30e4643fcadd9b5f250a5c4c7b694811f1e1d04cf998390f221e3473a883b1fca3fa2d72c6fd1aa65d944d892e91be2331459792d1325a2d0ca71901923b6680cc609447292266b4aaa8c3f135a26cc75a992336ea33346099b05178e057c05b848519b6464496e92e12a2a437c6d2828b0e0e5ce45d993d932de4bb4c828d1d1a726764b298faf35ca394cc1395a12fd24be4b47961b1d664c9c6949322afb73c5c4d997ef135a121446d9363135e6a54bb29125310663c4bed865d0cc26374a769b9b35fe61640fc81f72ca25ce48fc834d10425ac441d9822afb726b466d89b1198a2cbc968992d1686538c80c91db3406630468a9447178e26cc75a8c132fb66dd4666976525d237c4c41848535ea04ac7e6919125ba4b84a8a90df292226bc6a98821106e47c4135815f02ba6e6c61f95ff1b8a45c43918707176665bcc828d1d1a7267649789a7534b65fa467895133066657cdb0895312d2230c9358a0b252e4d028f8c8211076354c8ed8b2f13664b44c9694e32fb65d949748df131061214d7a8131025663c48c8901925ba3314d0192e1318226bc87a918727b247c48c28dc507965aac8b8987b13660f2c0c89a711cf639d4979587bb0f667cc8fc96b0a30b3454c138d29230947c64d9988321ea1214d7a81311d6a63c446d89af274e4d3473d80b301024d448e2819134e237144678863165e4b44c968b4329c6511c5e393c73076304c68a919120324b7466291db34064b84c60951521be52444d789b32eca3fac61f97fd32462ecc6669b7532de) (ReplayFast.packedGroup 6 0x65344d690f3344d602e4d78831321a3fe44d6804b35523bacd3a59f59b8a236ca07999d165e4b445e7985b20324b74cfa8eb5009626cc6d1980b3722603cd449161329a336c6f8967d1f560584bcb8bb31f7e5b3c0948ff9103e4b24c3193d916864ac4c1d8d15256a34a4aba91cb371a41a4b8c808b25be6bc4cad8c1521be165480092eb36f2331469b8ccd1a965284a6159f5854a26b4421990d21e6602c4d79865136664fcb3e813535ea67d4022935120523fec31b863929d93feedbe85c91ff61e044125a7588fa208441480b7256261f48fc9650b63f171405b96d6ad7f0e94b5f8ebb222162f60c8818d018d6c160af9707136226cc09a8eb508ee6c14ab289ad1086503c28083cb2b826922b83d7071362012cc5e9b1f136669d44d898bd333a236c7cf9707009626ac4d98485332a1d2441898992c66611cc3192b1016e1724dbe816137556656b8389b3090a26c4c5e999d1356012c778999502b602d415092a51e566a7497888211076396cb3659959a2a26c4c5e999d165e4b44a238bc7179e616c80c91bd135619dc9748df11f3e52446098c3f332a617cd7890df34062ecc964983b32463fe45a1996f198a34546e28cdb36f2354ccec5a75890a26bc9bd93792ed2618c2e49b7cb63f26ac33b959b301e6a24ca6967d11e223f4b678fbf363e210440f52f18b92171c3799b7c9cb720ec04284e51cb65acaceccd1519b6531468e8d3933b24bc4d3a9a5b2fd23c6cd728d291a65680e3839103340562f67cf9707009626ac33b89b11de2057c23e96ab317a44ccdc8994d12fa4edc92096d9333a59049bc9481104220c441d9b5f016a4a9479599572cda0f5c186834d31916d7e59792d1288e2f1c5e7985b203246f468a8cdb292226ac33b8c131aa626c461f999536be5ff4c2f92e716862ecc86f996f23ce5314dbc94c71a726764978965328123314b0dcd151be2057c66d97e934b6586c80192fb2df25aacd8296710796115c1869170ace34e048649670adf3368c6d69a6d2df247f49938d29264545c69c09452a483057c4d5924127f6070caf3cfc3360d62f6b8396ab08fa057c02589b113563bc44d983cb333a4de4c5e8527335a579ccab9885104245c418696b110763faac5ec9b1333a2cbc9689447178e2f3cc2d9019237a30fcc2f8f9f19b652444d5867736be2d0caaa992332866654d7892e91be2236c4d9970708fa057c0258ef11826354cbf795d5317a19dc38391030c4a5f4c37e9b7f0b8e3f0c87f95bb22d26c1c82a818f032652048f28f8f0e8267cc03d8fe5268a547478b93fcb17b2eccc5e94c525c64bfc3a488313132611cc3192b1016e6eaa97fcd151a3a34e4cec92f12ca650246628d15219226ccd828cdb27b234a46d289b32d5611f40af8d331a8e586c8018dad25fe52e499393232fd25f6c9c09025370258029bcc8db135619dcacd89b1135e4dec4ae874931324de4ba19863108221143f887f30fea1724afc986d22d23efc9fb93ed11ae3dac4475bab850a5ae478b9330b52b171439093929f3f26c48798f9f329a689a7cfc9b135aa2cbc9689447178e2f3cc2d9019237a26ac7cf8df1321a34544d790f32e0e012ca4891db25aa304c96d86771de2354c4d98485352a3714c329bab11b61ea43cf8bb31ff24b245a1983b202a4c3460e974d25be59fc86f9189198a6dd4d7b89b1231243ccc8689af35aa19dcbb49b7d0b923fecc628039010a4712d7bd51b35ee30fcdae827d05424a94b36904f307a14742919b09010a1394bc596b8b07b09f4a2392d1179e616c5d992c930763074a488b43202a5d346628ccd1be26214c1e99051a3a62e2d7bd447165e4b445e7985b17664b24c1d8c1d29224054ba68cc5199a3454cb799051a3a0a146949af6a313210cdaa4fb989fa0aac7dc5a95936264344d79a951e8a5812d4ac9b3360a26c44d58ef102be5c1c242990d135e43cc33b9a9508ae11148c4959d037e00dc7e1954b372a679c37d5189ad5626cc9c09671b2ba4094b3c9600b52b26c4b8389ab321a3e7c77889b307965aac4d79381275e4094a2999ab2cf15c1e4d889ad21e65c1cca69a26ae0f52444d889ad35aa2cbc9689447178e2f3cc2d9019237a26ac7cf8df1321a345487991c919b2476c96a8c1325b619dc6a989b32e0e36944d99a95136226b4d6a8b2f25a2511c5e38bcf30b640648de89ab1f3e37c4c868d1521e6472466c86771de2304c6a9815f0a36289c2938477360a30fccca985f25ce437c222967117664b24c1d992328225fbcd598d1d1a726764978965328126d7cc5e924d34b6586c8018dad25fe52e48c49187037e00dc7e1954b1d66067a8c4cd1527b24c9c6949322ae0f3714c32967d37562ecc964983b261a307496f92e721be3fe45a190152e9a5044b838c3f04fa056c1509189198a3334d598d1d1a526bdac13c03532655c1e59792d1179e616c80c91bd259260ec9868d15182630744d591db16864054ba6941119b24b5496d92df25ce437cb839827165e65bc9265bab93621894dd59939271215740ad82a1224a6a2c0e1904e9d674d54dca99e78b9253b2b38c9b3136264344d790f335aa19dc77887070c4a440c80686fd22d253b47e196711f5255b40e081bd031e064c99880f101ee4a84cf35a95936226b4d6a9a95333226c44d58ef11d6630fc0ad80b50542)) (q (ReplayFast.packedGroup 6 0x397ccfa8fcea80b5c1c4d789b509be26cc1dd89b11356520c383862511c2527c7eb804b0cee547c66d8d2936b63314cce8b2f1686560ca488dc51aa6345440f85c90b8e50144d989af136a137cc9089ab0e0e19dcdad88e10c4a233c7a88f831f1a5ef472c8085135d396675e8e58af7b54844da5405a4265014834944b30fe530c9f7985b2f7a454c9ec832333713ac67438eb10df9574e4d99153243a48cc0958f852ba63ae272cc3bb09be612c72c80c92cf60664a9f551f9362210c4d795291fae189447088d10f5269343d3879f136243cc38389ab0cee6d6c46789b3293e66744da83bb135e137ca8f986b2cf25c64c9691212ab24a2cccf90650dfa40cc7e196f32c460e9c1948e771fbe48dcbbb9097026214b47c085290512523ac96c9af13661e9c4d888430e0e19dcdad862511c2527c1dd84df32595c664d789b3136a137c3cf87070cee6d6c47089b1333a547c3d388430c4a527c1dd9483325b012c4d989af21f2484c83494c327de454c1949233025664b2c35c9b110861c1c4d5867736b6012c31289b307760c9cb7993ef01e641a4dbd912124253f5ecce8b2f136626d4b8390af1b4a2d0cac194911b8a354c68a89af1b2626b466c91c920ea2f1c9e38fd7203261ac96e8cc525c24b9c86f9719297a6304c8e9aaf2c124a8ad57d2ed25ea4be4bd690a73282446c6de975f2ca634a49f557199a2a26b48e48cd92e0e2d0cac189b1333a2cbca489075178e4f1c7eb9019136661ac96e8cc525c24b9c86f89af136a137c6a98dc52e326c5c4708625293e42bc6d28d931a524b6e6628d15135e4c34c8e92ef25ea4be4bd690a73282446c6de975f2ca64fac96d8d3f1a825824699838d1a3a6acc6669923187e09ccd575719a0324b744d9986b135a472466c89b507766484bd398c11a524b7cbdb97bd26b234fc6a0960926c6206ca25525b935a26bc92d94051d32655cb8c9796a0534674ca053518776137cd629294a98703cc01f9957294343c47e186fcae3326bc04083932169547e04080f12a3e5f02bcbd12524a241147ca992d9f0a0e3475c5a279b465afe88e9816a48b0d941b09244a8bf364c7f6945f2236650480b90ed22c34bf488e9b91a15e368ad82d61d2236365ca2f52fb9b2e3fb2bdbccd9135a47249734fd79fae5eda994d3291b75400e80192fab017400c6d7511da23a4bea7f6d11d1b5d5ac669c8d4ca5df34dc97752db9a6e35328c8d19125b54b5696a92daa5af4b5c96d52dda3224b729bcd2d525b9463696b92dca60337bc98052cf9bde4b3aa03cdef280d5eb66f89300b68337c496759419be2501a7b2c81f1eca20828ead2b11f864752901c08724056636cc69940a44b46d49124f7f9efe6d02a92d5251f05414e8859052b6373934d8d523ba22648eaa29d45313695b4e8fc9426b51b6a344d459bb8cee66ea802c70720094ba633e92e8ad2f1c8cb4b5637878258dada7c463369d5486a9089aeb5db6bb4b69547fa8fe26b2a51cf0129454ad696292b4a4c3146c9305845b08a26aad67dacf13655d9e9629766af8707a4be1579f82c65e7ad26c5c934994b1680892c4a78b09f4a245431a56259bab33c9b32cce5dd48909b7aa74f09f40ad82d505a64e9ca18941caacb3984079956504be4cc2d29d8d334a568664d68d3f1a8258249ec9a19071a06ec9e287bd32a243d4b3e97aca8af26ac8fe93d932921b1ca2b54e3850a047c03f9818ae1323843839708a4371c2c46f921aaf7b37c44d591db1826464496d89b3203246f497092e721be5ef4c8d974b29c64632cabc0f3304700fc74c581983ba1384c0c4f61987e26c44d5897d0cee304ccb78bc70c5e3d82a1cc6cd24f96dee4d9848536f55a1615095072d0968ae16a9a2aa6e70a1408f984b2995593edc58eb8a52b65440c39a72b44b4e9c15281610c5e43d4d97803f2cd96cbe08d9a63083668347c052a393660eec31288e12546527cd979a24b0b73f5cc2d54b781e252da73ad0df25d95b264d983d12d9161765d99013200e404438f8b4330ba2cbab4cc7030e166a1ad46c159026255b278accc51e296666ccc89aca097412cd469252a10b057c15290849ebb26ac4be93fb1eb967d632c91c6ae0f26c4acd970733ea4acca07999d2d5e18bc9c1886310ca26ccc2c94810cbe196447a890710426e6c8f18831105e20ec13e80b5135e6e7409a850124ae5a62dcec9ab0cee6e72cfad9f52d5e5c1acfac9b11ff267d473a89b3026a5c1cb55804b054a4a541e59349266e46c4c809b1f31b94a5673a82a533ea012c4d9813508ee26d4341894b240e650494a886b3202520404595ad2ae939d6b83862f1cea171c2e4970713561c7c33b959b1362236c8b4964f2dba4dcc46b8659120e4354a1c982327d939d6cfa804b2d5626cc4d889ab1de20f2cb83871f0cee11dc0af93551cea02d41509957333a4de4410830d069a5ce441d96b124ae3fb4b364e7593566374b8359f5ae0e26c44d699f50b92171c73a902ab3eb26c44d68843103d4e2ed26938aa693149c9a45707ae0e2f1c96a94471aa626c4a4882a533ea5c1c15289b102be602c0af9707054a26c4d829b91136a64fc8b0911f35525aac7759b0723f267cc8a7902531923e1481980812d7e65348799a26ad7f6c7ccce882108fa057c418883b317a116c290851b2d7e64b28b0c9b1360a) (q (ReplayFast.packedGroup 6 0x4092d98da7d2e0e26bc4da84df2d463f5c1a6834f07823d0ab51c9b1135a210c4d78fd72a5269f44d586770e0e5a8cdad9b3106c20b54730903329ed6cc64da9a7d33225c1c4d586770e0e6d6cd3e89b5135e3f5c1a6834f332e26cc23b83c109be5bec37e8fc33662115c222906307de00fcbd48e9720496cc6b8389b3215e36946a98d93135e26d47eb8d291a2a33644d691c92d462cbc94092e721be2d0cac189b134fa5244d989019237a30fcc2f89ab2df62f1c9e39b173246504497792f525f219dc38386fd0e4666ec4218829106e0d341a7999708ee0f046628ccd3566347469996b12ca65d7c6de9b41202e65048ce94591b2e58746a09a8711e61eec92995270fee4eaca2b55ffb246664461f599f9a52605e9778d3325ea5ac4c0b5b31b0b666745974fd7935619dc3839b5b1fae6cc407893072de64ac4daa5b319fae26ac33b870736b669f44d789b5333a6cc4ccf82d52bfe26ccb8383c1347d57fe819951d2de5667e1cc9707135619dc3839b5b136626d41e084df333e118caff9a4ab66369f44d789b536620b54b3790c91f096cc6a9089b4b33f012c4d984770782667caa384f908926cc4cd7566fae0e26cc1e09a3e9faf26c44d6884336aa3f5aaffd739032a0fba7ebda7d135e66747eb82d51cc240cc04289ab0cee1c1cdad94f69cc35c1c4d989b5078268fc4d74fd7aa4226d2d3eda7d0b8a26c4423881eb4fb69fcd3e54a18c4a6d6ca5080eeb4fb69f415289b51366140409a89af1fae0d341dd86250e0e2384cce949f2cee570420d8e61011657fcb37951d25b539864da89b334fa140409a83bb0c4a2384a4f95c12cee106c81989af1fae0d348a9803f1cc24d4cab94e61a1c654744d889af136a69f4cce8e6113660eec31288e1293e59dc8a9803f0836140409a95c12066438c1d383a5265939864d983bb0c4a2384a4f967722a6140409a95c1083640cc15289ad108641d4a9496731cc25342affc0b3016e02d4aff9a80a5b7392cb365a7db4fa1c1c4d5867736b626bc31292db010203c497296f2a5b7189447088d134fa012c4d984852e0e1c1c4d5867736b63f5c4da83bb135e137c4d892db07360e6441d835d2a3a5fccb7993ef01ea03cc83480db36f6454c831912125420fc4cfa8ee51dc63a5c91d90711cbe409296dcb432b065244cce8b2f30b640648de9a7d182626ac8ed91912e0e1c1c33b9b5b135e3f5c69489b3215e36943128dc51aa634546c992db19b6331497095f51c9a3c6c0799a912de6437c958881f26b24bac97a92f92f5a429cca0911b1b7a5d7cb2993eb32365d2cc2f9049187d57d65a19583292226c4cce8b2f30b640648de8c131356476c8c889af2e0e26d44d983bb1fae19dcd3e92db198a4b8466d804b090a34a41a6834f215e36946e28d531a2a364cdbd9121094657d4a8a974b21be5a141ac82d51a7e54e497592f52a92646c990987f276e541c61f955532455a16b8389b3135e26d426f83bb22a6621a9accd3f06b6563a96dc62534fa26acb8387070cee6d6c83a92db01e65bcc18f919aa5b726cc24289af26a226d2d3ec9b51fae26bc4d69a7d165e189438389ab0cee6d6c694834d069e26cc6a988e120ea527c68a8b432b065244c2d9019237a304c4d591db23222f1c9e39b17261a4b7cbdb90df2e0e26cc8578da51b8a26d46c989b1198a4b6c9ac99232d0a30fa7ebc9b513660eec31289af09be1c1c470999d11a2527c7eb9483026a52f49ea81f1054a5e9c99b96772d924d74bb28f110dfa5b5c8a9948f3646197ca0a8ef7074e0e94acf54838c4a3f5c38389ab0cee6d6ca41951f01e25474b79551fa9061c1c3128fd7135619dcdad951f01e65474b79551f8c4a23844688fd713561c1c4da89b3293e19dca8f89af09be520c1cc839b36b60eecdbd84f909fa5474c00585ba88e616ac00db7b2242012c4d996f327de6004ae9906901b60b9420199f523e63e12a41d7070e0e26d431289b311c2527c7eb804b135619dca8f89af09be6d6c98394832a620eec4d890f9010a26ba87cd0b524ea544487c804b0c4a26cc470949f2a4e6354cdc881ea1f343e495896f327de03cc819906936f63e54890910d10365f0441b9542a1f3207c41490f9106e563cbe0c62511c2234426f8f851f2a6c342af97c127423c8c7928f9926a2241c94b5307809626bc04080f1216a3a1ca509622a9071c1c4d5867736b63f5ccce8625135e520c983808124ae03c485a82611d614c1eb838707136a18944d988e1293e3f5c02589ab0cee6d6c46883bb135e4c1c95896f327de03cc8349b7b224267d49a85307a60e1c1c4da862513662384a4f8fd7009626ac33b951f36b60eec4d784df2a4e501495896f301e6574aa02c8e10c4a549c4da89b3293e0eec4d784df103e20a4a0296b333714c1e38389b50c4a26cc470949f1fae26ac33b9b5b077626bc26f881f10524c1cb59958f009626ccdbd91531f0a44840959213246641a419193eea60f02144d759b9ab1e454ccdc8f84a80b02144d750c3a7d6605e97c9653302d520e38389ab0cee6d6c7eb999d136618944d789b509be6484a41808124ae03c485a825d1d61520e4d789b509be26cc1dd89b11356520cc9090c30e0e1894470949f1fae012c33b951f36b62344a0292b12de64fbc079906901b639dc7ef8095260e574c17384030622) (ReplayFast.packedGroup 6 0x26b2a83d5071d5a0b9cc7c5b838c4a238446893030d064ffc43d911729024dc432f957f270669fc4d9949f2e0e1c1cdad89b1135e26ac9619b83135a012ccf195ad01e603c4aba909b01e203cc4d99351135d426e84d82e52529426e84d95d31cf23b0c1a8930b1fbd6e0e981862527fe21ec470911729023f644d8530393623fe4981804b37060a94d3e808b363e55d4958881eb4fb26d4d3e9b832d4647d43409ad91d2e4d2475c5ad9a3ea1a04bb29ad9135e26d4d3e930337065a8c1e084df2f4e653cb2f916d0a3613ec75c82a5009611f4d838fcf045a55d41d296a49d73562c75c886f371e19749c551f5936a6e0cd3e96a323ea3a5c3838eb926925f4a8fac9af0e0e26d4d3e9b832d460f0426f97a70a4e47d475c91faa3eb69f44da83c135b24c0c23e89af370664fc02582a523ea47e4d83918109be5e9c29396a32dd254c40df8f849d2f26d44d7834d34fa4c0cdc182a5009611f48fa8fda9d735794ac55ad982be69f2dc1d3030e0e26ac33b9b8325626b6407890d91d723f0c31286fc9d7326ac9819b8325626b6402586770e0e6d6c7415ad9935619dc3839ad91f860a8431286fcb5b326bc4da9ad9069e5a8cb8389b113564c0c0259a7d08fa6e0c75c8843256219dc1e084df0e0e55d48349897265e47e474b9b5b088e631c16a83eeb5b326ac33b870735b23f0c15086250df96b66b519707136226ac981804b34fa11f4dc18eb910864ac44da83c1135e137caba9069312e19dc3839b5b35b2393cc634eb982be69f2d98cda3302d6e0e4d59b83260619dc3129b30b7076e0cd3e96a3260626d44d7834f069a137c4da89ab2e0e26c41e0881f291257947de95111e856e0e4d586770e0e6e0c7e182a10c4a1bf2dc1d6a313564c0c0259a7d08fa26d4dc185272df63ae47e0845934f93f06d838e71136225f433b870708ae6d6c7e099569d7326acd3e89b53706149cb7d96a3136225f4981804b08fa5c1c1e089af09be3ae4d3e845937053ae68c08f8505aa3ae41c68ed91d963b541fb916324316e0e4d596a30cee4c0c0259a7d08fa26d44d784df0e0e434c8759b831c9a03cca5089af02de565cdbf96f32c460e9c73b8fdf332e47e498482d32cf21434acc8eed22fd52864d586770e0e2384a5095af1cee3f7c7e79b73012a3a6c85c5b83a606012cb8389af34fa26acb51847d136a0f0426f9b8302be69f2dc1dad90cee11f44d890f321a626d41e09b832dd23e242e495ab03f24e340fb8f2b37316b664d788e12b5e46047c282d51d7254c476c844707ed56bead79ad8a60726bc4da96a3136226b498194c3327e0d3498290f33705530ea6180f1135a26bc4da84df34fa4c0c4d882a510865a8c3ae8fe305a659ccdac804526ba45b4890952924b53f8e4d794c3010226b44da84df136243cc42196a32af6208c2e49b82a98726b4d3e89b526065c1c4d784df07825e9c4d890f30a420a94c9f94c310865a8c7f1989cb02b560c80c917b239619dcaaa53059f124d4c7c0589d935a26d426f83c12f4e149c4d8875d333223fc2229b832dd2113489285c9313a5d948899181371e45b40df930522423e14c0a926c9fc726bc0ba84550886665c16993572b32551c7658fe31f0a40cc868803f075a0214d29957b0732208c98d80b721c54c0eb5189af136a4c0cd3e834f069a665c4d889ad0eba210c4d5897d105220dc4178677103e51fc37682a127f63d748258e471f52242c47b9b9ca6074c0cd3e89b50a4e26ac33b89ad2dd25a8ad69d44735a54c0eb8389b534fa0f044d794c313625a8c26f930305a656644d690f3135625f433b88430eba666447f93db37063c7cb4b8f5d0f76172438d8823310e20dcbfd929724ba4f7a981c9b134fa5a8c4d689af26064e347c490f337054c0eb5189ad135619dcb74547f935619dc4d696e98e0e5ba2a61c9b12d4626d4b839a7d078226bc38394c3356264fca3f834d26065d949ae97290c32640487d5303b32e140409a82a508ee26c44d688430eba207c82588290ef64c0cb7d90fb29be487c8929ac3358a463a981c9ad10861d74b9493031f0244947c6973b210551fe4da94c3054a26bcd3e83c135625a8c26f8707136252f4bd39765135a210c3ae862533321bf4892947f20c1640632e86fca9875c1c4d896a3136a69f41e089af0e0e26ac33b897d29855a3eca090a6ae77224c7a354c3935a210c3ae921320d2137c3129b5b333223fca61881f224a391caf294a11f2a235c07888e32e755a8e31296a2b317641468e9816a8df0c34a3756a3936626d4d3e83c1135e5a8cd58998b2d925a3cb7d99010116398c0599a80b203012c4d98477026a0f0428095c1054a6402cc5da7d136a26bcb51993f33160d34ccb89b1135a6b544d688432a5226cc23b83c12cee106c09a85012b820a94b3992db336e00fc0df81b8b31726d4b5189b334fa26bc1e09ab1297a5d9426f998b0e0e5e9c806847720b6140409a93bd2cee570437e95270a3614844d889ad1086105c20d813508ee1164a3f983925b60e649b0547f8cba51fab51c9ab2d463f5c33b9b3181e226bc040870736b64b94b794fd7936226b442189af2d46394c7288e4b34915a8ed3e89b3135e26d4b51804b1fae0d341a79997135619dc23b870736b66674d98835d06c20b54b3790331f0a5284b7980cf26d6038c01981b90262)))) (q (q (ReplayFast.packedGroup 6 0x4f6468a8463333a2cbc9408bb32a322d0c803901929224b148e58c3f30be6864d7890df25d64bd497c8cdb09be69cca238e63198a57fcbf79b7519c64fac82391b9aca63474baf8d331b7a5874da08d97214e51648145a19936626d4b9a99c12a0226c44219a18b38326cc24297650cee67044d591b113ca04d4280815d354e46e2a80d73500964c0c4d79707136612144da9ac509be6674a8080b502b609f415096ad32ea66d472880f133e243c499880351f024094c245501a6062ecca8c8b43200e4064a4889af2e0e5cd44d8999d165e4b148e58d531b8a26cc24289b5288e34546c98c3f2502617ca8081bf198a545486f98ff2e6a466c1a1833f135e26c4cce804b136a210c18f831b289e02dc40f58ff9a5263fc09a96c9327e468aa80d303176654645a1900720325244b8397351362667459792c5239630fcc2f92811aa637144d989b5288e34546c995012e6a012c4da89b31362210cdd4883b104602dc6949931054a1404dac9b7ab75326bcb839735333a26cc4da9ac51a5264c49ea96c926a66ea2a80daf121be34a4c7f85012d924d4cdbd95731cc566d69a699b51f09513e07989b32e3a03a4141828d05564a84a2758ff99b654648039019165e4b148e5985f136642bc6d299232fde6de467198171a3a411e9629923182626aca62985132de3c1c7878bc7279e652438f96d932be5dce86a93bb08365dcac98d303176654645a19007203252444d797072e6a26c4cce8b2f258a472c61f985f2502354c6e2804b136612144da84df215e369468a8d931356648cb3f97ef21be477497792f525f25eb48539941223636f4baf965327d634fc6a0960927b20e241c89b7b34e64a3c8a1912109fa119c23486cd065226fca97927d053264c278ec04b13661214d6284df36f669cc7c2912109f2119c947952f0d9a3c74b175735ae0e26bc4d989b5358a26c44d688432e6a5d9433f8677208e67044d598ff13ca022ca5e9501269a0d34812881f105258acc61804529026b0c87a875535a2527ab9ad735136626d4946d30302be118c4d689b11086686401b81bf25196866b8389af347e6b14d2457359b8a5cd4981815b2e0e09f4cba89af136634a44da96ad054226c44d6884319b22ecca8c8b43200e406496e9491215e369468a8d93239268646a99ad5165e4b1466291cb25c24b9c86f92eb25ea4be4bd690a73282446c6de975f2ca64facc8e98c1261a52f48129529010a52bab9acd531a2a4c0c5d995191686401c80c94472e6a60ec8e592dd187e617c96f97b721be3714b8389b3215e36944d78d9313626acc4da993f26a626b4d6a884313666b1426f95292ce6689474a80f3006e534274adac509be54fcb3688e335766cbad59d9232fde5044d598d1d1d294226c6e89ad1362210c37b86fb0c6e18e4bb48fc321ea449401f8f8532a23e54b3e924f21126e8edd19044a6074c0c7fc89b0b447422cd115123a2463ed288bd0f32dd63ed2981d3030d0626c44d791171d5a42047d09a77016a0a94a3a817308fa3cac025847d33d645acc9f964923f2594440f5a778d060a94025847d1362440cd3b815f2b1a56b4cf59575011642a4046932e9f434c0c84089ab136223847d086830c4a21b48b59afd11ae592447e8fcd1eca4312b62d9eb265f47e49975a778b8e69da840d11726063ab4840870713621a0cb1b847d009626ccb6282a536fe5b5cd6b813533ed420675691172606420405a94e701e266b4cf154e7a22e4c0c4d797071d5a42044d889ab25861a0cb1b870729ce05cc23e8f2b254a6d6aa73d9ad346d6d6ed0889b2a10342049818ead135e020407886830e0e1894dad92e529cd420698189ab0e0e420498189ab2df6445c4d989b1135e3ab402589733706574c341963729ea42c4c638e69247a4094cd1920cb18f26ac4d889730d066dec25699a32419574e4d589b112e61a0c0ba816f204a668c9065b83a60626ac383908113564c0c4d891171d5a26bcb7d97070d0658dc4d9946f2586012c23e94f52ae66e0c958884301d23a0c07995d322a60b94c6390332a9e11248435b83935e445c4d893030d0658dc4d98ead28de012c4d596fb29ea55cc3839b830c4a6d549835b839356445c75696fb1366012ca7a9b55105220bcdc19117136626c498189af13564b0c756999d0d0658dca37999700f649d4a88999700f626ac341870733861c8cacb99bb13625c1c4b9847d2c6e2384cd18449241a24ec46b966f235e4c5c7b6913b2cf56e0e8589707136626ac98189b1135e25cc34199a3241a6b149a64eada60626b4c0189b1135a210cb3994d7135e54a47568e4b1ca2394cb364eada60626c44d694d7222e3ab4421967337060a944d790f32dd626cc23b81352c864254ab25643936611dc34189b12c6e454c7da9642b62743cc40f9a77ac9269da756c9ad2606600c9819b83135a26bc88b89b31362210cb3994d72a525c1c341963733464d9423190852a7d668e34191032fbe171c7da5b83a60626b44d8907b105e26acdc199a3222e66b4dc159a38c4a3e8ccdd85c70b921a0c7da99a32b4623cc8d75b83935a3f644d85117a6061a0c3839a7f0c4a2384dad89b327fe2344a4f9117270621eca4097df2afe4dc432f9b83026a3ab402596d733c656b4d899ad7245a61f4a834ead8c4a238498193ff10f6445ca4089b11fb2) (q (ReplayFast.packedGroup 6 0x681c73f94f72d6e488c85a80f71f0a3bd43de8f951fce4464179919707296d3615281bf007e6d34da89092a42766749819213300a26cc24297350d065cdc05b80b52ee260149099737135e02dcabb80b5016606fc4d9848523626374d469573204a0b4ca905771aee202c490989b3090a5cd434189b102c2630cdbf82e72532432abb8d97505165dc4b99959cae6f60144d7919b050a5cdac02d99d2e6a26bcb8389b324261214981980508c61a0c4d89a3f262e03c40af804b36c64ac442190d924ae02dcabb8ec32ae604c408a929f312606f4a3989af0102118c8569261098612bc80e8f39070e42d2a39d473236658648ea54738dea51cc31799d6a4af26bcb9a89b12e0e26cc9098485300a118c3419a3f262e6d8c95880f10096495c741962f07360e6441d82990556426404497f51e724f4c7e59ae3022a69c2c02d99d260626bcb839213009626cc24297350d0626c45d995191686401c80c94911a2a364c59792c52396601405880b3016e02d4dae96731aa656b4abb8fd92502617cd7890df3472336ca8c900720324b148e5985f1b8a012c4d98485215e3694a2391b11a5225ccc6e8bc71d6a479c6099b7932de4bbca6292f51a3a4be469996b12ca65d7c6de911b21da429cc1894591b2e58746a093d90fea50e49475a399d8655ccc61813134724294c7b90caa14b1a0cdbd90a534ad60164d7921300965cd434189b124ae0e6c1cc957736aa54742e485c7108221147da980513625cd4b838683135e4d94909804b13661214d62929d0d0626c40b0815b02ba233c8d888d933763bba94ed29d01e2398c741962f13560a641559069213225ccad193d324fa48d44a393ed1f3a4a8294ed29d0c5e6542c02d20d29d244844d5980536f5432eb9a86830d564822761c485135e0b4c1739aa525323b0c9b68e8d21953bbe8d795a2a4af484cb9a8683136626bcb839257136626bcb8384df358a54fcb36846708d239444d99213090a5c1c4d797350d066dec890936d34224a3c8a195271dde012c28084fd13563c74a97907d074a0a649505257ad426dec890936d24ae695ab50ce512d41695e02589b3090a1a0cdbd9a1122423954a8d920d336a18bc43c887b2902695a92bd53f13ea060c0c29257238a454c03d9a0d3185484eb9a868313624c0cb8389b3135e26b49099b2f08ee057c2319a3f3416392c7278037037e00fc846954b219e5c72d97d213136226b442189af2e6a54a434189b32e0e59ccd9780f32aa25724b8e5b2fae6a26b490998a5365e26cc4d89707135e1a0c4d688432a5259cc8dd967d09e64c0c13e815b2e0e26bc4d8884336c6454cb3995292a7e6844c4388e313ea6d3caf08f9503765444c6f81a50c6e18e437988791f1600e49d3878d374626aad05c9b110865c1cb3989af2a521a0cc529a3f08c611dc4d8953f2cda13dc9619a0b33195c764d6919b0f7e00fc07981bf108659cca94971d29ee09f4043807b34f6493c4b999db10f221eca4095bd33bd493e4d582a5369a43d4927862f320169ee0b0995931866314d3d8f8f1fed6296ae489b0b65f5c1c4d789b3135a26c442195292ce66d8c8a98683237659f42388483365e0584da7953f210e13b4273818102fe6292d97c4f3136626c434189ad237627f4b3e884336c654fcd0888e3369e578472a928f0376637c3178f8b365e171c4d89089376251ead97c9ab054a6cbc912972d2a4e082c7e451bb90866d8c8dd884313660584b75912326ca5b44a9f51bb9366454c8dd93c4b6c739447299a48a78b54fcd0888e31caa65443179abaa3774b0c9b689ab224246ea909c9b3251a4c0cb8389af13666b149098e4b1c9a4f144d889ad108626bcb9a9529242659cc079955123361efc01f81bf006e5c1c26f868313666d8cb3e89fd24a657243aa971d019e01eccac95570b92171cd6d5b63936226b442189af2e6a54a4909967301e6554401f81bf0d066d8c909803f01e606fc01b89b12e6a26b442196732e0e26bc26f952913665c74067807b20f65bac891937d32b2558c8c3956d13563f0c7d48fa3105e20dc9cf9b9cb5b73ed4d6d5b63b6c6433acacd8c3030605fccac5213936226b4ae489b313625c1cb9a92132cfa26b44219673135e137ca94953f11c66d3ca4a86392245484e4d68843135e26ccd629a49135a26ccd6284df1f2a3944095928f0236106c8a19a0d246a549c89084af2426391c83489092d52630c9f9573593664c0c4d79707136a137cb9a8485338254040af846324c25aacd0c8e4b233600dc0df935b067e0d0cc039025254251bc875916d2ae667cc2908e7727a64c7491b5a19936626bcb8389b52e6a6704a809a3f08c6057c2429ac5343202d415096ad367667c48fc5a19935e26ccb839303136a5cd4ce095011a5226c4d1f93d9176654645a1900720325244cce8b2f258a472cb5591b11aa642bc6d28d151b2630fc940985f3432336cd7890df25d64bd497c9849016e6374a8c8b43200e4064a488b2f258a472cc2f8cc52e9626d4b5591b11aa626cc8578da5288e364c5e391b9054a057cd54911f1dd626d4b559025327e453c8fc99f331923e14040804b1d3e6c1c23e9b972752084c86b916d283214841c3971ea373479c60993212fde65bc9f59905237161266d29707136642bc4da93032e6a6704a808d531b2626bc69489b1347e) (ReplayFast.packedGroup 6 0x5c1c9819725324626bc0af847d08c626c4cce9213135625f402593b734da137c81995ff0b92171c05b95e52a9a392cb5094bf01024b92a5fc0ed297e02241a6835d1e8557fe68a9303176654645a19007203246f4a4889b52e0e5c94c9189af02be11f44d8999d165e4b149868c131356476c8c892df2bfe59fc86f9a6d242625f433b94571aa6511c6c98821107620bc41b908d1c965a8405a8fd51ec25fbc8ee92ed25ea53144da970726065c94c918d531b2626c40af9a6d242626ac4be867708fa515c68a8bb32a322d0c8039019237a52444d78463333a2cbc962930d1826476c8c892df2bfe59fc86f94471c96208441d96a12fde477497692f5016a3d84c6e80b124c25aac02590af198a641468e99092ca651bcb029025022a6a7c81b95bb1f620aac9fd95f72c3551be4d7808108fa118c0af804b216a51bc1c399f3022a6a7c81b82ab1e7153166d19605103e34a4a62884527d634748ca96531a664be4baf961d1b7a365cda08da9214e36e4814554da42626c44d5897d0cee4c0c7c2934d1f2200dcaa690530eb2524ccab99c91f0d3a364d7808108c6057c0258e8d216a0b4c743838f070e67cc08a98932d4a0e9c1559574a11b057cd368463288a4d34846935531ba579ac91d707135e26d426f9303176654645a19007203246f4a488c131356476c8c89213288e34546c989b11b8a354ccce8b2f258a4c3460e92df324657ac2e395e535465d745e390152e9a59fc86f96991c9e394cd62984327b2368c69492eb25ea4be4bd690a73282446c6de975f2ca64fac6629b74ad3334549818bb32a322d0c8039019237a52444d797072e4a26c4cce8b2f258a4c3460989ab23b6464496f8c1d288e484caf595e52eba2f1c80a974d2cfe437c4da84df3246171cd5180b71aa637140258d9320665a6469496751c963e4c04096a125ca0e6c1cc835d198a03a486c9887199a6dd415582991ec24f4c8be9905366159d64d789b526065c1c4d892132bd6137cc9185c735460a14a22569993625c1c9819213135e26d426f9725324657ac2e39aa3206602dc025969901024b94a5f569993625c1c9819213135e26d426f99232bd6171cd518285288952feaf280b7135625f407480ed1f8641a4cf694bf2a2217fc7de55ebb24626bcb839725136a137c410883b2bd626c498189af2e0e5c94c918bb32a322d0c8039019237a304c4d591db23225244cce8b2f258a4c3496f8c1d1aa637144da84df0096484ca238d151b2639347289a3d3086238c7e88cc50c5e54545e390df103e4054421974d19b63334dba8ce32d32368cd51967530fe614468e8d29302d57aeaf582d5310e3b64a7555eb809626ac90989b1206657acc4b8ea320d202d487855eba0664c0c4d797071362208441b882f10762ecca8c8b43200e40648de8c131356476c8c89491333a2cbc962930d25be30746a98dc5136a012c909897d0cee511c68a8d93178e4054ba6967f21be57ac1a69605103e34a466d92b1108a6de486c92ef1faa3d8497a9195298a3474c0b8d331b465ac4242965327c6515cab9961d02624a7c6cb84b728bd57ae98189b1333a26ac8198821106e20bc4da804b242625f433b881f25624364af5883b135e137c72580812d423a348df80b305a63a4c9b955eb9f0a51149a68f9105164d54af58fc320d243d493c9ac90ea64f3ad98cd1d36616a8ed1e88e31fa218bc31c910b354549e693c936f1f523f0c8da5699890a546ac91d303176654645a19007203246f460989ab23b64644a4889af2e0e5c944d8999d165e4b1498692df1aa637144da84df0cee484ca238d151b2605840ad815d02b23f44cdd8c3f1ec2409447188df11b2648c667964f2cfe477486f9699016e6714af294c5119a347447e9a8725da642497a9653344e40cc7f68e4b01025a8472283ef2a220b4c1b48fbd318617fccf880891f864a24bb690d49fdb3e1401b8f68ad3334549818bb32a322d0c8039019237a5244b8389b1333a2cbc962930d182626ac8ed919125be056c61f99232cfe437c90994471ec2333c8ee81611fa2236446f99bb1aa6371433b8d933736208437b8723105e5a648ca990525da347497a99092ca64474bd690a73282446c6de8fed1b2e58746948d32b44f364c7268e51225a610cd135aa3b47a238c46a9b432cfa5494cd99a12ac9f26bc16a964eae4b5c9490989b1135a23fc3ae9aa312de21b49378e46b5474c0c90989b1135e5c1c4da9aa326a664fc929815f36656a8eb929213136226b43ae884311fe6a8c4d5897d263e57949378f63217d4c7e4d68843103d494e4d6875d108623fc9299999263e53a2b92d213136226b442197252dd66c4ab92d725251a26d2b92d213136226b43ae884311fe494cccc94e9263f26b487988ff108618e47df910b263e50f2a74d9c51fa21dfcdb2521393623fe44d989b124264e0c1dd8a21077e0ef44da95730d06481ca749725128e25044d5912112da04d4da684851d6a398c91c862f05ca5b749a69a4302b65b7c8d79041375d6d364d989b124260eec9c183b929d226ac09a89ad26fa6d34c529213270626cc4d689b124a2508ca4a86371fb241ec3c18f46a4a326bc4d99213077626d41dc89b1135a210cdb1938326fa54a4a7489ab026a0a94b929121077e0ef4ab98a2124726bd4a939125008a49449c3807b011a))) (q (ReplayFast.packedGroup 6 0x55cc078808125c93a0e74190d91a520aac7b0917d33154e769818bb32a322d0c803901925ba5c1c7ea89b1242663941e383c92ae652441dd8da32706511c68a89af1b264e74c9f963531860114a3e803535062f1cd31991f2dea60ec8e59885333a354c6948cc5165e4b8495a9b8d2a2a437ccfd8e4f30864f6497592f525f25fbc6e296492f5a429cca0911b1b7a5d7cb2993eb36ea646cdb5974b32fe23fc66d57ef904220ec89a59fbb4c60a949a69b23064a67eac42d25324254e769818bb32a322d0c803901925ba52447ea97071362484cc7283bb1b4637149c194471a2a364c4d58c13237a476c6a9975d333a2f1c59792c5256a4054986974d25be59fc86f939d097e12f425898851a523d8466297ef320a6dd4c0b539dae0e26bc9818fd5273a68ac68a8bb32a322d0c8039019237a52444d8921331ca0eeccce8b2f258a4c3496e92df27065d745e39447256a26ac8ed8c13202a5d34b3f90df1aa6368c6e28d9331465924aa68e4f1caa610c9ec8d2925d64bd497c97ad214e650488d8dbd2ebe594c9f58cc536e9553690989b131ca26ac6099303176654645a19007203246f4a4889af2e0e3f541dd999d165e4b149868d1525ba4b7c9c1975d178e511c95a91db202a5d34b3f90df273a68acc5196491aa625f433b8da31b8a364caa686eb27765b0c3798f612fde64148ee8d1d333d55362e385c9273a4c0c9098fd513626394929804b135625f41e383c92ae64e0cb6888cd347a5534b3e93b6b02f3474c0b8db51b6e10e4d8258a3904220ec9a5539d9a2a4c0c5d995191686401c80c91bd292226c4b8392131faa63941dd999d165e4b1498692dd25be4e0cbae8bc7288e4ad44d591db18264054ba6967f21be4e746a9897d1b4637146c9816102b6628cda891cf33763f447b088fd19b6237cbf7990536f26a1c68e92ed32124bd4b29975f25fa5eb48539941223636f46db96c311226e22929d25313613f564d88ff91faa4c0cb839725242626c475184632d5667dc152804b01166c7cad69574b3ef67dc9ad98e4b3ef5c949818ea302be5c1cd368fd521ce5aac23e8463054a012c90989af136267dca228f85025e0a0c146919b33e669c419f834305a6639426f90250a426d5cc0895989d474c0c5d995191686401c80c92dd1faa5c9469482a5009652444d797072426511c68a8d93136237147518c1522f6639426f93533246444c7278e5505aa6b14b27984327b2621c6d190251db23b5c7668d53333a3e245978cc5258a3ddc970951521be4bac97a92f9368e5924af297ad2eba429c5e39941200257f2da3c8212c0a55dcda3924b2aea487404390692cfa656caf19983221654943c1943ca2273f544d789b124266394c9f970709be4c0cb9282a5269a667488980b72bca5d74cac9aa933f63e1481997a52335444e4d7930324265c947ea934d136263949a982a50096444c68a930317662d0c80395191d4645eca239491135e5c1cb9289b1333a2cbc96297511eee406496e92df02b630fc8c9967f21be208490981611fa23314dba8ccd0f0a238cdcd815902ba354c60a8dc51faa34a46c984df327e4094c618f8f05a6621caa3957b20666034341867f0d02625485f580d936220847e8878511b230fccce8b2f1aa6371402594470dee1c0cc0690bf2eba197443893a52406541440f511390426aa47c29033288a466c145827d22265e9418c8315016655cc8129356a227444cbae862f23f621c44378fd123c61a043c29894abfb57f488d592389be0a940408e63363e648ad54daa9345a68f2c72c9b50d0645aac4ac65d2749541683491d4a17f2f1c75a92bf1b46641468e9b04b01b208441b882f10da207c42290c4b60b4bbc97a8d332d62594cbaf92fd302e5eb46db90a7117e65048fe9b04b45b18bcd164ea3a60626bcb8397251b8a2ecca8c8b43200e406496e8fd51a520a9402594912426511c68a8d93136219dc279916b26a664fc7518e4f1caa394c16a9ac52c9e610c9ec98871b460d34812842b301a3b6476b8ecd1aa66674c6195731f1200d45979751198a4b148e592e1217e5924af2975d178e4ad4dc6951521be4bac97a92f92f5a429cca0911b1b7a5d7cb2993eb36ea6134db5827d2a0a6254c729330a17f5814abb9b4724964874043967d2b7a660c8858759217d3a8e7ea89af242626c433b916b327e5c1c27982a52e4a3a8c2df80b7363e5794bae995936893a8e7ea9213136219dc8b59353135e13ccb928ea30102648c7314ea39faa26bc90989b10cee45acc9f93032e0e5c9475189b10cee45ac0b098c31fa20b4c471979c9d476d14751862f04fa5124d9f8fd0b2b30584c6199592da20b4cb9c93a2b24702ccab98821204a0b4cabd5b45a69a0a9402599fb368a6aa4aba8f85063a466a7eacfd51ff226c27eacfd526065c944d7970708c65aac9099923135619dc4d8976f2a7a21b4a4b96492dda49849ad8947128256b48469577333a0c347bf8e4b2d4223c405895731d1a0454261908726fe6ca445b99dc9fab484cc9189ab0cee5c94a9e886d292e59249ce8947128256b47bfc9ab0cee26c440f8f6520823dfc7ea9069016a5c5ac51c9b10cee525c4a0894710da4e74a9e964902c26e6c7e68723218a4104c515923a6065c94b8389b53246118cb5595ff26b726bc26f8e532c9e4d6c81255ff936a) (q (ReplayFast.packedGroup 6 0x482a817c9ab0116588c747902eb50b6a144da560f9c96583ab83c7f31a525c1a7b7c9b512e619f4b2256c1b04a65bac2dd85b35d1407e80f92beb1675444c5954b7a3f252d2d5cd7d122d26ae2a5ac463077252d2864c861256565c6a239970ac8b26d49068a69241167fe9628c1ca64b5fa49924ff1ac3a3fc49925a5d935e46acd2e4f2f936626a44808f2eb31f252ccc756679356168436495daa10b2194da15aa192fa180438f9aa0a333056c8cc50059cda3ff48f45a5dafda4952992d32534b962dec5b96b0a87f6be4a1f53c3afee2ecaa25d4ef28956c46d8889acab23431cac8597bb2f626aaa2ec46707de0fd4769842d1f0966d67288e55336966868a999a11f09502e4d58f832c1a17ec86a59a1b342621a850c27902b60692a25d42b289551563e394549d0354b40768e851d0207ead0fc3bb343d44262df9862b4d7047cd354f19b6f23c64c8d51e9a21647a2732c0411cca4422780cf010d1e428281ac3c135265d4c7698463023e13840f2816904f240d285dd0bb13694c86c8d93211e123c6cbe29730ac1f26ac14e81d71ca2394cb0789ff2fb93c7e471916ea55f18bc46c88f511a148565ff9ae9180e2f144d48bb32592485278ccbff1e123c6c78797c5304a3c6280fcf091e1e60927d6d9871f5a407ab79c36f2e553c5678a8d1cb13f4cfc49d56178c32585abe7cdbd2f9d602e6cc980aa56f4a8495b5afda42a6bf4c4f94ad2ecd659e4419966abf742bcafd529185aa5422d7ed183242b304c60e89ab2e62658c90a5ae9a5a26ba2b93d72713695b56d0a94fcaf9f4474be75199837e0a848cc580996865244bb35a61936a21b4d305a3da80e429a796cf2d1f0d446e6e2911aa91336f48ce5759982a45ecbac9ab4aa6b16e4a9a5a758b86207a9a9d07519b54eb68fc93acae0f35049f558e589be67068129920a4a70e141c589be9fab3f544d8968d24a63f544d899c131ca5c1c9a989b120ba3f529a9c9ad02be5fdcd36935300960a944189a74afff5ffc8725707a4a65c1c4d899c131ca0f047ea89ab0cee52240af8463347a60244d6847d009639b4c4c986329025b3c9588841108a02dcaf285ff2daa6bf4090929120665bcc38586e337394a46cd09291255e61cac04c9b120ba3f52a44c9b112fa5fdca4489ad315e6664c0488430eba5fcc78f940b10de51749e187dd0fbe40147c359c1a4a63f544d9977533820a9484296671faa41744d85667935a012cb33808b363e67face0d9c12e0e494c2318fd5136226ccbba89ab2c8a20c4c4c9863333a4ac442280b7335a1384d4990c9050a047c7b49567296e6b7cb60984706de3dbc46388df242663f2ce0d2531faa26c4bfb89ad10865bf2929c9b11faa5a3492956679366599c2809b7aa4a73f5492999c131c6398c05b9862b1c7670402589b11faa638c7ea9815016e618ac0acfd52e0e26c44d99775288e26acb1986771aa66704025925301e252445a18dc523b2364c694905d19b63314c4c9863333a4ac42e48b2f21b203a4b1d985b187e4a04c0a95552d925734c2f8bb32cfe650c66695d519c64bac82392f525c64f9cb5f56c98e0e18949ce56bf9b2626cc6d290af2d7d67067ea89ad20ba26c2929cfd524a626d482b905910f261ba929c9b12e0e3f5492999c12d92012c1528e6d321a6264c3192b10b92171c05b95e52d9e520475b9745330647a4b68967d1f56427c0948f8533426234c3956c9935a6da4c7059c193623f5492999c10096638e4d5897d2c6619dc736989930c63efc9588841108a02dcaf294811fa22334d7e85ff11be59f49f698e3373967064d88fd5135a6da4c70ce6d31c1494e7ea89b32eea494c15281350a02670424296c927aa4cdcc7590e731866a9ace0c9b11faa41744d652539686560c9298bb3200e406496e8fd52e0e26c44d99775215e3694a2394911b8a47646c989ab237a19dcb198cc525c267044d68cdb0096354cc4c9863333a4ac42e480b7165e58ec962930d2a2a5d2c93e8f1b01e665cc07490d92b9a30fc6668ce3208e63cc97692f525f25eb48539941223636f4baf96531a524faa93eccc53382336c5a1958324a62ecc8039019237a52444d8999d165e4b14986974b25ba4b84a8a8fd5135658ccc3185c92c7602dcc4c92b11aa626b433b970713665dd48578da5288e37148ec8d9336f634a489084fd24fa0a84ae68c3f199a575467192eb208e4bd4c7990c2a4fb454c4d68485009626acaba80e920d203d407b927d0d9a4a3c7c282e533424874c43833b27ad67067ea990d1361494e7ea89b32eea494c24299c12d924f5499b8135269a439c8d159c1ae0e1c1c929804b1faa26c44d9977533821214312939d36fe26ac41888e12e1262649588841108a55d4074906901e603d407b9b7b22a6448427e927d27da57b47ce879127ae5444c435253935a26c442198991fa94e767e182a10df9484ecdd91aa9fab26c47ea92132c6e0f0479f521393623fe47ea89b1242663941e483c72ae64e749298e63242626c4c72970726063f549ce83bb24a626bc72583c7079255cccce96a110762084b248cc507320e6c5978d53288e2ecc5a1900727065d745e3991f3076012c07897e51f26546480c92dd2922368c6e28d151b26304c8de930d183a4b7c80a974d2a2a3334dba90df1d063f5490989af136263949ce83c70792) (ReplayFast.packedGroup 6 0x5d2cd5351ebaeba5794410862f1fa21e1487991eb31015e765e290012a720b54bce51a1936a07c405a91a1069a0d3c8ff50d3936a149c80581f121a60d3c1a694ff2fe16ac64da900b03e202d47ea89a913666ac4280999d0c5e137ca5e83bb35360d341a7826130ae5074b9c80352b526adcd399abb34216ade4d983bb0c5e1404d5b9859337e26b2d5dd5d911c66aec4d6500b9faa26a44d8900b135625f433b918b2fc218bca108fd5135226c44d5900b32921c7c31794013542625c2d0963d120225f433b918b0d8a1804bf08f45279e5f5441092710e1620bc8875421a55e5d747e895e511be5084410500b93623fe44d993cf1a5226d41dd84df04fa33147ea8bc51356476c60992d513626674597957135d26bec97089a90c5e1c7c33b80b516865244b9c94ad330e54548058cc51faa2f144d591db18264b544d8999d165e55c4d749afb25c25244a5699872a2a09f405a9739278e26cc9e78d29136a0eec85784df135218bc6d2871f0cee65246a991ef26e2238483a94270b92171c4d68cdb36fa5d2c6c99ac52db23c04a269363010a047c10386cd338e4354a058fa91e9e5e7cc7285230a3a52d4744825123f952d697592f525f25eb48539941302a5d7cb2993eb3236345441898472969402e5d99b4f309a5d3480a8bdb345e641c08f94cb0d9a43547d486472f3e616446898e5358a50ec291851d201659b2da7d949135619dc38f89b3136a0eecbc18cc52c7e6d3c95789b3136a0eec4d598e30c5e369438f8677329233146a997d12b366adc89889ad19b65204b2c96d9289a3f3468a9b8530523eacd4390df22356d3e6c989b3136a0eec85784df0c5e36946a98f01289a336cc868909369e3454894991b23fa411abc1d1c92db226b2c72d739136a6b1404284df023e081cce383bb28a2435cc7284fd006a52d6c99933128ba54bab6cc9ab1e0e5b629e7c27d333a3f544d489ab0e3e19dc05a8f4508c605a49cd8821307e20ec9e796a122a605a423189b50a4e0eec26f94b52d560c34bc18fff204a5df408a966d05aa0fe29e7d60513595b66787995f2db24f3cbb95a298c8e68a2a9ac8472a6a09f44da81f1297a615cd62949b34ea207c1a6834f22a240942e095d7006a442c7b9953aae136ba45e289a9258e67fab2cc83133524ed4c31903b291a5962d96cc1313563314bda9829365a65bac07c901301d474e421883110516ac64da83cb356160762e385c91f6952b65a19435178a26a49e399ffb3fe52b4c0e5b77936a13940f29920aa8726bcbbf88310e92550a9dfc95d10621d249df58b3a4be62cc92c5629b5d258a4a1a4e899d126ddc8fe89bf08ce44b2b58c219042652aab14cb2f2c522d0a89fd909227e5ac2c55d8ab23a5468e418907aa43b0b9ccf95b3584f205a4d9a4e998eb23a62dc8d94137224672861d1ed271e5e628c9d2fb2326430abdfcf091e1e61ccbdf528fb05261ccbad50c3a5de4bf496790c3214d4af6c1292bca187501c8ce8db9265257eeafd8d92a6f355c49bc527d9f764de2c0fda1526f155c6d699a14b73f6e7cd0a59c189ca4e04ce05183b6e2460cab8981eb0e73c2478d97c4ad970794b654faba7d662dc8ec8faab4376144c5b8d3334355756b2995d4afc32114bf0526ba4d622ecc39530d982a26ac8829190a3a34fac99b55d59f5e5752b80c9ad10865c0288ed11d25f64742d53d44d1e01660e9f58d332ca65874cc1509fa5f2594c84f5337a5ea6236b299300a13f5d7c8e8d7ad302a68f6ca090a6a327368c99590af2f9d6a6e1dd9a9a9e036e14cb9968f25ea345497c91d91e016dbe86f9a0136ea34fc6a0960936de464a88dd6531a663ebcb0e95d5abaa446abdacef33741446e6c9911aa397472cb8797b4b72336e4dc89328a6035d7c88e9300a2374bec8b097ad2236429a80bcd93202d4c0698098153479405e97d91612f5a405c88dd941302a446c8578da328813dd6a868f74a0334b44c2d901929fa305480499ff2fae4744cc35983aebe51046dc92fd2236660ab47db8530524b8cc5b968e9f573454c145205a40a489acc1d8312596429ab5fd2cb3062405a9f3cdb923394b8e69497b4b2c7661ccb18faca08f68049f5968fa5ea594cb4755d5b0ee4bf4bd690a7328257ecc0a4f01a7d65eb4b298f01214d57365ff9b16ad1f5d7c88e9555302a5a3a780d75f302a650277ec9b51dfa3c02d69d2d135a66ba2dcfd4352b066e7a967cdbf259d6d066df9b40a23736fc88d519d9b7e4672b64cdbd259d55566de9b40b02b36f488d52ef9b3236a2995cd972655455e6679156b0633714c1857ad9b8a5eb2980cdc526014b2e6e292cab2e765cc97757b5af6a4bba86fd0df25dd4baecb992eab1e75ed497552edb2e64bb28e5d7b525d94b1696291cab07760ec8e557bbaf7663cac28d8511a3d6bf6145827b0ded533627b888929995b16b6289acb62f6c5cd7e5aa18cee6a82db1ce4b36c565c6d8b9970b36b3934cda4e659cca26b2c72d8e513693ef6af28fbca0a758348295b1b9caa6c6a78fc4631e3d5d66bac89aaad43392cb504eff9dfe5f2ac2bc1ed30ad6c5ec2d9b16af6f4b7cbdb5199a33226a2731c93d12c624eac71c907241d60ae421881eac0f2ffcb0394ef3055536e41c8820b5bb21942fd9adca1ef43dca6d962ca2eb2f645ed990722e9484e4da893d12c6))))) (q (q (q (ReplayFast.packedGroup 6 0x210c4d983cb30566434cce89af09be4aecb3995292292115c22c844532965e8ca9f51499faa26a44d696050dd245244d9850120fd5e8ebd49024a57726b4c8689af257626caa7cd8773479452687987270e3a293483d96eb1f6a20dc41796dd229160ae4d68fd5135224245269aab10ca218ca40982ab74354447de53b9aaaa4f9c9dc5a3d936636948579a3ca20726d43419103374253e2bc4c9b50d06440cbc49ba18b8e563280fd829203e6e82a38cf7928e15b0660989ab30526e847848f0f2d813fc67f889b0a3a368048e859099cea642497a965325f25d7cbd6981527715f8e38397e32f454cae699961d25f64584991932726566d04dc890a6af475e8cbfc935ca77365048535117a22e4df2cf0d09d1faa2f14a488b43187e479cd1894e32a7153de05b85bf29ed6076c0e958ca3274c9c8c9563b998a5ed29afc8e311c24d7ab19c9af2c6620c4317963b33c217249dc5983a5ea660a980da0136ea4bd49f59653136636948579300a66f646c99b4fffab164d4eaf29862b47b5104aaa93e734795d9ebb39730a1c326cc6d290af21c15d9ea489766a13f354c9739b7921be4fac84f50e19aa639d4c84909eb0276264c0990e09fa73f4c6a9967f34024bd497c97ad214e6504c0a975f2ca64fac9a99b78a13f4bd484f509da13a1a0c7ff89af129a3f544d49775213a1a0c7ff89af129a4b54d908fff135e26b4c8689b0aeeb6b04c4c903129a626cc95885c90b8e5dd47da99b132fe5c6c4d6967d234226bc4a68fb51356568c4d85b2193623fe4d9096371062534c414981b256226cca3b84752a8263aa96ac9ab213a3ffc4d789b12c66534c2e4963aa13b3f544d4909d0c5e26d47ff89af106202d496a9afb350626cc1dd850113623fe4410989936421bb4958947722a663aca21967d090211bc7d488d12256438c07b80f527ae50ead41cfd5135242747ff89af35065794c315afb9ffe26bc4d6990d13614b5684e8fd5135226d47ff89af1062344c6628d53178a26ac60991db0cee1c7c96092d5165e6ba4ab89afb25c252244d98da5077642bc9cd8bb3259226c48ec91d31ff26524410978319b62d0c9bd92e72922364ccff99872e96646cd30539b935626a438f86770c5e23849cd88d1120e4c644d854899faa42744d48fff135e20c4d4195e5104142764da9755136a0f047ea8bc51356476c60992d513521c7c33b8fff135e20c46898cc51aa65624414929310422cbc5a19ae92ae24f1ca489afb33fe4b84cc39515213a26cc6d290af136234a48ec91d332922114bc19a0119b65d2cc8d93eb2ca63ebc97c931917664054ba6944d305234ccb0e98772aaa429cca094891b7251046c9895d277e236caa15015935e2f144d49015286e6b7cc7d5319b292171c2e489ab0e3e26bc418931911c24f743a2873f2902502c90095ed27914f7679098faa13b3ffc4d7883110523f544d489ab0e3e19dc4d89949213a25f43fa98fd0e8a1cfc9ee9aa0a1c3187447090e1279a402c4685a13a2a6684a872c9af286e6ab44aa90e4a6f726bc418937b2566236ccb38f132c59698673a92f525f25eb48539941302a5d7cb298d2927d54686d9091a09fff26c47ff9a6135616cae231811f365650a2d58cfff13626ac4a488683198a3f544d489b31b4a5b6c13e89b31ffe26c4d588683016a3d14b63881f108626b423a999d2aee5ce4b508f6f135652ccc758f85348268fab6dd2af0c5e6a1485796db178a56d45a19435303e560c4d492af0c5e62243419a852e4e599443c887b128e520440f8fcd208162268bd92e1182a26accce8b2f2192364c3419a851aa617242e398891f6a4404cd88d15241a45bc5d98cdb12da237c80c974b2a2a5c1c46f8d53178a26a4417877f355a33c480092c2ae0f20a442087f3355a3504694900134026dd497a970731195b6e40f8821106e5b6c82052c3b236513499b4f6f9ede4b0cd1f9a109fff26c4d588fd513523ffc4b79ac10c5e5d54b2486831356462cc5f869b2d993ffe4d89ab12b6a02d47ea89a9136609f426f83bb333a3ffcbaa829d327e4324d629431310e0b4ca0e80352662434c81988e327aa62ba7ffc9b11ffe5bac4d689b113563f544d49ab113666674c1f98e3255e663c4b9871f04fa02d4b9c83bb09be1a0c7c485c91eca2084abb88372d4254fcdce93ed22a627d47d495db28866834bcf9069095e5d227ffc9b1356226ac4b98fd513521c7c3418fff1e06171c2d295bd229a6a627ffc9b3356226c44d5999d307e663cd628fd51352638c95789730e3e09f405a97390776137c3418fb522de3dccad288df21a644b44a093313492410401a88410d8a6e74aed940b1f5241a47c7979f1ffe5d22c57d0b3135960fe4d5827d016a5ce41dd84df1e8a118cabb92e92a7d4686a3b98eaa01759f4c755337a5c660a499b543188365ce4c07943122a563aeaec98eaa66f62dc99b580fae726922869c0f301e269cad58c9b11ff23f544d489b13562434c8f58cdb0c5e3f4447180b534fe09f4cce980f20165d749c189b509be4684139983f2bca20843bf98af26f226d426f827d2a6a6b148949b212e723e129bccda319e234a45e28b2f26f255c46c98bb3255e33146a98b4336425244a4c9843258a5e744108837105e5f8433b871f0c0225f49f6926d0d861fec40f579da5c2305480c92e72f3a) (ReplayFast.packedGroup 6 0x50b44d7999d165e4a046a98d15168650d4a48862f255e2f1461f86832192445cd6096df1b26336c4d98da50a0242bcbef8fd513524084d6089b3135e4324cce80b7358a6062befd8dd23f6478cbef8c152daa1c2c7e1872717664414b84985f350e6b14b989af136f239d497a92f9227258ecc5b96532ebe6054b5f8db9288258746948d32a2733054a48909d1faa2f1461f92bf2a72077489c5819850a047c04297393031687e9c19a1ea04326c47ea89a90c5e40844d7883131c242747ea89a9357a5f8490d8e6d23c65204af2867f2dba528c37e96df235661e2872d41721c96af61e09021135e42747ea89a913661404d5e8475296650b4c318e7d016e4ac475b94e331d56af681089af321a26b2810cfd5135218bc810533ba6766af2d4bc2a9352d4086c9f90212d56453cc70909d1faa26a4cce91e3238602dc2e385c92156592485e84df08c662d4290929125623adc9ae97652e8a3e3c7ed938f365240b4bcc82d52cda3e141ae96d7044645b29aed09d31c2478c05b8fd51352470c75b84df0dfa4cd4145935d1f1e699ca40812110e2528a9aec46309be64fcb55914f24c23f6c9c7935d205a0454bcc82d5210e068c0ce966d1f0a3ba40628f36a523427481096ab327e453cc7091e321563f544d485c70b9242f426f92910cfe5d147c78fdb205a54447de5291a13a4084c7091e321561bf4145909d1faa26a4c709335327e171c2e490bd09be4a447c69955024221c4a51529188c6137cc9f96ab229e5204db18f8f1fb64e3c8168115252162d6c5a989b1f1a6e82855d0212d563dd44d94f3787320da479b5021a13a3f544d49021135a210c3ae90ab2e026384cce91e321e642f41e084631fba42747ea89a920425c044d690f3217a118c26f83c131c2478cb2480b7333a210c3ae90ab0f7e43ec89293c1358a68fc86990e327c25d94a5e9a49301e4b9401b922b06c206241f753e1a13a3f544d49021333a26b4421970121e642f4d6283c1347e63848f180b70dfa0a2cc074fdd9fba19fc414877b1f793f768f180b7135a26a4421875d21561ee4bf086fd2dbe0a2c3858fdd2e7225944d6890f36c64f84a4c992aa043118c26f98e11366140484e999d135a43cc81091e30b9202dc1e588431faa26a4a94902b2a7e563cab586fd2eca435ca5e845708b24914bd15021a13a478c2e489b3079626b44218fd513521a0c81086fd2dbe54a4db1956b09be118c8a99a7326764cfc7488e632b7142f685e95e89cc7179c731985512da423c7f9573db05a5cf2c70c9b131c23eac4d7883130563f544d487270e3a29342318e6d2436626441088410dd25794a4096dd0bfa5d04c8889c134ba3de4bf68121334e1a7ca88926aabe76de4af9991ab1c360ac7ea96af13513eae4d88d291f560f04c70993f30563f544d487251f865e3cb55846312025facc4c8e6d30c63d7c9589481016e6c7caf285fd1d6e5264b9f573d998a5eeabc7d8e12d5664fcc15909d1faa26a4393871d149a5e3c6d1973d1ebd5e3ec708d531f56364c84e8fd513521c945a19435187e1c7c68a8bc52daa617c526999d165e4f1cac1978f29223054a5697052cfe5aac6629b6f25ea6dd49308fc333d260ac393871d2e7a6c6c9f596532ebe458480f98e11aa63eac6c9909d1faa26a43928b43286a30fc38f8d15178a5b54c2f8a4d333a2cbc9e395832f1e524460a94ad2e0a59fcb558cc536de4bd4dba9b1b27d6594cbaf91610e3a1c9cc15973d1202118c1e088430eba561cbd398a717661164bda90e9006e529abdad555214e65049f394412c3a34ccbda92bf34620a1408f808535260b54c0c501f99b6513480f8b2f1aa6524484e8fd5178a26a461f8db51b6e22f421b88bf08726094caf982926565fa495f8bb32b165794142811f010a2084c0c93452ad1407eaaa90a732824f9ca20961d1a6660a480f8cef17665f8c142811f35da532ad8dcfab333a0f0469f8d41050a0774ba9808535266c6ca3483692ad15cf634196492e7a21b43858f652dba4312a64d4c931e53eae7ea89a92d5e60aaca5c831104167a6290847b33d13d7e7af834d204a4e3cca55513a7d66a1ca898fab198a5132a5dd44d203d6386c7089b0ab0f243cac395ab8b9256aa863d64929a5561eac395e510de52c2bd3c46309be0f04bd3989b316a58141b0835d05aa07cc0b297992b1e6922c70c9ad1faa26a4421982b0eba42ac3dd87b921f615ac393871d31c242747ea89a9305634a438e8727135a243c87d865310861d7485587b90f76431c6c9864917b65c045e2871f297630fc3928b43286a5b54c2f97b7182a2934a4894711aa66434d6a90f31a2a2cbc88593c7295a562c46b97051766237c6629411257e6a1cdb793eb1e2a493497a9653265563864d7883131c25fb4bff5471b05626b4b248fd8a18f2164acd90c728e160ae4d889b3079614047ea89a90e4a3f0cc15847531e26674c1589b31faa26a4526913d2d566bcc7af902508b2652ac78c9af3132618c95880b7363e63c289ed93f305626cc85696ab227a0d342619a6ea27b140489e9a3b257569bed379024b1e33adcc7556e78b8e1724a4091690e8249cad79d93f2d5626cc1e5850135e607ccd1d935d204a4874b2e98c9359e5e9cb73837106da40cc104836b29ee5064c788fe11f093d7ea5e8f5f257759e49ae582b935a)) (q (ReplayFast.packedGroup 6 0x26a4bef89ab0e3e19dcca4942d0c0225f4c6d90d52cce26a438f86770c5e5004b1e86fd2ac26a8434b910b20a61ce4939542da13a3f544d497df13565bec5d995190e3e19dc8ed8c13178a30fca168fd5135218bcca9542da55e18bca1692c12c2a6174c7199610dfa5584cdd8b43165e685493b870b29224b14a56985f2e6259fc8d589b30c5e6df44d586770e3e687c9609aff255e5ce4d629b4f1f6a568c7b98941225a4104d245b4f9a526d3aca9cda51366354cbef909d1faa26a4ca489ab2df62ecca8c871f0cee476c6098bc5187e654c37e8b2f0e066ba4ab89277237a617ca16961531c655845a194912e125cc4b3f9633213a3f544d497df1356654c38f867735fe65844d983cb2e7240acd629a3f08c659b48fe96f31a2947f66d289b3205642bc6c98d532fbe42747ea89a9329226acb7d83cb347e47f45d99519187e654c5979ae924ee2f14ab891bd30be476ca16949118262d0cb8497312cfe1c7c33b993b35fe6584662963f2f06646c73a92f525f25ce4d62966d1076638c37e870b0e06603cda5884119b634a4a269513365a594c699975f2c3a68f4bfa96dd1ddd58ce4d78d132c6620c48ec990d202a46ac66d90af2eb65b74dbc8d292c7645a473a93eb1a66364c97a96532c3a4be4a7c502ba13a5f7c4d586771faa26a4b7d9961285a1c7cd7f99532e722ecca8c8c3f165e6ba493b8bc52ae246f4c2f91db2922304c5a197092e6259fc8f1956131c6585437e870b0e0626cc1e58da51aa66524815916925d25f44d5c8cdb35565b74b739943350e5374d14996f305a5cf4971978336c661446948d3334365874a04987720064ee4977932726463454c4c903d0ff21fec36595dab6c73314bf45a2993562f6ca1b9a28a9bb5374db195a0a3571c2c4d5871f135e46acc7e873f28161a6434d9258b27742747ea89a92fbe26b44d5871f0cee18bc48499bb0dfa478c38585c90b8e26b44219949135619dcc9d920f2cce168436489692e16423cba757df93624274bef90211062486c7ea8bc5135250b45a19b9f286a524461f91d93296364c83a8d13356e3b6ccce986320ba626459780b70b8e172466d884510824f1c940900521ca26cc6d293d530761404857985f3026427481097df20ba3f544d4942d333a2cbc9408c3f178a2d0cdcf93c7286a41d44189899108a486c42090e53076617cd78994b356e618c2e385c9200a336c76d8d131b264764a48862f363e438484e9863363e3f0c7ea89a90b924cd4ba2873f31fa204cb0550e19766479cdbc90e12c764afc60a867732c2086c107811f09c263d2c09d8132dea2ecc8f38d29213d3b6ebef909d204220c490d8fd513524abcc3198990b8e17244208edab56f5f7cc8689aca0eb3f544d490212fbe41d4bae95e530c541d683a89ad3296137c84e8fd513524084d0f97df285a26cc9ea999d30c6626405b92b11d6e6b14d5b966d363e5e6c1cd839906de0aa49e998869db718bc3418fb52dbe422c76d5075b21a5f7aca5d7df20423f544d4862f256644c4432948132955f7e4d88d15135e42747ea89a9204250b45a194910c5e4abc61f97df1aa66674597928120ea5d749e696af2fc23f448f595e51766364c46f8cdb31ba478c4108c1520323f0c38e882f0efe5c24d789a87232a331467897052e966dd4a2692ed30525a3c97a98b71b46594c2809ac5223a44e49925075a13a3f544d48bc5204250b45a18d152fbe6674597928120ea354c4d79b9f292218bc9578c3f1366369428090af236e364cd62975917664b14cf0985f2cfe6424cce8b2f13663454bef9075135e354c8db9ac5016e6062c84d8dd23c620847e1871d0e4e20dc89c9a8722ae642468a91c91fa65a3ac84ccdb36f258ecc844fd3998a3bcabaccd152fbe354c810909d333a2cbc83a8fd513522f14a168b43286a4f1c8db8d93136642bc6d2981f373e560c31792af187e5bec470975932062344c2f89071fa66674597907513663454bef89af1aa646dcd6280b730313f4e8f188210e3a20dcd438d291fa546de4d985011b4a42747ea89a92042687ca169281178a2d0ca1a94910c5e4abc61f92b3236e6164acd913110ca336cb3e890729026b5cc6e91e3182a5b547e1871d0cb65c24c2f9a871a525c14d789a0136f24facaea961d1a6658ec89c8bb3349a52c283ad09d1faa26a4810942d333a2cbc9408d532fbe34544d78bc516866e7ca488c3f135a33648e49075236e47ac9738bb31b2626cc6d29ac5258a42bccf0985f32865a3c662944cb56f137c4d993d5356e692abefd7df1a2a26bc84e8fd5178a26a4810942d16866e7ca48862f255e30fc34190c928266b0425396df1b262cbc4d98da5250242bcc0e8bb3358a4b14cf0985f2cfe354c88b8cdb36f24b2c84e8fd51352504c81090c9358226cc4d79ac5016e6062965d8dd23f6478c3858fc30e4e6a1c89c8e752c764bd4c5b92f92ca65d7cc0a92cb214e60c46dc94412c3a34a4699581db03a509abefc9b1213a3f544d490211a2a50b45a19435292218bc9578bc5187e354ccce8b2f25025f7c69496bf1faa26a481097df0c5e171c2e491e9217626cab5fd8dd23c62084b028c152daa1c74393883719b65c24c2f9a87220a6bc4d00973136f24facb298faf2d7e4f34b578bb3202e587466294bb1a655afe85d89b2afbf42747ea89a92042) (q (ReplayFast.packedGroup 6 0x427413c98d909e658f4b8a98b09d4f021484e827913625de4bb281e522d5641e4d889af010a42744d99447135209e4c838ea736ee59141cd839906be0d7405a972b2ba243240b4955322b65deaaa9d55313555916a2389a9135e3a9cdbb8085213a26cc13c9437345e68c4b229779023e519c279976503f626acca9998534b24834aed9a1110f621e42d28e931f0663b4a75572bb45e68c45ec972b023e3c7c0c881fb2706684443d88791d1e62ac9985645935e3a9cb22944713526ddcae88085213a09e45ed8bd90cda19c443092132d022184a2389a925b205a4dbb95d1010a427413c8bdb17b219b4338915b2ef63e6c91f80b53542062cd28908b106e6c62b40c9ab32a65a04d288943031602d482095c4ac8b3a9ca2390c913516dde84e81e528b53a9e84e89af136a0794a2d5907a13a26cca2389a904f226bcc838bdb17b207547539b771d4e26bc042909d1366511c4d48279320e2f6c5ec81d52c8a079427290c925b24adc1cc9610ac8b26ccb2295531d4d5916b078ea72ba2427413c89af2c8a456cc838bdb17b20754d10816922ea527429297f0a2eb2f6c5ec81d5135e3a9cae89645213a09e48ad9a211366543496c81692a720214c8397f10a4a45d49299243059e4544c69986735416dde4da9b7703ca1394293851d37260e649508fc720c96e4e4d784e5010a5846a9092471da25844a9c577b84f22f6c5ec81d522ea5dec2929b92b443511cd1089a8ac8b26acaa98ea6aba35d940eb95d12c893a9e4d78085213a26cca2389a904f250dcd179a312ef2047ca3384f32eca07940fd89ab136a654ccc2920d34b2576c43d88792a1616947c1999331db3e2482953e59da25482c59c9b52eca075c8b995d1a58226aacb5c9b3090a6b5a91fc9b52c8a481c4a1908a9e6b43bc81957bf97fe5efa796d07b136151ae01c9a64a9e7491c733961129e552163459484aecf6dd4bb3991aa76b1d2446d89b1276a1e4481d946b1e5a497abb3d8732e9953064d983bb213a454c91982e52ed63e1408e94c0af7f60a4bdf963aa42b2ffc90a91052ecd50fe123943f13556be64d585f535f249fac9ac80d135650fcc9a903ab0ff26bcc3f96f510223cd492f84f7247d512edb8944aa28b26bc92f914532d65744c59541ba9666692d1bc9b52582676a9afc27b26bd6db64d59105182a2ffcac192f7357e6db2b86c9b50d164b04b225211ac2a3ed2a91d9bb13521c7c34592c10c5e548c84e97df2421548e34599bb13520a1496084f32a464e0c436886110f221ec4d990392902021408e970d05a65f24d1b81fb33aa506c12b8f8913624f94aed5523850a0214cdd89a90c5e4b0434584f30e3e54ccce58ea1241a548cc768ea69d433a8474e81faa4235584b0a86fd1f6a1aac90859bb9faa66ecd7a967d090a5a744d95af58d163f54cdd9af50c4a61849ff9afcb0c3012c7ea99bb35ea6184312868b09e60214a99910b32f648b47e18e8b1f715a764368285119a2354b4e88e302c2457a753c4c1095e510a9ffc6250b8e17247da93fe9f7318949ff597b9d3a65ea93bd4811f1e612c90658618c4a1a2c7ea84f3010a1c7c142953322164ffc745c86d10f221ec4d994810256620c37a826b03716bd67ea99bb010a012c34592c1050a04640dd997b35ea1c7c3178e8b050a0a840d595612c2a457c7da88e3119d3a2e0dc815b2ac258547da8e8b119a672cb5e865930c249fad7ad2c10d163f54cdd8085050a0464cbd81bb009655b4d7a815b02c23f0c37a85c70b923ed474588cf1e76672cd2c943ab2f73f5475084f303f566ee23e804b0d164b0404299bb09ca42b4cc8997b332211f43458e551ca2393405b82850232057c0fd97c927e565eecbd92770b7e59244d9812b07963ee4753828b05120a04af78ea9095e3a94a784ea993660f2c09584e508fa6b3c7e58ea91d5e109421095b7336644bca4e94d11cae612a753d9cb32c2510acbdc4e5010a11f4142811902be6584b5e81fb32f63a9acddc08508fa012c3458e551ca266ec05a80b727324b0427b9208a73349dcc6759bb810a1a2c96099bb273266ec042847d363a012c3458e551ca213ccc67957f2b5a55d4834918120ee4cf4d655399a73213dc9044ea59d4a3aac89754f1aada53c4313939ca73326cc095847d00961a2c72a8e51023a633c1dc841b2afe4604919871f27320b9c9c9985d2b024a6c8859594a4ef1a2cabf91810e3e4e4a8c0d6392302189cd7e59bba5821a2c2e385c91f6a4832cbdce551ca23934142811902be07ec12b918b27e56c763458fd5010a1c842e2985d25826c74279811903f63a844d88fd5010a04644368e8b33965af4c30997ab2c3126c2579532b63b26cc09584850d164b04d8e95270836489c919938324196176145827b0df5565613281e32b29442e752910aa58325cc4d8595392e626c2be4c71f1e996db68039b6ca14300dc0df90a0a85750acbe4527393665cac829d09d28b60b4ca0d55c5ab8a6d540644ea79d4e3a84757843f087a48d2885ceab03f56a8607b839901a54b6628f92d8ac7b0784bc3544b97fe661ca258faca3b71bec2e78820a323464496e91db17fe4bdaa00d7f71789529e23194a6aecf2eccbb35667b1b262c2da4c4e13691636ebb4997513513cce7548f32a85b5d4c7699a92afbf5f7c4d85949aae65ce2befd09d1faa) (ReplayFast.packedGroup 6 0xf0491791fa9dc318bc4d44f4d9352506c4d5871f0d1659247a651fb82ca6caac87d41b135626a4c87871f0d164b0485697df050a47ec1e58ee120f23ca4a0d89ab321e1a2c4d4871f26664b048a3990f283649fc99d89b09e5326b423a8f2924c25574272952330820c3c18691f93356409426889b109fa6674b0095732d52642ca8790691f0a419caed82e51f52417c9025841935a506c4d5868b0e3e4ccc79495232fbe1394aae847520f20a14960862f3082236cb0a9aff313e64f4b5590252a6240cc7c28e4926625804c2395112ca93ca6a4289aea28f26bc8a394d31e52627a93fd7df09ca26ac34589a90e3e41e414292c10c5217ec08f9a6b24fe3cec0fd80b7098664f4bb596b31e593b86c87941b135626a438f868b2c923d328fdd41b1356643c34589a9258226cc42d9649231647ec7a58ee1128624f440f8821135626cc4d48601105e41bc4559041136141be8379264b21f506c4d5990f135226c404282792fbe3b140f2991709ca55740b4941b215a02d486e8f45103e210c4d696ab204a41dcc93999d10424144a79957aa0ef211442089ab258226cc42d907723163b843fd86d312865642c87c9af324e643c4d9590b81ee642a925d53329e5506ea0d89b3249626b4b2489b11086207a925c9b12b6a492c4d7993f352e26a402582a533d60214272847d283626ccb24881f2b5a210c90b95750116564cccb92a71d7655ec41059eba49626bcd4b89a908fa506c4d9964913623e94cf5993f23f1492ea0d89b32c92618a765cecb24956a5ed4b941b2d5e26cad95c28536556a5e4d8941b13665924ada881f2562210c4d69a972b2e18bc4d4847d00960a94aba808b011a5b12d4bc3c1352626c4ada97df215a506c4d99649103e4ac442189ad352e13840ee9af91d9e6bbc75b833f2fe2045c760823f048a6bb4a3082892bba5c0abf8d57305a6618c4d75af9afbe6be4a8897df13625fc4ada941b1366592440f8843135a4ac427094791c96393c02080f31d6e6c8c83680b11d763e0408b91d509c25f7c76082112f8547568ea86f50df224a4ad399d4b5f30f04a169aeeabbb03040fe5aef89c20774d7757f182d242b4bf85a6b8d16518e38f86f4a8375f7ca86941b2d56518c9539b491f01518e85694629e6b3cd4871541b936226b4bef81dd321a516c4d759279362649c270909d106240c405a827b332226a40f2990d29a61bb441490c7363226b4958941b13564b04d35942f2eae3d147c880872bba6be49d8541b9d6e506ac93d4d30b92171cc93975513556b36bb281dd141207640ed89b51de26b344d9813534820a94c229acf0b8e172499f9965341226bc27b9791286e26b4da58fd50b7e02dc15281352d7a53dc73980d926216b3e0ee9765359a26ccd20813503b607647ec89ad359e67caa1bc9b3026a6b3ccf950a3a14626d2760c1d91d81627e4a4989ea22b03cc88a564dac9a26d2d77d137050a6bbcb4f503f91162204bec56578c861e22860d1212182595c4d85a23b44626d2b2bc97d2cae40faa14ce4b1ca2394cb4f5b2588c6047cd929428b45f26d44309a36a90b25249609484b20f2d0ca48985ab46326c4d188831320d68c6d189a2f136a641ca2389a9286e505c81d90c9023e6c8484e827917b62f6433686712a0655e4737925521fa021ca8891df1e621d1439f8f87304a50fc2cb8ffd1e92482c4b19899119e237c8204f49936610645ed8bd927060fcc4718f4920e659f43239141135a6b5c8485503a88e26a4d1789b5320e2f6c5ec866d0ce262ce4a2893f20826262d18da2f136a641ca2389a92192047c84e8279286e68c4042945b23c213ccbb298b32a0639bc4d581fb13661f8449199852bb616947da8f892916414cb9550c9b45e26d4d909447219226a2d17db21320e511c4d491ef04f22f6c5ec8671286e68bcae889ad106252dcb34874911b600e43c890f71ece641c4189b21296e1d24a2389a925662194431966917b62f643368671282e50dc48389b1207662644108841291a685a7b3d8590c663fa4c4c948b0ace64cc7b3930f2a7251947cb87d4b42f685c3f754b7a96e6c84a2389a9213a0794a1b945b023e505cc8388312c8e54449045647920213843179432a96f26cc1dd84e1288e26a4d18909d04f20794a17807f22a6621ca88943728b6505cc83883124116606cc0943aa41309e40f2942f010e497c81d89b0aba3641c8e989b0b643641cd9089ad23a626c286ed7f10d1626aad90d447135247bc0b4909d320e09e4d9090dd2eca07940f081e331664e0cae8920909ee047cd95807f2a5a07ec74294b703ca21b44da54b7936652dc13682632062588a86ed09d320e511c4d491ef282e437481a964711b61d2441898631e8a651ab23d0dd288e26a48f7909d206a641c5ed8bd90cda19c4418895112ae20a482089b0a1bb511c4d491ef02d2427413c90dd320e6c84b2350dd823e52a486e84f733ca573c8f650ddb20e20c4d909b1924116c86c839b21136a511c4d491ef213a40d486e85272242505ca1b96ab2a565dfc81d89b0a1bb26d429381e5224213dc94383cb13665d5486e89aab643511c4d491ef02d24274c838279345e68c496089ab03ae6c8427b89492d3e394ca5499e523d96c8696089ab320e20c4d8c9b20a3db47b4d955907b20e3a9c4d755d183ca57444da563d810a)))) (q (q (ReplayFast.packedGroup 6 0x3f545ff8fbaa80f501cb7e9940a88b51144da51a3a34626d2953d523136969aed3589b4a5834b044da5a3dadfa68f29dcd6fd27716706b7e99c0abab5bf4aea5b41adfa6d02aaad6fd2aa95eb6b7e97acb5836b044da5453adfa514a8d6d1ad1369693ed2789b4a2db5bf48b65177a2ee26d2bc2d78513696966d2c89b4b2435bf4c9058cdadfa6332933d2671369425684a89b4ade35bc44da53afadfa4ebab30d6fd2cc1570eae189b4a50f5bf49435283adfa4a0a863c879136941e643a89b4af7f251c4da598390ee26d2d88c87b1369600e34989b4a8eb60a4c10517ba5a245ecd5f9ae925ee3f545ff5821b04226c2a22d44528ea600cd885193a646464aa22c86d284d468ed3f947513525fdc4d691a31361599684e81e333c9542e279950ab2d726cc9a681bb037e26c48e99899135a4ac4cb58485009626accd084e12cc9449e89398871d763b1cc619444a7b326c469493d932e6660ac6dc62f31b55b06bc09886b62f2ffcd8b944d18265b04bdf8bb2b04334a48ec9820b2f354cccbc56fdafbe6d24bef96fd20f226bc04284e1218e5d940ee84c1098612bc0f489ab25824a9c05b85c72c9217242df8fb513660a1408f973903f624eca42803524ee3e04da182d311b6664c8aa5485850a5ce408f89b3010a64ccae29153287653348b796b911aa26a43cb9484a54f5bf486397652fbe07940ee89ab2f9226a414281e9095e130c2609079135e02142709577254e548485a93e5309655cca88971b010a3e54a9199cb135a50ecb9096b9224e1ef48229527361a5392b8dd033006a034aa42db7b1359417601a81a4a18f5f7c83c945b135d4a9e4d792a705a6548283cd079136140c601b8f68a0f3534c2e396fd0b923ed48d6907913660eec8188e4f1ca6106486389a920ba2524a42971b13566decb3b89ad2cfa4ce4c2c505da0ba431c4d490311ca63954727907913660eec2708485009662648e992b13341417682e89aca18f41e44d990310832431ca6985c72dfa17247da91ad077618bc9be89ad05ca5514c7c922713563ea438f86fd21aa3d2c9085545acfa2332818d0c72fbe40c4b7e94d30b8e17247da91ad016e1384aa2934f26fa26b48cc81dd31320a149588eb72d3d46667da862f13564b0438f86fd313248447a5927b28161fecb4a534faa8a5f7c81896fd29a6171c2e48fb5016e13844d4989923a6509c14292b1135a012c9a75545a9a6171cb7e85c91f6a41e44d983bb09c23934728841b23a650ec4d6916f119e5514bb49950a69f047c7408f85288a00dcbb496d1269d41e6b2494d2a18f431c83c89b2b34b66946095079877626c48e989ad31324ac4bef827b03ca138408f942f2d9641e48cc88312fbe0794a2d89b104f650bc0438f0b20f268d408f83bb23a626b4c4c92b1206202d427091452dfa5f7c13d81e5285e41e4043945b023e0eec2708e4f08325cbcc43916f2a225bba8a2d1451f2203cc020911528ee50fc074906913563f0c96090912bb617d44949026a33326a48cc82a1009612140ad99b533414516bef96cb106207947c2972f228a3e5481c941f20753d36d188c3eadfb5bf47a68fd5215a4eb4b2499912c2626ba9d6c9b307964e04da493acb3233d347ea955d33214f969f29246b3233d347ea9b492dfa26c4cc888432d5640947a68285283626accdd99f323f2453cc6498a92ce6603acc8d6fd2d5640947a6828502be26c4042941b135666eccc8804b08fa5fcc8d383d7061a6324b43959d34924ac4c6c9574a34f5bf47a68fd5369267caacec68b2b3a00dcab797c8afe75bf4b5590251e9a3f54bf991a701c66364da499f2a34f5fcc7e196fd2d5640947a6815f13620214856941b135666eccc8847d1f4e3e3c1eb830d3192469c8199a492562476cb4380b72c5d476e4d5868b0dea18bc8ed8fbf2aee62f4b7b956cb1b33d34b7e941b135666ec272804b08fa0f5c18698c931b2485c7c294851d7667b27d3d6ab2ae667ccc258fa6afe70a1404280372ade6674abb9568adfb5bf44d689b11086207ab7ed6fd010a5fcc41d94f7283626acbf9883b1e9a3f544d885c7135a5bac7da95a50fc23be49a584e5248e3b44a7089b3079654bc81982890256106ccb08fcaadfb26b44d888432dfa26ba77ccf4d09ca16fc05b97f3107653844d984770796130c2568ef9256e40ccae08131270a409295bd7f3107653da77cc9b31faa04ac7998fcaaa5f53844d997f31e9a1394abd80f701ea11dc1e590ad2a5e3be427e82ab256e67f40f580df1e8226cc23b812b2dca3f2c75d9a0e9e835acc819552f935a26c4a7089b32fe6171c7a68fd509ca03cc078957b107611dc1e5941b135656dca978f4128da491c768903302563f2c14299609e8311747a0552f936656dc07b80f509ca54bc9509235246e04ac8198ec723495fce4d697f3136153864d689b11086592440f4f4da83626ac3458f4d1352427431781e50e3e5384c93945b135d3d367a6941b13561a2c4d4871f1dc21bf41459a6b1362643cbef93330b8e48bcda498b12cce3e3c4d7940b1e9648427a6cf4d321e26a4a0d89ab1dc269ac34598b3135e1c7caef89b309c21bf414580b711c24cc407980f12acd4cc604283c12662392401c87892a226a4ac59c9a9283626ac770868b0e3e26c499986fd0e0a4846960921112765b74c59522f89c2) (q (ReplayFast.packedGroup 6 0x5574a909a89246240944d88f03333a5934bef89af016e5b0446d85c70b924214af4962d290226cc4d48f8f30966702b60c9af2aba40942728285010a6d2408f9635304e5b040fd4f03904255eca06d55d36925032918da89135e0a1401a92311e063a82782c8e31ed13c0e7818f05006a3e24b2689af2fbe1394142808517fe02dc2df85c529b203445978b43198a03c481992d12922011cc2d96f525ee674c96e92e1226218bc31286f313522f1ca7d8bb3187e511ca8b985f22ae3bcca8a98431362692c3a094ed2a3a6b12c21cd531a2a26cc6d1984313624cdcca68d92a263021414285bf016e034481980f109ca44c4a195231806a3e24d44964d135e1394142808524625b4405b85bf0b8e0344dbe80f1286640cab68c035135e0a147505433b496047c16a9433136629acd3f89012da26952918c035135e0a14b678ea1810a5624abb91c4b5135484b2689af28a26a247c480352fbe0a1427280851d42442c08c99cb2462095ca9981eb03ba3b149c299812cfa39440d2819b11c65e347e8914313660b9c4d898c313525854a055a89935e5934a2897df010a1394142953303d6046475099cb221655747c09a890c5e5da47df89a9236a3f0c913964d2fbe0a144d784e5010a3a848858119339648c412b953303ba5d949b785a51361489e4d98485244d6a2627299812cfa489c4808fd1351226a44719a7f2c95489e4d982e7244d502e38f940a9ca35f7c2728085050a672c8858119270a3a8491882512a665d947628e5134fe509ccc489b327064714a21883b07320e6c950882128ba2194a405451afbe021427282852a660464ce5910b2aba3e3cc258035270a44c4a289573354262441428ea122160464ce5923104aa094447184672f1a3f444df944309fa26cac48c19b3122421a9c2d7690c4a0692a90d64d135e5f7c2728285010a54849c28f8f2be2442ca99811929b6612cbb4862520b957c6a9093851f1e5934af884b3096e612c4d880351f1e59344d797df09ca0a14042955d333a55cc02391c52b520344abb951d36963e14d6295110e826e2c92455f1ac9a26bcbef945ab58b3e3cbef955d2ae63c0c78282851f7a26ccd6288db30ca5ae4b3e95f0aa4359344d797df28b659344d797df2aba3e2481285c93096548441d8820aa4359344d782d32a41536ea9984b3094a510a9c2d3851076536c05b8820a9b74e1441d964d135e5f7c2728285010a5574cce88212d9e171cdbe9b4928b6047c25984a5096e07eca2198272d835b049245827850a0b4c16a8f81304e3e12a21d9cb1d4250ec7e89442a70b59344d79385069a548416989aea70b5934bef89af010a5574ab98fa5006a4e14a6c94da9f4b26bcaae902527d23e02b4dd69b2f596c468639b111f495a0e2e28ef0ac9b26bcd278ef10b8e1724b2696832582481c9b289ab1ee25d1c7ea97bf135218bcb6f92af119a241c8f889b09f4b52047785731ae625d3461f9a3130696606cc088d0b05f0774c17565791c2595a7ecc9ad061a6a92778cef11faa534c4d780851a2a0a146628bff1aa63f644d695892aee2cbc96892f725ba3e94728960929de693c279953d1faa26bc042828528cd54f64d58c13258254f4d1b9a2f356a26cc9c190c71b264b8408f977903f654b4d75825b1d26031c05a9b5d1cf642d4a7580352f92617c75f8bc735e2630c7c09ad32b764f2c93d9aff2e62232c7df93010b4a34aa7d2c9b12b123bc440f92b129a626bcabb8085050a3f644d68fa5238a55a4d2784f322d626cc2429ac12d7a26ac9609a2f254e6964cd05ac19faa516ab5ecfd5054a5af409a8181031606e2778cef1135218bc7ec89ad29a66b04bc292af135e26ccd2798c526da56247b288212aee20dc8f189ab2a4669acd1b80b52706021408f8e672a15478e3179a4f318a02148f1536da9a626bc7788081135218bcd2798c5255e56247b288212aee20dc8f189ab25824db408f98bb34d654b405a9048a3c718bca3396df23c61c9cd1189b09de33bc4a6989ae9de326c44d4862f1fb226b4d27916b1de2693c4d4862f136245ac6d289b3178a354c7ec8cdb2b62534ccce9629103e20847b28b431a2a2cbcd0a8845106e52449e39273213a5634a079a8531ba5b7c9408c3f1766364cc199aad182a53f4beb9af123ce4afc85799432be660b4b1d8d2925c662dc69992f52ca65d7cbe7944136c63fc2939c4f32e8d3bc64d596ab1de269ac23192729fb33f644d853b9848607ead75c4f31cce0334a96950aaf035e04bd753e983d64fa4058807d09ca4f94d7552efa5de4ee4a0395fb26524672925d24b24e9440e84e97df22055e26bef909d2f114a0684e92809d8b09ec84e8ec4a8275f7c84e94131369501ea039b41259d5556a0395552d915a3e14585cf01995bf6890850124f54cde99b96fd2d1d430696096fd218158867ea9620b1b71894c6d5971b2e25732be3c5012f8e26d2a91d523136967a615499e8ad974274b6559dba582676ad47d983351d5b7e84e96dea19b427486689b4b1774274c5d58dda13a6372c1bd09d306d563684e958d13694aae84e92aaa06b427481a51e3a13a478ab44d09d2d11415ebef9056adf74274b7d5191a3224c32a25cbff289567e6ce99ae733f157365e289a9258e5732bd6d2f92f5a6054a03d407214d4aa65e389a91faa4aa2ca0cbc71352) (ReplayFast.packedGroup 6 0x40c29a9d64d26a65d72cbec5c51de13cce799997c9e77139479d51a99e123c6c8d450dfa1be5c3c73a542b978a26a4a8b942b2eb54b36966964cac5359342e39862a817502c4d554759a2651d2b4dd64d2d3658a446d999d30c6171c2e491692c5a509c9c089a8ac5326c4b149b8734623a0466298f319b65d2cd3f8da51b265934b4d97df17fe354c8578f7b333a5a3473e9863165e2d0c420884525a2524497b985b231a674c9709515255e02dc24284e1077609ec0f286f10dda4364b8b962101e641a4dbd96fd2242691ca6052af987e65c4ae593c7178e4abcbd681dd30d2304c38893cb32ed5eb6142964d1362476469484e117fe516c6899a0125ea5eb4baf965327d64c84c8d93cb1e123c6ccd25a31b4fe2384b26969b2fbe13845ff83bb1ef66674b4698630c4a23445978b43016e4b44a4892f730b6674cc60985f187e68c413d86f121b25c5cb10944b01e641a49e39b7b178e448428099f49d0358a4c798cdb2d3613841dd90af023e5f7c1428cc52e9651344d89b8734fe36944708d932c9a20c48ec8d2917fe354c7bd999d2d1a618c3128b2f168602dc968949100964bdcc2d8e81231a674cd0992e12a2a532497a97ad2ebe594c9f597b9370a344c78d96f5010a3944a6d9450ac53364cb268831198a26c48ec8d292fbe2ffc6a990af13522f14b14981f1f76674c97091d32526208466d8b432922667431785c70b922cbc8f492c71b4a60248f7944b2a2a5d2cbdd97df17fe26a48f79b71178a3eecce9944b2c9a26c48ec8d2909c2354cc81827b03ca047ca2d95cf1a26680497a97ad2ebe594c9f58f193236304ca3c96f4af775134bdd94c925ea5eb4baf965327d65ee4dc28d131e123c6c04284e1050a047cb4481fb187e61d2c04d49116862f1496389a92fbe2ffc5d9980932c662b490a8f4d220d658e5ff996336d962b6a2697df050a2eccb2689b123b234a45ff8d532a2a5d2cbdd94c925ea5eb4baf965327d66e14c568f091e1e61cc60992bcad3759344d691d3136163ceb2691d313615eeea8a963f289a5eecc79969a9ef74ac4c4c5381a7026e1c7ea9b4911b63dec0af94a7295262c48fc946b2f5626ba7bddb872c9a1d2446d88310f223c848429a651052618c3cd85c70b9261949a3962d1fd2225c7b68f7b0ace4c4c9425a13806e684cc235b879faa0a14dc39109135e0214d27946713564b04d88920ca2136e1c6a98fd5198a2ffc5d9951925ee4b748508c3f201e047c6c9944722126e1cb419b113132613cced92b1135603c4c735109ad066c4488499db16865d444d59b6d25a6401c8c191e11dce26c469495152c7e3bcc68996f523a64764975991b3052336c97a93eb30425fa4b299192b70f3f54142811f09c24e04dc3807f2a5a07ec7498e85050a5624b45934510624d040639ae1135d6e1e7ea9381369213841dd8285370e65ccb268831104220a42e392b122de3f54da484e1077665ccb26883110524ac441080b725265e84dc38285023e57948a980b709c20eecdc38285206265d401b98db01e600fc8cd846708d2527c06580e91dbe0aac14c81a925424ae491a5153a2a6621ca8896b9308e1e2489381a5270a630c4688ebd0f2e6a928b7c8d5119e45bca4a976931b65b3ca1299511f1e1e8472a8f81008a6682b1ec9af2cce5932b45d293104220a405b968aa1433f54142811f02b64284b1e8831363213841dd9b49206a5b2cdc39153310e5444c238789272e449c46786f330c56c66b1e883136326c44d1b97b32cca583cb1e811f10626c647789b11335a1bcc46797b326be4e1a893c1bb050a4a4c41095e5224e06ec0df8039023e02dc14285cd326626cca8589af037e00e405b8fd5050a1734c9989b322a64d340dd8f6908c64d0c471811f0b8e4484789996b09ee5334d0898871e42344c7639ae7187e1bcc37886ed119e527c7da923333a226d47d489ab03ca69e4bab5ae79faa33145ff94470b9a2cbc5d990112ea2460c96892f733a6617cdba963f037e26cc01c80b7050a64cc0dd96f5215e36946c99ae72a2a3da423193d9321a26c29ecccdb289a60a46a993d8a70f4e1cdc3563d935e58f4b265b8791c650ec8189152b2e7057cd954f3f9a524faac56c1dd2f726e146898f091e3662b2d19c899112a68ca83dc9b1135a5f7c83d88371e7d4bae975997323b26e1a79fcfd5135218bcd8896dd1e7e5b7c9338f3f20f620bcd1155cb93563054ae55521a7965cc2750db11284d5a6e97a969ab0eb2ffcbe2913730e93ade95888471d6d59364d7964d050a00dc042956f1d415936b2689af2fbe1394a909747135554864d89521135a5934bef8285135e0214aae884327a24094b028035016e57129e8d64d135e5f7c27293d12e8e304ccce8b2f25a246445ff92f72a4226b4421945b03ca30fc08f8d93239233640428d53198a403c97390b311c62384d22984d2f8a5134d5a98c12e964cdc9ed9b6933321df43bf8fbd36c942ce8e4964d2fbe26bca2d81e5187e1394ba38c13333a2cbc9689191201e4b9c5ff92f721e6354c8598bc7352a6b4ca2699d331825d2c99b8fd111fe50f2a31c62f28c550f6a1e8fbea66f34544d98da5215e4cda9e8d521135a236c84293d0b52b079461f97652fbe6134d4a862533122d0c5979491278e65c29e8d60513624f44a405521ac9a26bcbef84e5010a))) (q (ReplayFast.packedGroup 6 0x1fc1219429283213dcbbf4f09afbe0774bc3874910620a147848f1b235261fc89b84f700fe5064bbfc8132efd5356a6a9058b0535f7c5ff85bf165e3fe4a488b43210a64344d690091dfe50d49e580b71a26336c4188cc52f0e65c461f86e730525e1c3a488312fbe0a140f2987f11b601fc0788fb2b05360a446d944d276620a4c9296032e9a2114420945523ad4026a488b4320124f1ca008bb2ae975d2c5ff93212ece30fccd697caa8a7409484289ad08ea0f2cbef8f8f30965804a299b1508ae452a968d0852f0e4b4461f816911b651aca5389b1210a20c4414978711b669944d5871f0c8247dcc319add0b8e1bc47a293470ff21fec79e93b4a5a3618c6a989b1321a336c66297df17fe16fc59792d125ee1714c8399d330be5d2cc8d98b72ca667e486f8faf0b8e1724b0389b31b4a26b48ec8c1313565e1c694982130ee4bf497793270c5e638cc4c916926462104b6e97e927021714a488b430b7e2cbcbc387491062304c4d590852fbe2ffcbfb96572f964884cb65381afbe52445a18b2f17fe2ecc9c0901b2a2e3c34a155607ad5e5e1aa8bcb2f16862f14a8b960730a5401ebc396af136550d6a1a93c3200d5e1ebc38b431ff226c2bc3d7df2f0e42141e09a9336920a1491798b11d763af475f963d08c65d4ca16811f09c226c48e98f331ef64442799c9a91e66354cbef978736920a14842922f2c7a40d461f8bff1766546497b900733a6617cb338d1307823314c269b753196594c0ee8c1313565d94c589a9313623fe4a488d9325ba403ca8a91d91a52680497a91d319b6390c7c78ebf2ea6047c270871f2ac2622cbc39085206a0774b0a89aab117622ca059391165e5d4482686f532e265ccd95982125f611648b09a3d25064304af283ff1e5d3ccec688f33319a6cac01b844b033639c4aaf5787af0e344cac28cc5135e26c4c868cdb289a354c84289ad2fee26a46c9999d165e4b44bef8bff25ee4b74d7499d325c247bc5e292ab36e23eb4a8a91d91cea4bd4dba98cb2ca63ffcc1098291e360f0414284e1023e5734a16975316865244c178f33362e079461f4fffaf0e26bc6c992fb1ffe4a3a955d5cd278d5616ac289b12b9b211cbc39899135d5616bc389af10620a14bef84e11686524484283c12b0a26b4bfb89a92b9a0794293928713624484baa92ab366a6b7ca1788e130c63f0c79080870de264d492f55cdaf0e26bcbfb89a9286a5f7c5ff8c3f2b9a572cb0b8b2eab0b5e1c4d7990d13615e1e04297872b0a59e44d6990d1361561614297df03d25612b3cd7871362643484297f72fbe59e47fc89a90166011c187915908ea3ffc7bd94792d354566bc390852fee26a47ff89b2acf34094b3c9787210a5fdc4d48085016245644d88fff2d3559e6bc390852fee40944d48f8123f259e47ff89b2af0f5f7ca2d97870b7e02dcb2697df03d207ac1e08085050a1384ba99a932a1e672cc135787af0e07744d581e909c259349d797d3149202149b498830e3e58e441093452af65acc16990332ae65a3ab1cc9a907825f7c042828509c20474ce59639341a0114c255787afbe13849d797d30e1e0a14042978710424d14abd924b05a655ca9d7d7df2c9a021414284e1069a0d3c9d784b72c4e5e1ca9990252c0a207c0b589ad256247e4ab980472f523e1422690eea75f26c41a697d31492593404293af2fbe612c0b581dd135607a40f29765050a13847fc9605103e620ca3189ad256226a4d839573008e66ac23e910b1d914ebe1a697d30e1e59341e097df010a0a1427097872a664ebcb02881f135a4ac4ab98047104255dc7249033358e3b1c765906cafa75f7ca2d976503ca5f4a947d1613479632ec6589b0b2e32ffc77f9971289a4a3cb1d4ecfa5fa4bba763cec71d9e41b2b4dc9ab2df626ccb4d83bb321a26b4b55940d35254216842969b2c5226ca842d0852c526c444d9917b26fa26a47509b86a2f75934d8890571de216fc5979a3722f626ac8828bff182a4b5c2e28b432922616c9e5998725be42148d69663010a344c03c89dd240e13dcb1489b3215e36946a98d93135a336cd788eb51e3e4284dbc964d136234a48ec91d0a1433054a48985b279626ac882811f1366572cba68c3f2f9642840ad929b306e012cae396d3294a66f2750d6291d425a6c4d95085ac9a20c441088db210a59343a488311e426994b1489b3259a394c2df85c90b8e52048b49b7d30ca58b4b4a94272cfa3db44d487931eaa3fa44d697690ace012ca8d930f262651949428f7d0fa96c562729b14b1a301fcc685663ac9a6c44b319b11346e5eccb5d89aaa0b307ec50582049ca7394cb14969b1365394eb268e532cc64164863986e9ca701fc1428e532ec26c44ced576193565aecd8897b29ca701fc7298e4b2eca41acbb089aaa8530774a145629ac9a58a473689b0ac5358a49a958cba3b2632a73adb751ce94bae4d88d2925d55aee08f82852d7655f29dcc07f27714d4e9a9964d30de6a3c4d85353a6a665044d48fd517fe3efc7e888e12026674c95488db198a4b847828035023e0a14a239b871b4640c45d988e3178e59342709b49314258d4a06943b1a263b4c79997c5305e5d940f2984d318226ac6098c3f2cfe58fcaf98d5323822d0ca48991f306a5d6c779963b239644fcaea999d239a5a42a3cc4e128f23cd2818c8e311c2) (q (ReplayFast.packedGroup 6 0x11d41dc846320ae4834d81812d08360b9c209912122ca6c9cb885a4fb62268da82bd20d3622415a906c9b1321a26a4906861932fa26bc2798085210a0a1408f8463349e58dcd0e96bb27e241ec88196fb2f12504c8669b7f2d5626cca599a671f86543c8b3912d205e3e12d0ec9ab362268da906d20d210a26bcd2789b12c6e643408f84f3010a26a4b5d907b28265aacd0e8285010a699cd929167040e090c89b91fb329148364d59b11346d6436c8689af241a26ac7ea84f32e8d6436c8689b12fee6a3c736986eafef42140af97f734da48344d582a51362632c4d994b3370e04d4d6697dcb21b26c44d6990d135e3f5490689ab09e60214b5d58cbb1964ab44d989b10eba210c821920d135656d4b4980f3054a608ac65c9b1135a010c95689b3241a26ac8219a8f2b6a0a9407998cb016e3a64a4052adb2fa48344d59085255a393c72680f3007e438c95895ad241a26ac84292ad01e600fc87192b113620a9409a8e4f1c96633ca6b96732a3a5344d8595ab21e556b64d695ad21ce02dc2df9b55255a26b48fc8477006639acce782e72abd6d56daa94d0a1e743cc84a50e3a41a26c44d5908521c602dcab9881f10863f62906d06b25826c449065907b20e2f14ab88bff33a63054a9094ad289a661ca3a9b752ca63ebcc3b92f92aaa6c44ae193e721465104adf8d92a18701fca6796bb2eca45e2d81d167360601e48618f80a94f529ca22597da94e65f2d19d4a73465410ea5390429de3529c77858cba94e3bc2d0ed4a73439468ea5391a2b307529ccc15b11a94e6c4284ad4a721295c36a53970ca583529c9604efda94e3bf2d27d4a7349d45dea539176ab7f529cadf5a8fa94e6a3ad1bd4a7346d6816a539a04acd7529cb3550cda94e4332cf7d4a733dd4836a53920cade3529cb7855c3a94e570a8b2d4a722c945cea539172a147529c8515079a94e41e2d80d4a7360141aea53906aacb7529cb2d5803b006529ea53803531965f7c4d784e12c9a0d34812984b36795936c65964d08c65f7c08f83c1135e13847fc89a9010a0a14d2f940d2b325e040fd54a7afbe047c27094a710764d3403f952d1072529aa96c2852a5a031a9a6d34d294e20ecc65964d08c60f044d782d52f5e3b64a75534db1965934231811f1ff226a40af934d050a069aa53d7df319659347fc89a902be529ca2d811f135e5a24c6b89ab08c60a14d349a5f2f0e587cd8789b32ab6657441180b73265516ebef811f319626bca2d964d08c63fe44d4828534be021427081fb2aba6d240af83c1135a11f4d3891f9096e54c4a4393f3281a664ac65cff913525e1c84298cb02be529c41880393351632e7fc89a9210a5fdc4d6990d13616dd64d78d1336ea632aa3ad475135d54865ff89ab182a4414a905011a0224f0cd744ff9a10a26c4bef8ff9135e1394aae900703ca149c7a2881f108626b4b5590252cc255dc9f450079362401c7fc89af2fbe557414290852f0e5854c8b976503d65584da98ff9135e5f7c04282852c2a416409090072f0e6b747c797df1ff226bc1429615200e645cbb2948128c56d4ecf989ad21e66d4ab0ad0072c2a3fe44d797df2aba4214d6a89b1200e5aac81295c5050a667405b85bf0b925ce48e2940b135e5f7caae90852d56409427282852f0e3e3cca6984b2c0226ccda59b1508ea64847c284572a61502ea058f832c1a5dac2fd8fa707ae0c34c644fa7afbe557484296ab204a13947d3984b20d245b489091c6b33b26c48038ff9135e5714cce8821268a4712d6ac9b11ff226bc80395c5135a6b5487991c5369626b28e2d7df135e557404284e5050a26c48e29569006a40947d2924727ca3e3ccbc976b2eca5584a0555c5afbe557404284e5050a42140ee9917042e08648b6834d204a3e9cab98035135a210cae250079ff226bc84289b11356401c7ba96ab006a02cc4d69b4b35aa44d27fccff9210a26c4c8689ad2d565f7caae9025010a20c414297872d5e26cccce8f3b03d666ac90e965d06de471401c99a89e7726c47fc96af1366667479d97df210a64344d696ab2aba0a14bc38f8f2ae65ce446d945332493ceebef96af13663fe484289b1321a26b4b558f3b02423dd44d5978729a66b74a4056afad5e5e1a7fcd7871ff25abc4d94ff99a265f7c5ff89b11ff22d0cac192f725ba3314842990d135a50d4ce992e12922336c8ec8d5330c616fc59790092eaa42144d88ff9321a26b4c3185c9016e11d41e597df2d565e1c3a4828530520774cf485012a1a50a48ae80792b4e47e47c0921d09ee557c7c792872902583428d9aed29563f149ba515dafbe4214a868501136264344d68ff933d207742e385c90b7e02dc23a83cb050a5e1ca87915d1f0a0b9431797d9041e085c10996b12c466734b71994d10b257a476b841f2c1a48a4aaf991528055f66280908533d25f7c0ee83cb13625e1c82c820102421374a55994d10b257a4b0697d8b053618c4d8990d135a421468996ab2f0e1d2441897df050a304cc1492d11e0e3c3c08f98d10b8e17244d897872fbe5d94c25862f1f1e5204a05903f287e5352c68d8d130fd5d564d58c15220a5d5478493cb1dfe30fc97399872e625d2cbad99711cea3cfcbf496532f2a3ebcc0593271a524c8ac05d80b246e36947675237ad5e5e1aa55c475295648dc112822f2b6e588aa14d7872fbe) (ReplayFast.packedGroup 4 0x120d20ae474c4d85057a0ae047c142908508c64834c8689a9362226cc9609b1113664834cc18e3f1f1e20c4b7899ef13614b064d592c120d61c7cd1b970d1dfa462c8bc938320f252048269b25272a468ca844e3fa41a660cd8889b3106238fc7c6882129025f9c4d84e3fa41a415ccc19b111366421471f91671f02679427b966b136138fe71f8e411c86529cc585983a41a6c444d9998320f25204ad95b11b622584cd2789ab210a0ee44d68463241a533caec91212f8e6c9cb2d9128a99f483482b9a4f1356533c4d690852c2626c4a59828510623e1401b96f53006543403c80b12a1e55bc75b9624aa1b42144d69a4f135654348fc804133e63e3c7fa948120455bd69069057349e26aca6796f5135a4214b0994b327ea20c4a9c89b11b4a047c8f09105321a2f145ff8fbb357e42bc1dc8cdb050a118c6a9927d2b7e5ecc8b983ef2d765444043807922ee1fcc3fb8825216e17142e48b2f31d22d0c80890a12fae650c96f9af1198a4bacc8354cf823e0a14a6793b92eca5ecab09c9ad349e26acb099b11210a415ccbe96ab36063bc405b990d1352240423a862f2186118c9069aab1ef639947c2999b2ec5584e82b90852a1a4834b09830f061a47e42e485c722ce6c04cf284f734665a54d025b03a10a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000800000000000000000000200440100000202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000800000000000000000000200440100000202000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000800000000000000000000200440100000202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 76, 86, 90, 101, 187, 202, 205, 210, 219, 235, 250] 0x4000800080424000800000000000000000000200440100000202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
