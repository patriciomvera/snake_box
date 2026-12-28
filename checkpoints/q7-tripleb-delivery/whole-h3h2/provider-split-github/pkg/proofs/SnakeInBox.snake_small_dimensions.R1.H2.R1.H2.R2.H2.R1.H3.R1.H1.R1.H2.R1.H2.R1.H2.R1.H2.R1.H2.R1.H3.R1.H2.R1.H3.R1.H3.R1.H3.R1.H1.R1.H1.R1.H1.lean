import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca31461845)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c437869) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21a433865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc357f2fc)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xc21742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb215c2a853)) (.fork (leaf 0x16629451883) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbbd702de)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba354668c5)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10c145) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea39471865)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcad8e240)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac3284d) (leaf 0x132834))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3346588d)) (.fork (leaf 0x1ca1b432825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d81b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43a869) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb6d66234)) (leaf 0x3603c0600b115c2a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc31833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x17e2ec4f89b)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc758723e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x73066)) (.fork (leaf 0x13a2544681d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbfd782ee)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1722644a889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1b235c6a8d3)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10f18d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a23346588d)) (.fork (leaf 0xea1b432825) (leaf 0x12a824))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4d62234)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f85d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3545a895)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f80e)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x202304588a1)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1b23542c855)) (.fork (leaf 0x1c62ac51883) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5a034)) (.fork (leaf 0x1422744a88d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbdd742e6)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc32863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422644b889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1b43584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba16c2681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c728c9)) (.fork (leaf 0x11218f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x10e1a1) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e42c839) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb8d6a236)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x10e195) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a432829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c51863)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x120810)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12681c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x13625c49883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021f43d85d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11e80c)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b23544c859)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xf61ac2582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x15a2744888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b617c2d81b) (leaf 0x123816))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x105603262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f821) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x110a1f)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11a804)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436869) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d452825) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be344678c7)) (.fork (leaf 0xd219c32829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4b88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021fc3785f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc4581300)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f8a1)) (.fork (leaf 0xba1542681d) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x15629c51883) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5602c)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbcd722e2)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19231c62889)) (.fork (leaf 0xe619431843) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10d197) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3946a8c5)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b435863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3a472865)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcbd9031e)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742d855) (leaf 0x124818))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b6354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c27847)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e478881)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43a839) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb7d68236)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4768b1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc29833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f636c5d89b)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21c434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x102a03) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc0d7a2f2)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x1722844c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235464859)) (.fork (leaf 0xf21d432855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1422744c821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xda19422825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb5d64234)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1181ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c69857)) (.fork (leaf 0xee1d439863) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x14227c4e89b)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x15222414809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc658523e)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x1a224446889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd219c32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a3144684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1161bf)) (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c72869)) (.fork (leaf 0x11518f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1141a1) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7)) (.fork (leaf 0x17627c4d81b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb9d6c236)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2ec568ab)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x13a2540e815)) (.fork (leaf 0x17e27c4781f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da39471865)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc9d8c240)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc2d7e23c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1b434865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13e2744d88b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109147) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2b44888d) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c48821) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219422825) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb355f2bc)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2b452825) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0xd219c32849) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4d897) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc3d802fe)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x12581a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c629451883) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1a433847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4f01e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbc5712e0)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61ac32863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da394668c5)) (leaf 0x3543a8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x107169) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcb58f240)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xba16c2a84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3282d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1942a845)) (.fork (leaf 0x14227448821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1d432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x17627c4d893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e43a859) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11b806)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc31833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1be36c4f89b)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a432849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc758730c)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x79072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f7)) (.fork (leaf 0x1b22644a889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1d439855) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3184b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f89d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2d45683d)) (.fork (leaf 0x1b616c2581b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e2444788b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ca1d436865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10313d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62744d88b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb5563234)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f821) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1be35c4f897)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433849) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11f88e)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc217c2d857) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x16224446889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1c62cc51883) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x1ba2844e895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x1f61ec3986b) (leaf 0x13b846))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d80a)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722644b889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1a233c668cb)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac3184b) (leaf 0x130830))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742d81d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x11318f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1101a1) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a23346284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb956b236)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da394718a5)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x120890)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3946686d)) (.fork (leaf 0x16625c49883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11e88c)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19431825) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be3746d8d3)) (.fork (leaf 0x10c175) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x107147) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2744888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822f45a89d)) (.fork (leaf 0x1b616c2984b) (leaf 0x123896))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c53867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f821) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668cb)) (.fork (leaf 0xea1b432845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62744d893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb4561234)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32462845)) (.fork (leaf 0x10aa13) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c436831) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x18620c21803)) (.fork (leaf 0x17e2844f88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3783f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc4d82302)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045c8a1)) (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1662ac51883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5702e)) (.fork (leaf 0x1ba2744d895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a232463889)) (.fork (leaf 0xe619431823) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x13225c4a889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21d439865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de39c678c7)) (leaf 0x1161ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d2394628a5)) (.fork (leaf 0x15623445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121812)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a81d) (leaf 0x124898))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20238460881)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e434839) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb8569236)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe618c29833) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d4568a5)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ce39471863)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc8589310)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625449883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1de1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc157b2f4)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22844c889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1d239c728e3)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xd618c2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122894)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xc21742d855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x20230440841)) (.fork (leaf 0x1822844e891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da374668cb)) (.fork (leaf 0x1ca1b432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb6565234)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e821) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61d439833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ba36c4e89b)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13422843) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x202384688a1)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x72064)) (.fork (leaf 0x1ba2744a88d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1be36c678cb)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x118a2f)) (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a473869)) (.fork (leaf 0x11718f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235469855)) (.fork (leaf 0xda1942682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x15629451883) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x87)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba56d236)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea394718c5)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xca58d240)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c69857)) (.fork (leaf 0x108a0f) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f42e83d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc357f23c)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x138840))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c147) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dac47242e79542200c16e426d84da2aaa15dc2bb155909a61348aaa85c712dc58b84b885c3157455942dd9542269434686b685b3195455642d7954e063429681c8856b0c8415a42d5831a12c2169c7830f0e0ae2168c1f7154d0b363da82c6859323a45b388ec858f23e4479816a858717f447c88ba85831aec55042bf8b0e156215cc95b05710af61c6838f02c90aee0a889330573257c0b542b78d7e2a8215ac31d02c90ace2c380a304790ac609e813f02d10abe5348560855b16242ac42a9921e24440b342a58ab20a6e1c4838702c90546556892f02a224ca149cf351e89075e0eb8d988523075c6cb428f83ae3652146c1d71b250a2e0eb8d90833306646594289833232c213fc199195d09f60cc8cac84ef066465541bd837a3292139c1bd194509960de8ca084c306f464f425f837a32720e3c1c7190d09760e38c8484b7071c6414255838e3202126c1c718fd092e0058c768493075460f424783aa307211dc1d5183508e60ea8c18846f068c5fe41cb83962fb211ac1cb17d507360e68bde83cb07345ee419f979e07940cf8bc0846307945de42239536195a110ca9f0c25085654d86068427263c5b7899284230e140b2420d82ee192448b863e841704cc55141f19b56218c6d641d79b1a00046c741cf99121d0c64541c983e62a9a013caa3025e009c09a41c798f605e463e41bd9932326c0c7c18f154d06866448af71915067665a8cb7033706f45534199994e05f465440e38d1e038c555412398ce319461c8af11875047e627811f18a1002e0058c61189e31440cb800b03a607546308123181e307c618800b03aa068c630812318c6311c6248c39187630b460e81f11819065e6118aef1849048e6288c4f180a2b8c603400b8416048c0ea8c2103a6304c0e78c0303962fcc0cd8199033a06840e3819700163d0c7a08b828017002c5c84197832e2e7a0e3c1c7175106860d08bb6833b06745e3419983322f5a0cdc1c917c9048e0ea81d30346072c0e68c35186e308c6128c1f181e30446028c0717fe2fb45ef8123033e066c5df8bc117762ebc04c8bac82472f3c5e48bcb0246075a105c1d503a6068c6258c4d187230ec0f38c31183e30440f8cbfd17ea2b745fb41e7987630e46118aeb184907960f28bab02de2eb20f2c19b175d075e3668aa283ab30540bd8c1683a7068c0e78c008347074c0ea81a3033e066c5e88bd317962efc5e08bbb175e025c5d641d5839a2f820e9c1cb17dd073e0e781cd03922f8a0e7c1cb17e107365ec800317b5072e5f3817717d107260cc81a317a906660ce8199178906760d0819d176906860e381a1174d071e0e381c91e823cfc5c041c980162e3a0e3c1971739068e0cc819f178506660ce8199176506760d0819d174906860d081a31e7e3cf45bf41a380162e320d0c1971735067e0cc819b176106660ce8199174506760ce819f1e7a3cec5be419f80162e2a0cec1971731066e0cc8ba10336067479c8f3716f106760058b868337065c5ca41998332066c79d8f3916f5066e0058b8883332e5c0cbca9d1725002e54c8b848013002459d800a832b002459c800a8327002459b800a8323002459a800a82ff0024595800a800f0024587800a800b0014567800682fb0014566800682f70014565800680070014564800680030004563800282f30004562800282ef0004561800282df0004560800282d72a7c54d8aba82d32a7454c8ab882cf2a6c54f8ab682cb2a6454e8ab482c7002c549800882c32a3c005415f94f2002a0aeca4f00150566439800682af21c4003415390de001a0a8c86d000d053e4358006829720cc00141479062000a09dc829001504ae413800a8253209400541279042002a08dc759000d04663aa8006822f1d4c00341158ea2001a089c74f000d04463a68006821f1d2c003410d8e92001a085c72b000504263948002820f1c9c00141058e46000a081c7210005040638f800281ff19e400340fd8cee001a07cc675000d03d6339800681e719c400340f18cde001a077c66d000d03b6335800681d7199c00340d78c7a000a068c63b0005033e31c8002819b18d400140c18c66001a05fc631000d02f63178006817718b400340b98c56001a05bc629000d02d631380068167189400340b18c46001a057c621000d02b62f58002813717a400140998bca000a04bc5e30005025600385e10009024e00385dd0009024600385d90009023e00185d50001023600185d10001022e00185cf0001022600185cd0001021600185cb0001020e2e180088103165c004407f8b26002203ec591001101ee2a1800880ef1504004407588a20022039c311000901c6187800480df0c34002406d86160012035c309000901a6183800480cf0c14002406585820002031c2bf0001017615d800080b70ad4004405383460012028c1a10009013e0cf800480930674002404783320012021c197000900f60ca80048077064c00240398322001201bc0bf000900ce05e8004806302cc002402f81620012016c0af000900ae03a8004805301ac002402780d20012012c0310001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1584559448f8ab22aca241c563156512062588ab088f71eb455444798f562aa223bc77f154911d6000883488e727b4557447194162ac2002c00510e911be5048ab0832b06542e0446d8d6e2a82235c6b5154111a635c8aa088cf1fbc55544658fd62aaa231c935155911864988aac88bf0004162445d81562a7c331445b92662ab222cc497155d115e0bc816c88ab05f43ad403582de00d20fcc1f9154d114e24f8aae88a3126c557444f89322aba226c49d155d112e25c8ab0832306442a441f583ea2a9a0f1c1e3154907760ee8aa480f3000c03c41d983b22a920efc1df154907860f08aa4889327bc557444793e22aba222c775154910e63be8aa4886b1ddc552442f93e62aba216c195150d10ae3f88aaa88531ea4554442793d22aba098c131154504be0978aa2884b156c559426f84de2aaa138c2711555108e0bb863e883f1b84551441d8dd22a8a20cc6e31545105e3f98aaa87eb1fb4555425b8fd22aaa004c0090b91073626484cb1579013602686051549065e12d819718de31c46338c6502460fd40cb8c6f024631946338c710dee2a8c6288c55187e073461180e318490fd655081451546313c62a8c3f039a08ee611869f1849065e1fa823b18a2313c0cb823b189e10641fa8417039a31046138239075e06d411a81e5078608c45dc8ad31775106611d8c4f07ea2a8461d8c3f082e07320cbcc39187e065c0e644179846032c61241db83b62a9220ac9a10d1a084a209c32506560592207cab10b1a2ac40c681a281bf037c06d8164880b2a843fe8651058110064c68b6d13250ffe55182a300b204ba1fec0090b4a172209ac13515450fee4b88977157d0fe62818b1d0a010f0e1e18bcc847708ec62c439387263c221fbc3931e0d0fd611d8c5a836b06d45fc43af875e30221f9c0a9054608f21f8ce4d12c2393a1f7c1d308861b7c09843dd800a05a21edcd7303a635c21eccd471a4a34b21ebcdfd11f637fa1eac7fb0fd50f3e522852f15610f1617a84ba874b063425c406180c2184455143978a5a0a72155c2c7074a05aa0fdc1fb154d0a762818b1909f5092e4898247857e2aca11bc58d0479079e29a81ab0a0d07562fb88b683a7074c0ea82ab154d075640c8aa283a70a7455541c7845e08b40b241bd955e144424b41a38a720e5a0d0c16f0bd9066655487b116b61eb209cc7390f51047e48b891502cd0476551820b15c204e2074c99116e62632005c1a1078a06640de81cb192e071c12382370016068c0e981d518ee319463c8c2303ce04746128c2318ce31945fa8bf701d21a94550411d97fa304408f8c251846319c6328c05180e04743618aa2823f307c6068c1d1866311c08f8c5c846f08dc616824b0246310a123c24b0246091c6238c5f001631e21e2c19d1981068666a8cd3078a330c0d08cc4878b072c6498273051209760ce8cbe839709741e2823b18be072c1238c48878b31d411d8c59189e31446398c6715e6319211dc1cb188a310c0f381cd833e30a20e5c19f046e30ba0cfc23b078a0f3c0e581cd0786067a1e7c1b517f50f161d78c0a87870f0c5518bc90c222f2a1e1cbc900c22f2a1dfcd7f000e36021decdb9000a36ea1ddcdc7110a37221dcc3b9154639f42218e7a877339ec4e58e7c876f0edc5578edd14763b6a1dbcedb0a2a3b721c9cab31e0a0e4c78143b59e4a065479342499e5a00247974247846e30cc12483af03a6303a11bc247076a06d411b43b5875e30320dacbf515522fdc16c419d996a06d465a819d15561d8465b41b5954a06d465b41f19b5a07c455882f71b550ece3a087a887632a9c102805505a10ebe60280ab180d07de2f986b683e721fc4d285f5116d00ee55381f3007607da1d6c5ff134a0c121d5c17b02d10ea6177832505890e9e44182fe874b210c45f43a38f5e2aa21d0cec109aa3b0a1cfcaaf13de2d944f8439d87321edc17d439b925a2ab21ccc7bb0f7e0b1a108c38104210e4e2b88393155d019e1e3806707990e5e17a84b0872b1de4552419b83361d84555439394ce2aa21c8c6f102d50e3635e8aa080c3018455343859212242c0b5426b84d609d458687f486ff24bc556437d93d62aba1bdc70f0e222afa1bcca1b142e285450c816b0e120dde3858abe86eb3b0450e8ec286e725d44bc816a86e326545aa8996865b0cb4280436f955e13140b9849a86db140c58d84fc86d32ac417684c309762bec25a4365936e26fc55f42599a6e096469c43638c8e1ada1b0c87d02cd0d76785858f1e190d16295834486ab2be40fc435187160e0c3408314869f0b1c45c434d99e2341a1a5c9c113310d1617a8358826f04dc55143438a5613ea1a0c93715590cfe29684fa867b09ac555433989b62af219bc7370e590ca677781911de10c6e583826a862f2aac14b8300862b21e44ca43139d823b0c5118a2502d50c460b58843126d0c3e7108e3682ff3a1c0bf8e8886173c3c185430d90962aba099caa3053e04ca0c9c1931e310c2e0c98f168613285c50a8abe8297283c558410582960412089caa50ef2044c3bb410f821e2a92183cec1098e3b0a182c8b716d622d20c9cf1303263c52087c10d021e1dd2181c9a505fd0c06555822504d107f60fe8aa685ff1a0417ec9c1132103e607c811502d50bee47a88f7157d0be64318ab0820b04140b342f19a6e093c69c42eb91ce)) (q (ReplayFast.packedGroup 6 0x14ee737853b1ce113066cd884d1b3912fe26084be8bbb212c4fa45db9a6e1ef469c45c989d214bc2758e6709da0a3c2e445d982d60aac42185d7968222f22eac73f1436109a0adc741154905566338c6502aa056c0b445d18ba22a8a2e9c19b1549174614f812e8b9f2aac14f85cd837609a2180c299060101de03b8abc8b97211445d40b9886a02e421c45c989e23a6c2e28ea90b8f3ae476345c587720ebc0c983bd04ba0c2c14444bf897e2af22e1c2991545170668c8d2c8b4b22e45b088ba8847192421145958a5a16921c6c64f127104360868494817f2a842fd88b90b2a02fc5a2838c84df2aac1348aff04dd16fe4258311916e02ec45f42bb955a0aec15c864f062116f62fd86f1071916ee289836c8b73144c0f345b7955a212c532837e8b6b198421145258a4a141a2d8caa1135a17fc2d5caa10ca2202423645a5837613ea2d0c1bb0a6a13ea2cdc58d031a0fca0acc16b02b2053c213459994d22ab22cbcaad0c9e14a22cac0bf017611a22c9c42901e60e8a223caaf06aa111a2c8c589091d09061208af90485160e11582290a6d15ee39f8a2d084d15e655281dd15ea078a2bbc1ab067d096e12d8b5d08cd15d60d78164883f02ac054841e8ae710dc064840c8ae30cfc553456f8ebe1d740b3456d8bee06822b4caad0c92299429445638d362a843fe86ef0c9626941604561955e29944258472866f1d7419b4529955a212c294455f9542193437782c08abb05ac163885711dd111e557842f088e211439f816a82a7111c0a9837c8ab7274c4ea81668aaf20f423a4553837606ac55287fb0336105a2a8c5110a95128641d84a08a9b274c2a643559432286c0b542d1954e0d54168454d907e12822a5c4fd16061412069c03f01a606a401a454985e6117a2a3c22508c915165598589091e150e115822902c915060c3845683b3076457e81da8a7f08041028168808301040df80348a7b1a4c211453b935e2ab229bc32f06620592298c85b08e914be72c8e411c4a38ba294caad133e0dfa290c5110632140228fcea31d6d0a3674b8e730519145e7288e608a1738ac72144b79c5638f225ace031c3107c60f88dec877f37646f643bb877e0eea259cd3d1aa112c668a8d2889573454697427784ee341a0cec19d19c50a2e6648ce284c3067466e4235999233720f8c1f1046a09841458da283e307c46ed423587ee08d425b8d6887ef0f0c25a8d5287870f0c2598d3e87870f0c2588d2a87870f0c2558d16878709dc1e18d0884ef097c13b8cf284bf067412f8cde833b09340ce8cca87ab06ec55581ab03820f5455243b7939a18721daca850c2d0e4e541865885bf16d416f419f833e0fda0f2c19f18aa07941db8c6c849b067c12683b518ad0ca6194839287730ee41c944f79d7e3b32279cebf1d9513c675e8eca89df3a7475744ed9d3a3ab2275ce6b052113a67258e5c89cb392472e44e39c96396a270ce491cb5136e7108e3889b337e470744d59bf6383a266cdfb1c21132e13f8de483af35740eb44c99abe075a261cd351a9112ee6878d208017002c67f44b9801633f21fbcc550499067e1fb819f18550fde6138c4084933c7412442899e360922139cf1d1e41097678d8f20832f065c6734231832e3392005c197001633a20e5c2311999065e1fb825d051209cc0cb81cb19290fde1188cd087b708c466742499e3e09220c9cf1103250e4e77f8392877b3bec1fb43299db20ca21dcced706510ebe76983ae852339e4148428f9cee0a3a0bfce7502fe0ee4740417f82fe3a3213fcda904fd09f66d3827c84cb369413243bb9b4209820f8c28b07760ef46cf81f11b5d0ef61de8dbc87770eec6e541d79ade075a12acd6d04a908e66b58238877f359c11a428b896e0a2c1df8d6507b635d21dfc3bf1b0512de6a784b59a7612ce69384b19a2612ae68283c399de09de66d825f833a331a126cc6b03c906761db819d04ee097c6468c69049906760ce8cb8876f314c1dacc27187906d65dd81b485272ee40da4249852609241da8f2a84930924799429385260edc1da8f28876f0924798432986523bb41db8ee286530ca477b43af875e3bac1db8ee0875f0ca477a429185220ee4742429182fe3a42147c28f07723a0a147c17f1d1d0a3614683b91cfd0a360bf8e8a84ff09fc14681f11b6d0a361de8dc484ff0eec6e9427d84fa09fc0f88db484ff0ef46e1427d87763742132c26504fa07c46d9427d877a3702132c3bb1b9d0986130826503e236c2132c3bd1b7d09861dd8dcc83af075c13083db1af909861df8d8a84ab0a4412a83db1af509561df8d8884730a3c11c83db1af108e61df8d86846b0a3411a83db1aed08d61df8d84846308c413f819719220992118c19d197907960f2827d04c2095464741e5833a32ea0dac239075e06d411a81e504620f0a253c7451551129677283cf1dcd110e4e5844315450a9655985850549128e5598589054905b60bc81b9030e05b2250c0011102217441a43c5956216141e243a980020ea21bdc17902e205b2043c1770186028c043433782f20cda1bcca15142e0dec1bc42c580020b3c16241b782f206dc0c4816c86c72a843428362893f074c40d438b95660e2c15642bf857e2aca24ec6a10f2e083224dc3d115c20f2a24ccaa10d722d1c15b4497931e2d4c4cb449595521ec45a487ae8923) (ReplayFast.packedGroup 6 0x39a341c0cb0d062a8a1d1c0cb0d3e2a8a143c3a31552203c1438aa087472a944058aa882b3032c34e8aa281832aa45578aa50e8228f42c984390746030408c81588deb14dc37a4473812211ca2dac90d0c9216d2370c3830dc117262e48aaa8bcb21dc2f24571833615c22c8cab30f32164229ec7970c9214f2250c9150941010619080408aa30c7c2a843a59562161c1d241a980b206a2263c4df098d1afe35f8aaa88b7116c55646458c8a2a9a12dc25b1555153648a854c84470b6411142db8cc62a6416d428b87b60a2a37cc9a10d02264a37bc73508511bd6442899f13291bce15a86ed8a2213f2147ce67051d11ce2398aae81cf039c0b2447386aa1cfc23946eb94c610b2071c0d901ba0592065c0cb01c62a82374caa3026a2b5409b44eb89d613b20d4c0c503521882335c25f04ee0d341048cd682ff394c0aac66b1cc605fa0a4c1490dee2a8a099caa300be04ca010c021003e319c632815502922a843208aa28c772abc74f8ea51d7613dc1dc81930c5e0c2c1de863b075d17be3738213133e2ab228bcdfd163e37fa146c5170519147e7538ebb098a13dc74f83b90a3e064c76485ee8dcf246455645ef875e17ba372c68f06c321fc1b046e39566109459284908b5f16bc5408aaa8b33166455446e1955a246420a46df80de05a236bcd2d1a8118e655285ff0c711b3607285368ce32a8461d86708d23270455146858d221a1230dc61b15590bc612c82f115791b0e24080690895181e0a08143039a0ac2287c50f0c0d1afe1388ae904d11af64d0898e86733b0476183a106711aee69b86551a710876552827b03b9086e10d821d157904f609e874315491a4e06180c502c9131e26384dd156205a451186928d7319a475446b785ea126a35ac7ff146a10b2290c5350a411ace558852d09011ac6558852d0895133e2678a1d15611abe35186a102cd1ab60978ae702611a5e55586a30d2d1aae3fd8428894f2abc25384268d530f3458a83ca8d2f022c042869715551a9e05483cc8d4b02a455146998ffa194423646978ff615bc232400380060f9c0b441898312120234ac05502d11a4e001816a83f32a9c0fc8ad503f51a3e3468685934a263a2abc87d0aad19f60cd85008cf70a8c0e442e7954217fc1734175954a077c09ec175094e2aba013c13d004e019c0b440cb81961a7c551431187ae381a0abc8bf0622055c0b545b58d2a16d209ecaa3027a027c09a45258a12149210fcab3044a0ab210ccceb19da086410f81688cf310fc33bc0a9078d0e4637783908ceb21e44d289908ce705040a18abc8ce3048c1268627189d19be34b875f0c1e15b2302c17d02d517262158b55082d171606480e11542038c20b453b935626cc55f44a58a761294302453b955e129475d84f70c7617120e7c4a50a763a4c7068e1f1c0e17220e5c1cf19b22a9c5528cc50412072c6708cf48cdb12942e244eb8a7613aa146ce930a760a320bfc53b02fd0f6e0e783da877713041dd42658982099213ec4c104f9132e26084ca8463073c11841b5839e072a0cec1b5039e06720cbc1cf032d07c60da81cf098207c2130c1b5039e09821fbc1cf036a0fda1e1c1b5039e0f0c6a84277839e06d413b425f839e06d412f424d839e06d41264123839e06d409144bb801612ea1dcc4a507710ca62528328875f12941d744ef9d2613ba276ce9309d90a3e29d828e852314ec73682908cd73a4c74c46699d263a6a333c6850d12059a331c84d155908460b282110cbf0bcc1e34245831a091232ec83b06fd19660e181c502c9195e1ec8d111a3119563e087bd02d50be652284fa85ef0bdc17c45e590ba179222dc46116c2116a329caa3019204d2322c1f5160607f2321c535037e13ea30dc9a10c350b6616c8aa88c83319c37b8c648c7f16340c6823e8c7b2aac0dd829704e118ee7638ec906ea3acc75a4639901210d231bcec10c523b0a31ac1b5039e336413b463393762662318c51b03561402262c4a51d76131427b8329075e18b60c985ef877a0c2c31744b9943a1344558400b839e12e42f78cd7052618b400545ef8462002a149c2091985073e64482931912322c2f781cf155117be0ba8aa485272abc2538c8a836b06d42f78aa10c060a4a260c4c1155918be79182488c5b072c0cb462b9556031c14f85e085030a042fc84288347068c5584629945a28ac0b5457b8af62aba313cc67028a3192312c05913822a8a311c6950d32059a310c03f0069187e39a84348b7b2a8437885fb0b7a2d1423445bd8b7a2a8230ecaad109a186e328837e8c3314b42834515947614545574617900e203417d414f9172053c45b41158852045423d45658ace159230ac1b10c27144c27e45cb858e172c0b545d9858e17622e4ce1d1c6a39142e446118c9e0aaa2ebc5d7117d181e2848abc8b9b2aac14b85cc8c0b3aec27b85c5098b3b1c76483071d623ad223ac83708e9085e675821719d90b8e5588183098a0b8a300ccd9046907967178e411ca5067e554847916ae11ea091c19f02460792242c485089517e613d815b155117be149804d036917b67608a2d1d850826675820919d90fb672683ed1c9d15e602285788bd72a8c054812e86e739341b98e4e8bd303fc079845a81eb0d0407a837e8bcf0bcc24045e5907611d22f1c60d11d11786555827b034e09b22efc05503e9))) (q (q (ReplayFast.packedGroup 6 0x37c40e742399aaa08e2177c2ef078d0fde72284e90a5e13ac14784f10d723ae41dfcec7075e18b21b9c2ef08bd08666628aa51ca60cf41f68373096a08641df83f707751e3e27886b90b8f171c33642ab858e0aaa25ccec109723b0a3c6c3870a911e2e7188e41067a38920eec28303b9010602c80c50081150611485408f131cec3fd8113087217dc08c874509290e661cc82cc8c130ed430443a98752059237cc0a90d5910962cc86f9084a05c415e478794c6297455f478582ce14f6330853c8f070efc25a45e99552193c2f4819e8f03257c22d477f909227d23bec6ad15450ece5548a650765095e69b82571a7111d6429847481c32aac07085ce855b0e0c156439b90960e6a334c3830cd10c06346868106022a8a3bdc9c1132902de05b82c08ef307bc09741398ca2299409c4769934211b2298c83f0a611d9e32887688b4b095c0b443e787da05a41b9ce4d07ce393a001ce4d1c9e0fb40018372855716942fd82aa87930bdc1e4457f8ece05aa2b2c57f0ac907c60f884b486a327041a8477792321a0c4ca89c1070e038c55147759c9a0f8c727468b8d1617d42364757907e186a1dec90d137626521d4c29b07510c2e1de830a8cd72684486866a8acf2acc2b3857f09211c1e2b3856b15791be62cc8a6508b119ae34089bd13290fc648689bd0df10d761ae83f0894b0d7425240cb8eae032c335451f86ba147a0ebc70706ba075a31dc35d0c7513161ae84c4839f1c1c1ae81ce8c6b1d5c06586348cdb0d7433644b58e0e12d226dc70709b50c3e383830e833b032c0ce41f181961d5c0f84261819609821fbc0cb0eae0fda1e1c0cb0eae0f0a13bc0cb0eae09da091c0cb02450d363ab834c89771d5c25d400b8eae002c6878d2283270d740c9430b86ba0c2a3b9c7071c391dc63ab8d0c8edf1d5c685476d8e0e387a3b5c9ad0c0611b23b4c9ad0b6d1d9e42b855d168623aa38cc60f11c901f60cc807c873b2acc2b3857d09050b361ce82cd05f511465598483161210921c8c67f07221b020a8c15101f1027604e813080fb11ec24a85990e3101de228807708b201f4228462d86ba0ca431644b9897205ec31446b38b1a1aca3b0c757019609841a6829304ed1d6e4e0871c8dbf1664245884b085d01ce039805302d100ae019802b0dbd10f621e80088eb3212c3a145178a2e37a21eccd3307b10ade1608b3f056d03e621480f908f515060b885408eaf34041138d028eab146c2a546579a4a34c432b475395660e0c2c4848e8ea3053409842559ca609523a7c6b91d7115d6440888302cd06ce0d98574896712cc1dd474d812e23aa3a5cd3704a634e237fc299036209ec06385a904e9097e0658aa318a2189c12f45518b4e1542338c58907e509360658aa3189e190412f423b8196093433840cb9846309411d80cb154511c668d8d2d08e1089e11386ff15551d264cf811f092d19960738df487272ab44d686510735088e11183930cc91d163ca879702cd1186556839b16e61182126c24d024619046284743955a267c1a0473f83621cf628d84fe83132ac417a81888e6f06e40df82bc8e672a8c2c680a907922a8c17b82ed05ea0ac439988ea8c0b0f9c4ba86048e67018409b472f8b1a19da33cc2f50b1a19e2385c2391a823552027c04f02d109560aa8ea48317062c1bd42398e1608e20ebc70b098634cc0eb8d450996356426c8255061e039c2708df509d6382c2788e1f0df619b21ddc70b07751cb6385825489931c2c264472b8e16075a0f8c70b03e11ca634089a51331181630281688e4f0b9422f44a59d622ac413f8eb9094a13dc752866d1d420dd4763448195620bd41e280430901173655585a90b99054e48c8aac8237054c08d816a8e4b144c2804723831a12f2390c3d100620f1a0a7c5150a26053c32ac5ff154918be193853509f50fc67178e4709d213ac27883b9032618bc18583bd075e3b1c75c86b9051e395c29783f11c75133e16382ab0bfa169225cc4cf097205a231ec65515511736555863d15d2173238fcceb0f1a33b22edc5db155111c66a18d110961109e4958929084d11be558846f16ee11c238ec99f10f20dc2263cec11d862894263471b88ee2d0421c471988b204f609e8aa88e2f267c38b403d848600f411e4049955e06f4288804908a51ace558818d0d651c5e4dd83148e2b005c008829a870b37f41c28dfe8b87170c1374711815210dc1e3470f8dc62aa42cc861a8e1b1c2438783128e17358c1438d60832f065c66c8ce08e0f385470989191559131e76084c71d851c16343820c8e072abc3a0884b0823109c5bb837c817b02f40b5440d881a106c2088abc85ab2ac42c382d48e032a9c0d581c88dff1e645544207840e080c55e46fd94ba11ea37dce331d8e391475c8e57051e1ae235eccc505162a9467a8cf70412335c11a431b9556035413d826d95560c6c136469f823e1af2334c6e70d7a2ab2180c30115550cf67298e5507e238ec25b427195560cf457682708987130c6928d308c4316a424740f188d203c4236461f87ea16bc559415f86fa057c22444ef81aa13b60ac846489831884552816f006a059c026861e84d709ac232429185221302132c29109d908e611c8264846308c467c4197832e33ea260c66909dd09fe3348eaa84fb09f4260827f1bcd1a7613e8de281cf09f46f040e581ca) (ReplayFast.packedGroup 6 0x10a42de8405027a185c22c421b954a0f9c10d8578810f08ac16c80868dcb02bc45e457f94ca055a291c2f710c21c421a0c2c70afd055e327878081eb03d40ab834084db1b9455388790a5a2ac44cf884b00ea2a945548a6504da0e0c3998523065e0cc42a2426d954a267c43c826d14ca14b4558884b0f161c7422189c10b122a8c15180a90b4a01640f783f3045208ac14d8165078e018c291859686971a6c1a5473394ca165a2aec2c70e661572291c1ab09fa148c28a85130baa0b1a399c60d05911c365178a15085d037e55180df0e191cb618f87548dcb2a845548652804b00941ff4523835613f43aa85228d4f1a746fa431b8456021a136caab036209ec359826d06360dba1c6c95f07190c261848abf145e1122343caa106ee1ef2291c515117d139e28a851b03e511c62c486a686df0e8c1b7442182ce156c39c837c88071a043bd43c98b321b8a1d0c3a301c60dbe348899486d716241148798868f1f7c24a433984520afa15cc22b057d0a5655180c30ee10a2608c82b884bb0974144417582ea10a2142c4eb0a5e1e3a10cc29b050904e655089ad0bea1a6209bc4a9091d032e55487950ffa04e2041c123046901ee705872c80ef0e0c2c2848e80eb16bc2d385a9154a139c372876f133e33140da81970016344468e84c31d422abc6928d4b15563b3c72f859d079e13d40418ef900ea14d455340759bd21054109887907ae1e2c61d83a30d36100c71d823b1546314412f828b0c4e1b7c065865708e21e9411c827d0d3a13646fa8e0b09b601d4293852300f60e8466b8eb119d61eaa03accc504760a2c12f86df154a31445518627019611c411c8d11096202a471d8de91d422abc03b81370dd204d40308cd7052a38943968e4509d213ac10c8aa30152162471d8de91d422abc025833900960dbc3b68421068e0dac03a873286733ac419c8421068e0dac03a83c911d50ce6178833909661a1a10ccdd51bba37c43d18e2f0a5e390414786b9098a3a940aa8e530eea0862343c68707ed1dbe3b78aa08dcb169c2d78aa50f5a2ac44cf86e51552084c53285a7133e16a455583cf09ea0e8c34d8aa30f7614d455347bb8a9a21e438e86af080626ec5538179054606a414d858902fa165a372c5a70b522aac2d784151541191e32386e48f5b14b455347758eea0bc23d5c3f707861a1a3c5c9bb0e391dc6052813680ef01dc557476f882a2aaa1fbc76b07ed1db63d68aae8e8702a437446879bbe0faa159c22b0565118e4cf87431692118a159c2a3056506de11681b689930214343427d899209f2395c72b04f9132e26484ca84e71cac2654193832609ca12ec19304b9136e3b684da8ed71db471a472d8eda38ca118c2310ee1065e0cb87708dff356c39646df99ee1dba2f4c5e915590d464d283508c4318845594547844e151a22dc45b155914c648785308d171a2c550430187460c02359c2250dfd19be3598ab08b3f1dac55044738a2a1b7a186c51b0a2a144c1868304829f14440a74093812611ca199c885066505264068148832b167c0ca46538ece2ab215bc2b7154118ce43d866e80f31e2c5564073806e01ca022c045027e081402a807887771eec1dd44d7933e18ca03bc141028619cc03b870709ae1eaa088caa30ce6194a086c11102191efe55089ad0d3217d43a247bd95420de41aa864d056d1de6158820a8e1b2a8c21b86eb95460a8c05487790ce10f0e1e183ba86ef20143fc8308829326c4375409d9546052404e43139d823b0c5108ec306261c3450f83768f73349423846fb85720d543dc816a8cdb13c4705866d0eda1bea34cc69915411e3e1478eb115622abc74f83750f1d171e27885c6869b0d34255429995560a64112826e8f7734441e147b990b2212400247b783c22b440ef41cb83961dba35ec6bd0edd1ec60e9842a8f5f0ac437442118b0a0e0c551871105e610dc0548671045208ac06f83ff04211eb625f87070f550536633814d18c91eae3d58aae8d0f023434347ab88a62bd4227417d954602a42d2806102f9116e327897908b514762cc837e850b0dcc2a2417d878e009c17b817d058e23aa0cac51d0ad6106c142819480ef2abc0a0814300ee0ac23d3c84311e622f230bc59902a10b3655482cd0c2e11ea0e7cea1039d13765598383091d07966f88e571c0e0a3c0f243ab9d823b0c18984df09ba0eaa3b9ca65155d1be61df8aa28d5b1b5424e45a58df22a8a2a0cd371a72094e12985a4834b06942a044f795660e0c2a2446d956608942d6848e877f02a415186ac83cb0a44252877303ca05521aeceb9098a13dc7528ea106ea0efa101c28f0d7213120eec20303b90886030822084ab0d74717852f1d823b0c720828f09be289435c800304aa131205bc0b708d901de0b980768f3f33145528aa719b208243cf431186221dca1f5cdf10f450f8e7268e4f07c60fac55e44b59bd20f5c25a47a59ab21cb232fc58502ca0a6c32f45ed99ea1dba268ce9f1c76391427484eb155e38bc2978e41051e3a7c1ae86b91d823b0c2f6863b09a205fe001817e8f47381c3b947a1933e1abc109479f846a0d323cec02f006e1aa2201c44308060dc23cdc04d009622da343c6870d3d086e7268e4f07ce0fac1f1821a855726b41554799830e0fca3c9c34d1a351e461a684b08c0b394c1f6ce4d1c9e0fb44bc8604896b)) (q (ReplayFast.packedGroup 6 0x29201cc047025e04cc01c814102860484028837305d20d64037835f07a2160438340399546017c29a812f026605040a1812100720ac412d82e906b201bc03883d108a615f42c0850e86e72a8c02f85350d110146486878a808f14d420e877b133e078410c875f0eba148408f82130d421abc1b0883b132e233445f403980a2113c023803903fd0296551805f06e6029214ac20b087e2a8a135c4650eba047c109425b921a1e2a028c051008607fa0f0c25b04162a8c2d3862f08762aa43fd805f00ba0784052425b8b4e14d427d412f8ba204ba105c219041609ac2d48aa90ff61a5c238875d023e096a135c69b043214d455483d509f5082e34d841d043214d42d3862f07062aa43fd83d509de11c42a387f50a4a09ac0e9856504f210f4219840c82672a8c02f81330f62082a0c4c41d043214d40c4875f0eba1e1433e85a708fe047c10986a1052a156c1e24213933e084a12dc99f0d36125c12d84010d5a0d82173caa10c8e0b9a14ac6a10751062629a821915521fec24085a908e22a8c02f85c903120a542d384650d421a5c20e85570ab6140423f83c48aaf1a8419b811f07530ea43574189890216a4554821908b22a843fd84650d421a5c238859d0b4601740df85570ab606222abc1ab15521fec53287410a6a212c51c89f50172155a240c53509f610745548535043206ec1ea86970d4212042ad850508fe0f12240c535083a19dc55487410ff616e405c8a650b2610e40b58849090227d22abc59309030d542d043a9933e0d842ab88db132d0a560e9877883132ac4551805f0a6a10fc1e2848103120ea430382948b432aa45328593017218a41e2441d95522abc532841d081d0e062d485a083c30e040f0476f8b4e243420a462b8026005c315470380be10fc3b744898c920eca22bc56f017108665598a8100ba14d4554840f0b12086419583250a8a0e2414d860b030e08a428184570dc60abc24485150e05086655985350c8613ec0dc82188f1322144cf83708f031e2455446d58a2a1412358ca65083910e6554873b0872046424a448d8ca20eca20ecaaf14721c0a02ec05d1565106620e8b510831121e558818d0d61083e10781688847110c1b8412f8f6204ba02ec6630846221418c8327133e175c02e875d0ebe047c466837080bb108c4428327090e2aa43c1899f065601743fd85a50d361e0411387950f2e1b5424684970f560e2c2d483f48f030c9c4cf832b00ba22143c081b909f20a6c2a24781891a125c238891904f6087a36ac1b909f2128a246ca810a8a0db414d848d0f01029655181710c16074c052877c890f2aa45578a6514721c0c207442388462aa42d287828847121c2d485a715022aa434d87ad0ebe1d7408f874908020d843cb84230daa096a3d6c69b090e16a42d38a8115521fec238861f0f2a1e5c3d5c36101d21d2436d856c8f3327042ba80e8890f14d45548663081e1e64282848709f606fc0dc829b08a105c60dd81710aa51e66557867714ca1d04208478f85460b5a144c495087202e4144472583561c923c2c19b09f51e0e550865105cd1bde3ca86f68c5f066c3174781845205b2154c2a90f09182e0df860a8ef714542804779831e07223bbc2a30e4518063008775852617b2240cab10b0a12022d2caa300be0a8c2d247719d9e0eba3b7c35910f223ec45f476d94ca18720eaca3916e6245c08f836103a910f62c0843c8e7b06ac39e473394ca1082391c587031a08f237ac5870e4509162c382448d9b1fec3a284648d7f346436b823883cf146c0f346018516180436f4689954600ec3bc4189956216140c44677947a14122d2caa3087e1692315c5350c8613ec305c1b902c9178653287390ca21ff43d444ed9546032455182a3015210dc013447188ca2d44215445b84ce13b222cc7fd0d1a1192212c60b11d50ffe6fa83239c760c8a09ccaa10d1204e203ec07d1551064e55089ad0325097e5508c3b04bd0a1674f8e3b1c8a13a4142439396e20e4a1dece0b09b50dbe091823b18a20bfc61d43239baa0f5c6ee8e0b09b612d213dc5a91565092628a851b043b212c45b41e186460dca0c9c68b023d05f66f483d70f0505c65aa842a81bf0cbc27e4075818e0dba032c193049100fe03a8aa504da2abc2898aa70a9622140d5803f154226b40d28065155e06942898aa9154219444d6854b110a06ac3fe8171155e06942898aa90a960cbc1988583057a109422c80de82e3100c1b8830105ba2a8c22184050bf602a4012829b0c2e16440a8406595560c5c36686830eee0ef4201899507422a8c22180630b1219da01fc075154a09b45578513154e152c35f8aa7007e1e2c03a826d155e2a94289862b0a9500fe03a8aa504da2abc2898aa70a9605f40328383007e1c7422189c115460694054829b0d260ffa01fcaa50356144c55585e104f607a410e81e1007e05c20bec075154a09b45578513154e152c35f858900ea09b45578aa50a262aa430b8aa7034a152c4428535079e18ac38e844313822a8c151847101520f1c031869302fa116a0b8c17105351afe55582970bc118ae197833109ed17860d58aab0c561afc2f08aa3045e08b41d189c10de90ef64d0830107791bce11582290de51c46113848e831708a40c5407d8ca21ff403e46178b3211422bcc88509f911665548aa10ca226b42c887fd0cfe) (q (ReplayFast.packedGroup 6 0x15408e414b8b32120a0a4c44107f904ee28d82b50ad104ae289820a822f149c2998abc821b23e4164410b91f2178a083c99f0439041601c81e71549040e3af856c817b0bd421f83d2813b0ad4227407d9546162405482a300ce04c4016816880db2a8434689ad00da228c34c8aa880db2a8410788790d1a26b408180bd155216c434c865102721ff41b98aa50c0622642898105150229f41cc810b06e21d6c387851d0886089c24a807d033204f42268aa700da06ac0ef85030a7e07ac0f4809c820b2aa43fe820f10f21a34264841502921a7c0828399020d042e5548919122e04142c88494820f042c24a40bd954202f453e8149155102f62508aa1041e02f4554865102721d141b240bd8206128405e8aa1020e1944554410795421a3410782fb0ff20c241638ab310f226b434582dd056e2264095813b0252041c1bb8227021a045c24a410d844e2acc0838513021a1d1c22a87311551043608f83711192231455381ab041604340a543778e1e1b8c554811f0b321e5439887b286cb2aa43fe83990df9041e3468a810b52187c34f810708cd057e065811e820723d447c8aa1041e1a34557884b020629f4343815f085e299455443099542193438482b6817b2a8455285ff0179057e55789d51542057c09c8aa882bf047c1ff41138b1e16142374103955e2a8443c84c90206156c09c8aa8820723d45578aa1041e1a3447c842d0d0e105442588f710f2057c089842f14b2249417d82b7032604a408081030fe9083e3468a7f137e19d2089c7f9100a23d4557884b06ee15fc17d40bd90f22a843468aa51006083c2b78aa1135a03c40898395058e02f442188c082c72a942b7843482bf212c55089ad02be0df41cf8a5f0d0e058c184836514fe264205ec49901e202f22d0c32b0c8510b64d68a5f146a201421645818a5a140a2bfca59085d11ae39b833e82a32ab4550868d13421ff432881510809080623588be82e72a940b98201043115f6114822b082515a60d586188aaf19fc32689ad0dde151e2ff88030d8114f616382c8883303f4077841886a7110c1a982ea846308c46758197036a33146618b0519d908565538aa5035a1d8a026caa1009a0852292c7950bc10c261848aae80a30144559436386c20d8a210c78115490d6e2108aae84ef09dc1ad443988722a92290c78f154d1436193878880bb243402e445988b22aaa0f3c31903cd0ae615c8ab289ff1c3455744ef8baa2aba19cc3391565055e0ab8aac80ef01dc55944d78afe2ab203ac0d500e9116e3ac8aac8833106455140539502116a00ec9110a79006600e801900a510263a18aa2880f0cc41978409080e1512267cab10b1a0da2231c4631559054605b8150898313ec580850483b3076455244b595561fec2c8846483f70d64305833e809f07ec014804e892f196427d4489955615bc3664031806e00c411f448183562a92238c0610e0111b655287350c7111ae59f88ba805307ec01481c884a30ac4128867288d31a6c4e080e883eb2bf40fa445394722a940d9841c85831ff423482c10bf6192c1aa42c585e60b120dcc1b90539113e288854a887b2acc1c1846c88772214201443389122aa220ec51509f91036221843713210ffe3b38aa887972a844d285bc82870bdc43083ca826b2a8c0a1843102690d6e1ad823887eb110c4dd83cc837b2abc16781bc87e70ac4551869302ca016408e43d1954e14fc0b4818303f10f1629a83190c610f0e29a872480af2a9c0d5853500ad0ebe296863087532acc2d78450806721e4267402d806600b41e6438187b62a9c66c8ce10c010dce550865113420b021b1c1670c4615b21afc651135a24e21adc23b07b633842f687b883bb0774552435995620bcc337432985e61cba0f0cec7075e078206fc1ab0a26037a174caa703f61b0c29f42e78a5a0fe214ac1ab0a4e143427f426b9bd21a741ff42379a4a0f0a10cc7b71549085e71d84b484272a8c628862704c1083e55089ad06c5082e296850282fb37540be41e1865218b41858a8104b9062637385850905050655689170ad1014e6758ced154e085c107404380a6010c11f413383020fca097c3cd0886239202bc20500ae0b42052c861138e239201ccab300722aa41938783043222144cf80a5092e1692090c6b1155d029601c832715521e0c3fd83250656086448c8915122e15bc2d285450d3616a430f86cd01121eaa038ca39043900e601c8ab280df2a844d685ff08d5017643c84d6808f063411b4039843200e40238aa115521e5402e8039044e169c3a9405d93421a342d585f30e8a21f434f40478b4a00e410c804712320e0c55487950f2e267c1b0849680a32ac41d2858708fa1242023c03904322aa43fd87950f2e16442d385a906c21d243af869b07ea2aa43ca87970f56169c2c84039843214d4037821903c200e448c804702b2084a023c051008e014401c8aa90ff607841058aa300be086429a877b00ba082c21f8aa280bb04bc099812100ba0dca037caa110061a34037875f0eba1e1408f85a705cd01be1c0846480bb02ac24e899f00be14d42f783c106b20d6c381883b0d5e13040bc829a80a300e40df81b9053500e655487fb03c2082c551821900720564063869704d500e655487fb03c2082c551805f0312107410c805d0a6a0a5401c829515521fec105805d0336) (ReplayFast.packedGroup 6 0x18d468d423b84760a2a1edc23b07b5048e091828a85830b04550446b947216aa0b8c1c102e1091e1238ab28743162426e41859562010c0c2439b964e11aa0a8c1511551039607283a08703123455443058a220c12156c39b15590a861568ab282930a840a4435394c21ad20f5c08903d50b961e782e48037006c5534095879e0d4a048c09101290d2e43c899f023e0d2a0d1cd4b04760f6c0cb838109da1cac3d28561034516ae3a08355109615a653289f486db2a943fd836c8ac333645538aa318a2189c3b043bf886e0efa1abc4c306ad14e63d2872a86af0d5c395453182460f6a0d1cd1f1a360f6206ac18d0345006612b80190e3e0352291c29b0c4113b60058d1f098506765518c510c4e0672240c039090100f655180c9086e16240548583007a009a26acde91be20c4223bc71b15490bee17d8abf148223ba0d9c5130366141a08ccaa9154a1fec39d8495023211da182c5150a26195418240098a66002219ec50b067913361c184ec87a3221418f899480532a9c14b8225037600a20facaa70a7206341e882a300be07d225ecaa70546177a1cdca6507350dc64de8370885710ac5aa841687f3144c0d583f887ef0f5c6f48dd501ce37d470584db1c7609ac6ee8df10f460fdc54085b31555051e4e98531028e1792078caa10bfe03c204fcab30706169c241402d9546027c01686e8892f2a9c10381ab03f111ee554847908521ffc1cc43a387461a3413444498b52125a21dc017001e15621e8caa700be14e42d5439f908a00144ba8aac862b06ac2c0402393820c5200fc31f0b4e141a00dc1ab0046007c00d852d07a10dfe550868d0d31097655787390ac1058e552808b010a28e42fb816280532a9c558852d0051019612e85b300c9025604a863c83c31ae40f0436f955a0dbc01f42a7854e00221b7c66306fd0d5e32b87a48237046c1cf42ef8b4e16bc4c942e580c20d5c17542478a86091a11ac31f087508ce22189c10ef907f629682f30979056e2cc86e28023005c00882a480d32abc36a84c102b60f8a014caa715620e9416a80690051072604b83948353133426a85171be902960528c4f02461af43cf8522814b029462881230d7a1e7c29140a5814a30ec11d86bd0f3e148a092c16505360bba052c2e5039615a43a58257044a352c11c8aab0cfe2aa43fe8d11024a2ac45528aa703961e7c15185691a3208ec1198c39035602941128aa70356344468c82a300be14d40e440a5814a06a402c888503fa081406a86f10c1a270416480bb09322ab2052c5430e2a27045528125156208945548aa70356072c2b48aab0cfe08d4030805502d20354052888511f20b22052c0a50b7908d64e08aa5044a2aa455381ab1a9608e468881cb1a3208cc2b482a3155619fc3fe81c903fa0f3c102853f01aa1bc430680a5110a23a405d823485cb072c29141e98a6a07a211ac499155902961e78b09024a2ac40358879014901ae172872700d6126a092caa5024a06ac553412d847608d2092caa9024a04b411d8c3b044a2aac0918c510cfe27042de852d154d049609681250246314411d8c3b044a2aac3fe857d138222142c38227134a160c1b78403041e2a0453e86e7029611241cc847b0ca22ab2224c8e900c21482174c51b0b0104b635e879f0a4504962f0822515562aa4114822b0b0e0f3c55281230476314461d8aa7039616ac0c682a3089204941e780590b5504962b4805f025a049469b8d390bb6095c32f87c105d2271c2ea85d08bc31af43cf85228bab221429e45d38fee0fea2e8c4fb0b5e169c2e4c68d137619d22dec4fb0b5e169c33a45ab954e063433d458f955a047c32945699a4a08946888d4b0d7d07260e48d4b047208ce69282330ad115fe08f871c8adb1e941128d4a8ad334dc36b442f885e2aba291c7b9047208946a542ad8b4e0ab226ec3830a4510463b48aa087c7104455742839566169c26e421b954a0f8c141821a8ab32acc2d38543055913ce6988d4487d737a41eb83ea879b2a84556861d0b6200fa01bc885067d00be017803707991286557814106b512664d082678ca21b020a9c15304ce087a0a9cab307062ab40a9871c885b29f421643198a6a0c6439e421d843a2aca1a1cab3043a24641a1415f955a2aa4550815f02a1076609e81d8848b123c55689190e3904361568ab2809f18340864029831a00a41228723005e013a1a1c50d06850ffe1ff8aa4889301841e781c8885f10bc5ad8448888f26445ba898e87bb145422340d58e960f7435d407580ea102c06a407580ea2ab2237c3cf0a0511b6552856f08ab28e43a0863884c72a8c02a875080eb01d406a888504ce098c0ac899f0716263a03ac0d5110a099c13187e30dc62aa42cc8aad133e01d41338263071501d603a8150889b144430c444b954a1d7423640d581aa2ab217ec87905f9035613380d50c2a2a943c18aa887ff17fc21a43fd8dee2aa2165c2cb0e4d0356133826301aa031c551875b1232123c2c48ab287a72aa43fd8432872b02140448575137623921bec4c10ba613ea1bbc5e715610db63a0816286cb061c3384185830a112a0f0ceb909e60782184caa7037e016429042b7823e1e8210ec5850ab101be55085b1101219445a6806e80e317dc03841eb810a0d8408141e9882613ea0c1c227048d013e027818302d1079e28a836c83bf))))) (q (q (q (ReplayFast.packedGroup 6 0xeea0e4c321037e11320e3c919091d070619e8aac8373169c4c641498b1605220dbc1c1154d06be2d380ea803f146c00f41779c7601e209fc3bd09b604de28b8df082630d8423a816682072acc2c4843c81ab2ac42c680d5154d03fe373821c81df2a9451c83fe81d714dc19f40d7954604fc0ef40d184761b7c66c812c819f344411c8d250f21033614381d8817b10e42c9816b06aa1dfa055c5ed0526048a04dc27f06ba18ea04cca390bb9005e29f83df07ca081a00ac0111551004e554801182822acc00883870206004c2ad816f156602ac0218aa68023026455985870022089431040119556274c4ea86af13fa280455980170ab605bc00a80130aea07240088103015602f41ca809b154d02f600b816f03920ca42218aa70136239204cc55b0026040c0558098813714b43bb818d0546018411387010a420db41ea401180222ab204cc16f1566010c55340119566004418e83210026040c0558043154d01fe0fc839f07d214fa021c5430eed00ae29681b88023221400a80d1020628044fe802b01a2267c4428013020602ac55989d513a6161400884f50b5216742d785a309f22aac35787a1056e0cd42f7840d03aa0fd41e38aa5095e0bcc021816f0a862aca021c2e100fe0e7a015c90d13761c5c47280cf0136156a008cab30b0a00443738aa913aa0754552814b023e040c425899f002628044fe8b77154e03bc18a80ff0a2a144c27740119566212c068899f002a040c50089fd0056156c0b78071154a010c07580bd0022040c0688ab30056156c0b7899f00e22a9400980ab1552194c55086b3045208ac55584230cbd004610e82a500220e240d780cd02ee041c04c802301ae06bc289837b095a140a06bc1f308ba13bc11140cd81a2145409b8502817b29945544043933e16dc554402b82822aa200ac0cd002a004c08180ab15662a9c17a843f0b0e14ac02f85a10eee0a8c37a82290afa010c098829b068a00ac05e40cd819a2acc4ea80d10026274c2d48aab0d5e16bc1b082db133e2ab2066c1411551005600a810300261b4c2958ab313aa274c06685af09820df45528aa706c618ac2d08661084d03360668aab0206004c36986d90d9e034420080d70ab607ac0fa8aa4802b0334555801302061b640558ab30b0a10fc17a8aad0a1a1b9c48683c680272a8c06889c10206004c2ad80d7019a2aac38e8aac80272a8c55980130b5e03444e989d50c46270443f80e91559004e55189c1154600544fe89d51402021400b8ab3019a2aac009816f154e182c2a183431559005655181b7002a05bc559829b0a89021604285750e3106de4fe80cd1556280427d816f02ca02144e98aa910fe09c426083250e3103365598b770b5206dc55985a90206033406b82250dc6166429441b78ab605bc27d821f156616142d48389070e0a6c55681c70cb20f2424885030a2a122c42584a7036e2a9a068c0d106620cbc2ac40ef8c9e03bc4cf82ac82ef0b1c3a6817684e32a9451c833282ef0b1c21285ca81a32acc06885a70aee2a9a068c27102ee12a4552810308b603340688ab30b4e0e0c2244271888e2aaa0bbcaa515660e0c55985a70cee1414081845b019a03440bb8585013e1124554859909162aac3a0854904e1116e55985a708b614b4553445b8982116a2a4c66307c5116e22d8aab15522a943a0855b0ff6058a27dc52d154d116e55985a70b2a2a9a224c483155216643a086aa83ef199c40181f6888f2acc11282a086db0db42d786d4884f0a6c33c42db931e111c3738678841b12c432b410393aa040c551820d13a6188c5568ab30b4e16a455585af0f321274554420d82062a8c16d8ab313aa274c3118aad0b0a11240818aa3155a274c4ea84270c462704442820d0dce267c4ca420d910a2acc500810315462ab44e989d50c4627044fe821d044e2aa4106855b0c1e15f447244498982141427d8aa50a2a112410e8483044e2aa42cc848b041a1d042ad83e302de198c2a4854488930e1c1c4860b154d109e55682db15662aa453284270a0a13ec55381bf0e6e1144123848b00d2198c2a4442786620cbc55985a70a860432081c1030ab6050455442718f1a1122081cab302062aac16d8b77110608940b78ab30b0a2aac2d4848f0dc60a943738aad0b32070c281829d04e21454245810708b614a42fa84270bf22a82238c12d0f210a9e22082a688a7047c20a41038206166c55343e19566004410e829d0712182a1cfcaa703f2125c1ef83e10a7d03fe16388bd0be2025c0b588eb073e1ada079c0f301fe118219ac5a70b5e03a2199c5f706d90b7e425899f117d075642581d482072acc5548aa70546063418482290456274c4ea86af05b628044fe887902062aa40a041038ab6040c552870103ea01844728395088602a432f41c9812e0724472844305360ca2081ca39020617dc238836c85b714b45534137956604dc55689190a56114c4ee8a3904da0b6c16f8335066605bc2ad8141155116ae2ff89a51171035606a8ab089771bb4379838b0469048e09186df19b2020a1c9caad109629941c9865286af12ec1ab4539801612c426186570a711586706876a89b7383426d44ed9c161daa0d4c69d0351039e07381a889bb350c37f42399a8608e2118c2311a3d065e0cb8d1c8963065c68f400b832e002a255c6350955123631a84b08517) (ReplayFast.packedGroup 6 0x2b64d685ff0aae0e442ec8843060a15e2047c03507062ab455880070ffa018455181cf0502036c2d88aa50b2206ac0f9808f0b8900d65568651000e1ff401a860f16860d442bf87950b12087c0a584290202105a01ac0ef155a3be412d88791cbe3b3c1eb89ad0ca23ac455880070ffa01845518c510df216941518531088610346f4800b132a245c48a80ad155e3a7c090837508da331410486b319b2072c6a5808309621e4c26183d90f4a09f426c80f70fbe00d407d40f7954603bc55689ad10f2018437c8443132a245c48a87fd000e194415180ad155e11b407b80cb0afd03ee05983f6815b21e416d858900c205840a58591082e10a405681010afd03be5568879041e26b405886511d622ac43fe8c39027216c42cf840507b62a94662800b0412034425884c3042a190417e8b430d9229f42bf8c4f049a1e5414583d901de09f407d8aaf0f7a097210acaad135a10142d881391872096c2c48879041e397c1eb80b10ca23ac455880070ffa0a4c10a82270f7e0abc0e3865c842b2a8c15183db0016331406884b109862a940d582091df23b3c03085bb034a37a468881531a32195c6ea84cb09b205846a58467082e1e9453e831319b2088409683b5069a1d94067821504d6032c75042938272083c3fe8aaf085a1ef42c7825d955e275412e416180ea087c0b082da85030efc551426595021ff430f8467015a1e543cb83610d3d08ee2d38ab284630d3406741cf954610dc0e74025836e06ac01242059d622ac41c284c70cd907ce0d285370c25063e030818f0c89076e1e7853511dd073e55182a30bd502ce69280b2830f0a2c149879282c3110c4e085ea82a7113c04e831d06420e242a240358d1a26840d38aaf0a9a00d4113874502c205bc0c384a2806b1a344d081a7155e299432880070ffa05c42158153052e089413a82810822025c0e7868d0ca21ff45328007085608940b8829704ea0a04208860306e616240308885006a076c38286210d8a0a6c1b58aa283b714942ba41cf932a149408f41a7889e21e418e832105b615120bcc59307b9058611387450c1e19c455140ef8f2603ba003c0070f9a1f3c3cb8795044e2ab40b082a082eb0c9c2d385b882c3018420a8799134215d408f8aa31322025c054826507dd00666968018824f049c16040f9924203e20a2caaf10961cca093c129024d03be6928d2d01de137200cc70b0032033a098c60f055102ce3c9823a815f02cc0578444824f285450b83790a760d4a047c0ad155e26b4058884b14ca08841da8765042a0234047817906b614dc20e40ef9a221e42063c0cf00321c2a003c879000e2ab2012c0ef1549001e4d08651000e2a9434680250d8e151a012cab315461a344d080b1000e2a940e987fd00c216c42ff8265023a03240128a810faa031c3468aa50b622a8c0e985ff04ca047406180c5134219442a387fd024d031e0778aae804b1ff432885ff018e1a3417a802508b103be3a080ee824f0dac14d809d0c2e0582012c75d0d3d001e43c868d155a2684058865119b2074c0308145150229fc53e87db1a9606ac00386dd102a1b1c36d86d1189e07cc2a387050a62025c30181cb05ae14e4118865715623ac43d280fb155e2994425855b09fe024c0128aaf0196047a012c35f07f6032c098816a800f05140d58ab315022ab44d086510d1a2a8c00386e705b60e1c2db8aaf004a184a003c145000e0184221897f15021be430b815081f72acc2c4868d13420b6c0d58ef91d9e19443fe84bb0a26184c2dd848f0c2e37542038de9014a0f5c0ba866501ce397c335857f1bba08141de8e3b019637c41d581ce804b2acc1b580250a86128a003caa3028a29fc540868d155a268405881d30ffa018407d8145150206ac28985030a4e14cc5518a7f0d1a2ab44d080b10ffa018400381ab0d1a184c4d086510ffa05bc2fa84990c2e069c0b040078442001c1db8431103a0b72003c68d134202c411083b7103a2acc53f849f0752001c38340fb955e03dc11080fb14ca29fc34689a1016219443fe8221023e0edc39c881d0f66049c24f40fb876e265440e843705b903de557884b14ca2a8c0d586510ffa17d409c84e704ca160408e8ab101f603dc09081db027a10a20b0c7a701f10516556865105ea051434681610db61ca407484071566047c2d3861301962aba0b0cab30d1a2ab44d080b10ca20bd411083b7103a2a8c20687fd00c20c940b085a7028a144c20384fc82c3058455780cb023d05864cc816105b90c963468aad134202c432882f504420edc40e8aa3081a1ff4030899102c20b7217ac7fd015a17d4063845885bb127c37c812906e50b6e373899507062aca132c9a10d1a1ff4132837e816302c405781f2804b110c36d8aa301520092152cab30b0a120a0d6c2b50ea9069e18e8544828b06b40d38458818f269434681d300c20b7436086c715460514063811c83ef275419b419f8c920452066caa914ca06640cf80cd08f1022e044808b03ed099e0df8aa684cb051424c423b9a5a033a0f0ce4509c6395c275828f03c1080e13281e083833a8455781c10a16055472c8ea5040505ce552851302e5088e22189c113761a9403341f988861be20fac535098107ce3fe8266837316bc0dc41eb954610dc3d741df954e0c24021400f801e150c0b640f181e20d3a0ecc4b30032)) (q (ReplayFast.packedGroup 6 0x38ec0eb84071cbd015e0938aa0807700ec01c8aac80772acc55281ab0a6a2a8434687fd134a015c0488aaf00760f2c2b1835500bf2abc5508aad0ca6194412e819280772a8c02f843f054600ec03e86e70ca502462c481ab0a6a05d428983c30b760694196832b082616bc2d1859d0536264405384430d520f1c048801706920b42050ce3b024900be050802f048104962978e4509da04dc2b04115835200d418781e0820b3acc55884d107ae1e8a07dc0e90d4615fa07ccd371a7201dc3e0834081ef016438e40eb9d4233140da8123041a1e9429c8e25155a349455282091bd238ec04180b3035200d41878e4501da139405a84eb077605342a08d1101d50166221823300b2197a077ceb11c7638bc2978e41051e1ae425285c702aa3b047618e53144a137c00140ed9c76391427284eb1c4a095455640eb81063a845578de91c761e4425980b51c5e14bc72081c1051e1ae426283d71d4a07c46338c65029a05543898604806b37a43538034819f050c09740c7954603240f540c1834a0a6a05acddf1be20c4204cc23702f90246050879d024a08ac12040779a72024469b403587ae01ea012cab3002b009400a84811559009603b8015045208ac0f4401580ee0094113860d0c1e0054558803503562a940588aac806b018403b80250c1a183c5a18cd9002a2ab45588c3b07b634440cb82251a96338402683570cae15b46f4822904562a841eb84d9006a089c04e82b5016900d66ea86651bd237541138ab101620f5c55283bd109629941ba8eb11d9e00d41eb8a65156208ac76782270a2607cc2818e5f04b615fc38e85270a6638ec39c89d512323be4228856b1c4a01ec72284e9017a1fec2c9846a806b030404c8583006a10742a183e300021ce40b3865b093903064258a6506aa09742bf858305f2107427788790ab9026672f825b1df20262058ca650ff61d041e98593016102f60528173043637740f240b594ca1d542a58aa50ff61d041e9855b02f1005603b822b1612063429680bd036e06ac3058aa50ff60ddc00a8a39016a2ab205ec077004a2d0c307860d045208ac19f83970b0206bc28a80bd011a2ab205ec515110a2c24113848708fe02bc55640b5954a1d0453280b9044e02f2046c57f0e3a1534046818909160512057ca650afe11a44cf82df109615ec39c8a7f0c2211ea04cce9f02420294191404d8eea0342012caa10b4a2ab404c8ab11bd201dc6288c3b15420f6c0ce80ab0962344432b856d044e08940268025154a352c55186271a32330c25580c70d4e0d5c0d487410ff608a4115806114ca0f4c2a685930ade3364692848d03b2377c26a813f1be2158477c80b5019e2a943a087fb14ca164c04e82b50a96145406080af08721bea067c99f1472108401940b59d9e38ec1408e451cbe13a4297828f05220a14252809d01ed0266556802514ca01dc1158aa30546018416b860b031a2a943a08b0906b207f400a8a1d013100960128aac809b30ec5508cd9042500965508077045608a40d68879035629940128ab10a9a267c42580b5009a243412d838d03e60d54076404d804a2ac41ba8eb118760f6c6288aa1033a02ac2588077044a352c68883570cae15b4551822b045206b46ea80e70356082468c82a31d9e089c03082810df2397c221843108821c7448c8ef919b2084c1a680cf07ee3a7c289839d08a2124c2b582070432063c0fb81d4804b06ac03b8aa3054608a41158061031a0c5407580ef10f2267c0e8804d004902d605a86e481ef05540be8176809b212c53281ab0b02023c07b85130e720f8a012c84b133e21e455281ab15620e5c2c0808f009a009207bc84b03560e5c2c0808f009a22fc465857e81eb12c432b856c81e719243d440ef8a5a06ac0ff407780c22ab403b860d15420a0437c84430e3a0e2a03bcaad14ca01dc558854d028203d45568aa100c206ac07786130716101c38e875b03f103be556807715622a8403080ef01ee21e42a6884b14ca1d6c3078469023e12843a28a7d14fe1ce412e8a2f06aa193c07984610ba61eca07bc6f908861c741c540f5954a09c42ad846b0716165a077c5890706123a076c06104b60974098828081a712044258a6503ce13bc240899f10960e2c082887903ce03d2058c55b08d501de2c380771542018455681c70e3a110c5a186f8815b24341b8408f8a2a1602026c097133e0922002c2c70009007e0d5801e806b0cc406940258b7e22dc11086090099008e346800d80460034003858507061c442a9833f065e0cc42a24023955a003434689a1004a089c0c6838b0ce2008c5514025801a2ab43468651000e1ff40128171067e16044428515006a2abc090884b002a29942168aa5085e139c10083e3142e1ce434f8a7f059900d634685150ffa268405886510a26053c55283ad0b56151c46580f9132900962a98396801b1a345568007001a09ec11d8264801b2acc55689ad01622ac40038035011e183c0068aaf004a15343a2402595622ab44d680b1011e001c01a800d02422a94557860f00c203bc3fe802514ca19440868583019606640698559000202b40b380ed093903be0038ab1155a023c4d680b1006a00340908aa50ffa2abc0128a650ca2157c056c72d021a160c08a841d10f20aaa006c3830ca21ff42a886170b2204542a980ad154a07cc06f800d09ed) (ReplayFast.packedGroup 6 0x14cc28c82df09de1e6c1f1855d073204f40bd864f03320a1c3fe87c503c6009420f8017019d020e1eb8de91a96375400584b1098609cc26c8ecf1df2349410687a504d6344435f407980da00640188ab1007a2a94557854d133e270434d88791332245c07484071566212c53281ab0a96107417c830d09de0f8c1ad855d0e72021404b864f07421064156406d807a00c455880638a6a2abc4258a65156601a42be80d2807b006401f8ab280632ab45528ab300320694018803f02a500c655985891a4a2a940d5800702e6144c00c8ab1198a06d40058d4b1c76375401e8de907ae00fc2bc846f1a2238940cb84c304e6136418780311566006401f8aa503561d4c2c186128063397c3ad846913823b3c28186e7038e0ea408585270a6602942b580f9043613cc27087a5006200d4722403f8b5e169c43c8468807b2acc552899f00321a6c048403195662a940d58ef9091e02dc241401980322ab2016c023004900660038aa3156616241b58aa5005a006402081ad053608ac24740199d9e2ac40188aaf06ea3a7c00385a51a9633140da8c51024608343d285390032397c7588aa504123be46ea80e707ee02cc66c8082805b3b3c0188aaf1d3e001c2d28d4b198a2a8c559858906d6006455282091df216bc01e8041053600b201ecab106ea06d46288123041a1e9429c8e5f1d62375407383f701663364041402d9a22001c2d28ab106ea37a46a58cc5036a3144091820d0f4a14e46928e5f1546189c7588aa504120f5c26c802d0d1a30ec12f8cd9016608dc353803c805b21e466281231a2234646968de901520a8c72f8007154a08246a580e90466088c02a85410e161a9c0168ddf09661e4466c80828063001c2d28de91a9633140da8c51024608343d28ab315460dac29c80191cbe2a940d58ef91c76144c0b98ecf007e001c55985af00c6344455281ab0a26012c0ee859d0b463b3c0b985a51bd2352c66281b518a2048c10687a5154602a415185391a4a006472f86271d622ac41048ef91c760f5c01884d902b21a3406b81351876097c1f380b30d4e0ef42708cd9046e377c05a80a1051e0a4404d815500f207c412c82f10a82081c08b84d300d900fe01f85031c4a375403185270a660f5c0738665077a01ec72284e5014e031406084a3016e0ea2053c5a515460a8c55985891cbe3be471d80d707ce395c1478291094a05547298e411c5e0fac6ee80a5014e1baa05bc56b0179029e221824480db0d9c0c840639d9e2a940d5800702e62acc2d28de91a9633140da8c51024608343d28aa3054614e469280191cbe189c7588ab104123be471d8dd507ae039c33283bd0062056434680d71876097c1f380b309c237741f580a1051e0a4404d815500f205f466c83ba806321e44cf8aa301520a8c2c4836b01d217bc206823304460fd41e3802700aa1a4c0b48063006207bc392403d9bbe00b61eb83eb1c760ef427680a11c8a0a3c272820280433444118401995462a9455980070706169c06484370b12102415180a900121334033803d030215cc14a823f08360942006c3db19c201341308187003100262c58008800f001c3c18aac800f352c0038021155e3a7c0168a81081e0f5c61c83db0016331406884b109862ac45598aa503560ba46ea82731bd2136455089a5011e1a3443c80bf067e3b3c77c8eb300da001c559800d156101b6551856306a218dc10e80a501ea09ac2038e5e801b0d64006402d800e2ac45508ab310f21b8403682270b22166c2d3802c80db00845578aad027229940af4021954a06ac0038ab100da001c5588aa11566161443c8021044e0a0c2cd802c80432a84556813900423a84065858e8043001c5588c39198a03441ed84b115662a8455280d50cae002c2618d4b0f4a09f443c8ef90a2626940d5802115460b9c181406d950204aa016c3031545008655087fd0d1a194405b837308ce074c66c86e1000e2ac42c283690a5a0b8c1838aa5035608246628eb31872352c71d83b1081a1b2c1f681691c4a3144010802d0e4209dc179806d0b4e102c06d81b280db397c0364007800e2aca036cecf0229001e003806c81170e04045874480db1e0c556405f8b5e113c18e832102a6069c2a183650d21015e48a8488807f06940a9403b805e05a2006c0a903bd001e61c8cd9198a04b455281ab07b63384026803b15421a343fe8d4b134a21e455683730ca20dfc05b805f0a26001c2d786130a06003402b8dd5114e0cec164897f007d015e5528aa10ffa1a345568373134a194405b805f0a2606ac1058eb114fa29fc1898ecf1df237a461c83db096208243c983d90016130c3d2827d07ae1364712830f10f2199405984071bba397c036821705923a844bf8652800f00ec55086e1134a1ff43468aad06fe04e41b988791872352c77c8007116622b476785511cbe0c0c10789910d3e1e5422c8467021204040e980a700ae15a2053c44318a22a8c5568589044603ac05484951d62098c0534007954a2a843708aad0ca204e443c81ab0d1a1ff407e803b15421b8434687fd0ca204e41b988790b4e0cd43478303041e01b434f8443136e2a8c3ca845908ce040400381290b1202a421483c712421e1c17b820102ba23aa07ec59108b2184c30b84070852040434f405f95422ab432889a5155e017c15680fd06a9029e129863e80fb))) (q (q (ReplayFast.packedGroup 6 0x28e442584870b2615ec00440198c160e5a001cab30392000c015829a802f1fec2d785a708d2221444088830d361d1423284890cfa192428883b3155d00361c189190eb5000e19c82b90006091a003cab3000216142968aa3001a0a9c00380a90546004c0c68211008e0dac1158031054a005c0c68211154602a4151836b006215ac1848aa301520a8c023822b06d616140c6823f0a5a010c32f82f303fa10c424d84bf00e6016c25e401782420d640c286c307e5003655985a70b3a168c2d78aa301520a8c0098001031a161429687fb000e21e4023836b047e089c115869700b215fc19a873502b2125406b8135049e094c17681cd0de900264cf803280070ad41624001955a004c0008121156100060018001155a003455980130d3600244cf805e801b2acc001800115460dac0a940019566000401f8aac80032acc2d38007000616bc43c858915460a8c0548041155a00041138795026603ec1b5844304660a6c033801880032acc2d38aad133e001c00180130b5e21e45588697001a000451c884b002e02c2000caa300820dac14d80a9054616bc2c485a70a221fec2a7822b0a860ad4000806b059e117c0de82b700920bdc09e875d05621254029811d01ae10240308253012a08fc0f68500801b2acc0038aa300820dac14d80130d2e02a415185890ff60b841218599001a1ea4079849505b20c6c15a816505960004129848902b2035a00cc02f0d29005e2fe88f9118100364cf813d0e6a05b408f82b7000220ec0b280870a39000e0098ab100060484556400380060034558800b80262ab431987fb10f21a6c4cf89c105b6164430b800914fe29f40058a7d14fe2ab44cf88790ff600844c4854b0bd2145428980330e7610e40cf84950ade1e141cc885d03b5002e3ad857f0e6a0ff424a89230732175a004c99f0d3621e44e082db0c6612d43ae834a80072ac4009801b000e3144298800d002e000c0558cd919c1000e0098ab1001a001c556899f0b4a21e400c8ea11c7638941eb8de91a9637546288531001634440cb84c304e6136418786570f4a199403d8e4509ca346477c8ecf0012397c27580ef07d6000c6ee401b82422ab200bcaa301520a8c5598589044e1644150824506d60a6c312823280073494696870b1a6e34e403b874b04ae1f04001820480132acc55180a9054616241c18021013e10dc1ce854b0ad600242848110801b2acc2d785a710f200342348aac801b2ac40098017001a2ab200bc1211559003655180a905462acc2d388790b5e1624003800d044e1e5409980fb06d6110c119862500aa0a6c111803a801b006c1eb8dd51bd2352c6288531000e004c55985af0b4e21e434b801718760674026820d0f4a1994712807b034613641de8d2515623b3c4cf8aa30c4e397c7588ef900323a8407683eb1bba3364006401b802600e45564019947216fc03880b0802f1a3426480570829004e556802715662a940d580170026146c296801f0032006a013caa50356005c009852d053a005c0098aa315662a942968007008202a4151818d0b0a168c2ce859b008618fc2aa832903fa10c4040849680370ebc442846880332a042c04013955a006c016869b00322a94559801710f206ac0138aaf011e161416f8107133e02ec2c0801300322a9400b802700c6103a009c9c105fa091416d83a9044e00dc4e08013011a11cc04489fb13f2021201bc359090e150c0b780ae805b2acc00b8aa5035600641c1843b057206ba013c1ab0255008655985830ea5006e5568007154a005c5518ab30356006400d8aaf011e3a7c2d28cc518a2048c01b80a90546352c4cf884b05be16fc47d88f30d76011425c83ed1d9e0cfc6888d1900423acc009802d085e0dac2cd89fb13f208ac02c82ea80430f5c66281b5096237a46ea800b1df2389403e401b954a06ac0954019955a006455985a71cbe16742d185af1baa005c66281b500162a9477c80071a9600846f483d7007e2a8c6288627024612c4261827309b2009c3468c3b04be0a2c1ec87a50cca0ef47128ecf0036377455282091a2208c200dce9f1c760f5c03d8e4509ca13ac6f48aaf109629941f58df1014238bc082828f1c82004435c8093003605fc31d4027815221e40c685850a5a06ac2f780e9044601fc1fa4021807e169200ccaad00320f5c6f48aa50356005c559818b000e05cc2d38e5f0b5e375466281b50016082477c8d4b1c7600fc5518c510c4e0a8c05481230962130c13984d9004e056434680d71876097c1f3828b07b21e9433283bd09c200846888ddd07d6028414782911c4a38bc7208e5302aa09fc767851f051a336404c84b680630e2437380f6804f2a8c4cf88790b0a17bc074840d00b2030c01340199566001c2d2803f1559005e5568031155e00645588aa51566001c00b851b007a01a4016806d155e15344e0869b154a012c532884b133e21e438e82fd0592245c53f8a7d114a23e445388f3028a0e64277816b0342193c3ef80cc80db2a940348017063e1d52034c019007e2aca01ec017154a0f12016c0230049005e01e803115620064003806d00f2005c0368879003227040188aaf15622acc01e83751d3e3ac466281b5080e397c0e5802d059223e447986bb0105005e53e8a7f133e21e434d89c105b62acc2c48aaf1096299455281ab00d216442a5841d05f2) (ReplayFast.packedGroup 6 0x1c55783751d3e2aac2d481bb062e08945528e3b00122a845568e25134200d400c801f110a0c7c18e80211cbe005407f8aa3189e3ac4320800f002e002c002401f95522a9c0008aab0b522a945508aad0ca206ec4d08aaf14ca0894004851b003d008e1128009154a146c0dd85a91542069443c8aad13421944157838b003e0c740724015955608941b5801480430394201836b1545007e283838b06dd00465548aa110122ab400889a10ca2022a00ec77306dd003e6928aa5198a08241dd400d955608bc06c8268801737a4006400780162a8c5598aa1155a00745558aa9000e16bc2d383f100022a9a003cab10012007c5598aa9003a2aac0078006803f2a845568ab3003e169c4d0800b154616bc00e8aab074e032c229401f95622acc0048aa70a5a0e5c1ac83e1037e150a00ecab30051005e147829109e20074032874f002e3b1c3b8401d9d9e007a00cc30f0045004e346801880232ab453289150ead002e5598ab100162aac112859b154d002e554800b00022a9a007c22b04520ad455786f304ce150c14d82c4800f2a84556800715622acc2c3800907160abc456861a80172aa45588ab3154e004c556800915421ff432880110452003c09d82b5089e2a940058aae80232a9c2cd8ab08017089c1d940099542008400e8009150217242d38ab280132a840088aa9003a00845598aa7004a00242c18aad0a9626b428a8513060a2a94225883b001500965508aa900422abc1c94021955200740008aa6803b004455582251565006e5538cd9041211c2008c0111565006655586830d02170a008caa700320044554800104b62ab2008c0110b5e1d4a00ccaa100322a945548aab002216bc55685b10602070c0e284a280332aac00885af15522a840d889a50032144c18085030b120e2c55682af0799006600885af15422aa4557838b0ca5005600d8aaa80232a8400880150b922aa40008aa6802b169c3a9401180222a945558aa9154216a455685b100de1a0c55185cf154d00465508aab0b522a9c00a80e10716004200acaa1002a2aac0d885a90a2615e455689ad1546040c17f401595562aa45508aaf0032269443c82ff1546005455585a9003900565528015101217fc51c819b0b562a9c14f85a9074617bc33a80f10c422324462810f0225007600c88791542269417f8aa315560a6434185ef0b12188200dc0e3053e09ba00ccaab0b5a0e0c10f401588aa2a92008c5cf10f21a12007ca810edd003605a8e2e800b3904010400380062aac11285cc80072acc556800f007e000c5578005154a144c0d5800f00022ab443c801b01be13f41988558800b000400789bd0d362ab44868005150206e42d4888111061d14006400580062abc556800f0072000400e89bd0d36243443c801b133e18cc02e800510c2013c1c184070c2e152c15d851314fe29f43fd890d00221cec3fd895d12b20bec16987b5068e11da008c46310761d1400a400f956600045568003155e009c00089bb155a000c557890d0e3a169c008800f00721fec43083830502101c2c8861700c20b940ab80190f0a0092013caa5001e096a00ac56f004900460008aad04b6000c5578ab10a5a0052007c5a7154603240d581f3032a0fe400880a3071e08ac00785330aca19ca002cab10a5a009c5598ab1065e0cc40158005048d009e013850480572ac42968ab30b060142013cab10a5a2acc1d2839b08fa114200ac2e300290096552843916820462011ce4509c900867228e58803f3be41dc40179df20c2a00acaa30152133c063400f954610dc3744003802e000c2d38ab2800b1cdc1054003956600040078003002a00140d5886105f221e44dd81f511c9003e00280030aee2ac2002c0170b060432001cab3155a00040028147000500160108aa5155a005c0008ab1001e15c41cd800480072a943a087fb02c61d1451c8002800b2a9451c87fb0e8202e4558852d05aa0bdc53283a5109600040c1859308720a2400f86290009003e5328ab10a5a0e942c3818d1472212c442858306620cbc161824b00460af426b800f0c5212142534023857e2ac2010caad154a005c0108551024100860008017155a2a9401c831f137628e43a087fb156214b42b8839305aa10d401282f7114e2254476401f8172164c21c816a802b008c00a401b933e02b200cc9bb10f214f200bc00104b62ab2009c18d0565003634b869b0b6a1222004c25b1559001e55089a106fd00060098001156600342c28007052e087c0c6866f044a0f0411e4007955a001c0048120801b001c5588aad00120482003cab3000e004c000821f001a2ab2003caa300262a9443c80011566087c11286b30dce056c0034013800216a455940098002004c5568ab3043e00340044013800216a455940118a12149c281400b8cce16c2004c001156608942d48075043e0e2c5568589055e21e400381bb052e09d413c86e30ad6159c55180a9026a045c0a4850f0a05001e55081510d1a1f8c33440038866115c0584001955a0004559852d0026001c004801700060e1c1c480188007000c5578a650e8214b43fd83390572060c15a813b092a164c2b886770172046c00881fa8013001c0098ab3000216143fd803f001a060c30b800915660004003803f001a0ae41528ab300021614296800b06b2121c305847d0a05002655781210e82)) (q (ReplayFast.packedGroup 3 0x2684486801313760f44227801d0e7d00165598aa100022aa42d48009155a243455189a1046a2a9c2278393155d00065598aa9154e00040038aab0b5206ec14f800d000a00241b5809c800f2aa45538001155616a40028009000e08bc116809c800f2aa45538001155600142d481bb15422a8c4e0868115422ab44d0800907160f443764005800a2aa400381211559002e55585a903760c5c2c4836b01ba148a002c589154a2a9c5548001155616a4004831915522a9c0008aab0b5206ec18b802319b2344461c8cc501a234942e08d4d154a006c11c8aa9154e00046a68c3907b634440cb8cc501a20d5c32b87a50352) (q (ReplayFast.packedGroup 2 0x14555400b889e2aba003c001155a2a8448689a113760bbc00483d115422ab400089a1121a0024553876d00222a94136873c80072a9c0018ab2800b2acc1128005154e0a7c0dd85a900022ab45508009000e268448683a313760f442278aaf0022002a003c225154e16a45508aa9155a19440008009154a) (ReplayFast.packedGroup 1 0x1552000c55080010d1a00145554001956600044dd8aad121a2a844d082ef00120f44553800b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000004040000000000000000804009000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000004040000000000000000804009000000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000004040000000000000000804009000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 84, 87, 98, 107, 174, 182, 205, 207, 219, 234, 242] 0x404000800a000004040000000000000000804009000000090000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
