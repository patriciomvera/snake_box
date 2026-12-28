import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x144858)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xfa1842e84d) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0xd20c414827) (leaf 0x116a2b)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x10c16f) (leaf 0xc057923a))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1f23dc74879)) (.fork (leaf 0x14227c4e899) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x16fed829e)) (leaf 0x1822fc5c841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x157ea854e)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c28821) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1d239c718c7)) (.fork (leaf 0x1a62cc49883) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1e43b857) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1161fb)) (.fork (leaf 0x15a29442825) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x1ca33462885)) (.fork (leaf 0xde1ac3182b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc58871)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1be36c6989b)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x42004)) (.fork (leaf 0x16a2cc51893) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 47 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x15069928c)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfe1842f84f) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1a23346588d)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c629c528a3) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17aeee2a4)) (leaf 0x20230450841)) (.fork (leaf 0xd219424829) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1f23646a899)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x164ec2298)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1aa2d44a885) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1aa34c49853)) (.fork (leaf 0xf21d434859) (leaf 0x123896))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f47687d)) (.fork (leaf 0x1762b45588b) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x2bd)) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21bc3582f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3105209411821441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x7f07e)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(start h 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x14be9028a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742a81d) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237468861)) (.fork (leaf 0x19a2b44688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b63346588b)) (.fork (leaf 0x1e21c437831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023e45c879)) (.fork (leaf 0x1c23045089d) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21c434867) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22844c895) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x15eeb6294)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc216428821) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x158880)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1c43684d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14621441803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x60040)) (.fork (leaf 0x1722d4598a5) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 44 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 49 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x1546a128e)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x10915f) (leaf 0x1c228430821))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d2394718c5)) (.fork (leaf 0x340580a012223044010) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1e43a855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1816fb2a8)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1b23244c859)) (.fork (leaf 0xfe1ec3783f) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1161b1) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x14e86c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xea1a432863) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae2644b887) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b232462849)) (.fork (leaf 0x1de1fc3886f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1c237c6b85f)) (.fork (leaf 0x18e25c47887) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x2a04c02803)) (.fork (leaf 0x17e2dc59897) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x14968b288)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1f43085d) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c237c688a1)) (.fork (leaf 0x1962ac4788b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc34851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f23d474879)) (.fork (leaf 0x1422744c891) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x172ede2a0)) (leaf 0x2023045f8a1)) (.fork (leaf 0xde19c31847) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1422644b889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee35c69897)) (.fork (leaf 0x102a03) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1da2b45288d) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x14a864)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742c821) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de39c718a7)) (.fork (leaf 0x16a2744a893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x122814))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e29c51887) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15787e)) (leaf 0x1131c5)) (.fork (leaf 0xe21b43584d) (leaf 0x11b806))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e234458871)) (.fork (leaf 0x1422744d895) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x5602c)) (.fork (leaf 0x10f1b3) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 62, 110] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 55 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 62 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x152e9e28e)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x15e27c4780f) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x120810))) (.fork (.fork (leaf 0x105145) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17def42a6)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21a424829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc7386f)) (.fork (leaf 0x17627c4e89b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23846c859)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023fc788c1)) (.fork (leaf 0x1e2304588ad) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x14d8ea)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c619431823) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13225c49817) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x15a2ac4582b) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1d2344648c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1fe3846f8db)) (.fork (leaf 0x11e22443883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x14685c)) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x1560bc15823) (leaf 0x1c236450861)) (.fork (leaf 0x15a27446885) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19a32c4584b)) (.fork (leaf 0x1e21c436851) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844c821) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x152874)) (leaf 0x2023045c841)) (.fork (leaf 0xf21c434865) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c819) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622bc5388f) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x161ebc296)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x380400610b816028020) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xf21dc3a869) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15e2b45582b) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x2b5)) (leaf 0x1ce32463847)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d45a875)) (.fork (leaf 0x1ba2844e895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x1c23746689d)) (.fork (leaf 0x14a23444885) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x6604c)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 85] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(start h 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x156ea6290)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2e851) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c4b893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x121812))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2b452885) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x15587a)) (leaf 0x1ca32462885)) (.fork (leaf 0xda1ac3184b) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x17627c4d81b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023e4788e1)) (.fork (leaf 0x16e2d459833) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x16ced229c)) (leaf 0x1171bf)) (.fork (leaf 0xda19431825) (leaf 0x1c23745089d))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2644b817) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1f43d83b) (leaf 0x124818))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b4558a5) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x12e05c09807) (leaf 0x1d232444849)) (.fork (leaf 0x10616f) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13222442809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x9211404805)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 47 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 53 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 75] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x148689288)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1842e84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xd20c414825) (leaf 0x1c237c6e861)) (.fork (leaf 0x15626c4788b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc36851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1822844f899) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1706d95b0)) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1a433863) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13225c4a889) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x15aeae55a)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1c21842f821) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16a2644a893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xced96242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ca2d452825) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x188f0a2ac)) (leaf 0x19a31442845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023c4688b1)) (.fork (leaf 0x10d19b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x4e01c)) (.fork (leaf 0x1762dc59893) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 54 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 48 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x14785e)) (leaf 0x1f23045c899)) (.fork (leaf 0x1be1fc3085f) (leaf 0x14226410819))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d639471863)) (.fork (leaf 0x13e2444780f) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1538f6)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21c434829) (leaf 0x119882))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c236464899)) (.fork (leaf 0x1fa1f43683d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1e22c4578ad) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x165ec4298)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1c619c32863) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x13225c49887) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1f21e43a859) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1762b45582b) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x63e)) (leaf 0x1d2324638c5)) (.fork (leaf 0xfe1c437867) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746685d)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(finish h)⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14ce9228a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c237450861)) (.fork (leaf 0x15a2744888d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b434831) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1822844c891) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x176ee62a2)) (leaf 0x2023045c8a1)) (.fork (leaf 0xf21a433829) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1b22644a819) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12589a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14b8e6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c21842c821) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2644a885) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c234464851)) (.fork (leaf 0x105177) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1762bc568ab) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18ff182b0)) (leaf 0x1ae32463847)) (.fork (leaf 0x1da1c43684d) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c23746a89d)) (.fork (leaf 0x10ea1b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xc3)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 56 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 63 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1488e0)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10c15f) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a626c4a893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d432855) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a29451885) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x181efc2a8)) (leaf 0x19a32462845)) (.fork (leaf 0xde1b435863) (leaf 0x11a804))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d81b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1dc3785f) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023f4788c1)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x16bed029c)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xea1b432863) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xe214426849) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1131ab) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x19231444849)) (.fork (leaf 0x1de1c43782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x19226444887) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x3205404805)) (.fork (leaf 0x17e2dc59837) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 53 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x14585a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c23746c861)) (.fork (leaf 0x15a23445885) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc28831) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23d45c879)) (.fork (leaf 0x1c22844e899) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x173ee02a0)) (leaf 0x2023045f841)) (.fork (leaf 0xee19c31827) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1722644b889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x104a07) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x15deb4294)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217428821) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13a2644a885) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc33837) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1ce2dc53887) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18c7112ae)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1c436865) (leaf 0xb7567236))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc216424819) (leaf 0x5b036)) (.fork (leaf 0x1141b3) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 55 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 49 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 62 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x153ea028e)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d638c51863)) (.fork (leaf 0x16224447889) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3344684d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xc958b240))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x154878)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1d21c434829) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13a26c4981b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f236464899)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12681c))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1e22c456831) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235469895)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762ac5182b) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d232463889)) (.fork (leaf 0xfe1c43784f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14e23c44887) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1722dc53897) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x14f69728c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe1842f857) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1c234450861)) (.fork (leaf 0x19a2b446885) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1151cb)) (.fork (leaf 0xe21a428831) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xca15422805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x179eec2a4)) (leaf 0x1822c450841)) (.fork (leaf 0xf21a432849) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x14c868)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x380400610bc17028020) (leaf 0xf21d434865))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a25442815) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc34859) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023f47a87d)) (.fork (leaf 0x15a2ac5188b) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x2b9)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1c43786b) (leaf 0x11c808))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18a25446885) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 57 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(start h 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1576a754c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xc217c2c821) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x16210418829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a626c49883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1be33c6388f)) (.fork (leaf 0x10c175) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1121fb)) (.fork (leaf 0x16a2b452825) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x184f022aa)) (leaf 0x19231442845)) (.fork (leaf 0xf61bc35863) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x114a27)) (.fork (leaf 0x17626c4581b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762d459893) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14f8ee)) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xea19431825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b817) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1da2c4568ab) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x108a0f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1f23dc7a879)) (.fork (leaf 0x17e27c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x3a05406805)) (.fork (leaf 0x16e2cc4b837) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 47 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1448d8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21742681d) (leaf 0xb21240c809))) (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x19623c45883) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21bc36869) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1706d929e)) (leaf 0x1822fc588a1)) (.fork (leaf 0xde1a433863) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644b895) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1622b45288d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x15a6ad558)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1c21842f851) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1d239c718a7)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1e43b837) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1181fb)) (.fork (leaf 0x1ca2d452885) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1887092ac)) (leaf 0x1ca33462845)) (.fork (leaf 0xd618c2582b) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a458871)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f636c698cb)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x4c018)) (.fork (leaf 0x1762dc598a3) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 48 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x150e9a28c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe1842f81f) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2744680d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x153876)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf21c434849) (leaf 0x119802))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3605009912c25044018) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1fa1f43685d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1822c4578ad) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1656c3298)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23a464869)) (.fork (leaf 0x13e2644b893) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1f21e43a869) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023f46e87d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x2bf)) (leaf 0x1ae31c43847)) (.fork (leaf 0x1de1c43786b) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0x3105209411021441004) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(start h 7 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x14c69128a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x2023846e861)) (.fork (leaf 0x15a24446885) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346584b)) (.fork (leaf 0xe21b434851) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1822844e821) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1766e52a2)) (leaf 0x1822e458841)) (.fork (leaf 0xe21a433829) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422644a819) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3a83d) (leaf 0x12581a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x14b866)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c21842c851) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23c4748e7)) (.fork (leaf 0x13a2644a815) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2384688c9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1111a7) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x158900)) (leaf 0x1ae32463887)) (.fork (leaf 0x1da1f43886d) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3043085109211421841802) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x43)) (.fork (leaf 0x1722d459895) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 56 5 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1546a1540)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x10aa13) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a625c4a893) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1f43c875) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19212422809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1816fb5f4)) (leaf 0x19a32462885)) (.fork (leaf 0x1d21a424829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2782f03e03d0740d01601c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1762744d81b) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023f4788e1)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x14e8ec)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xd219431825) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13225c43817) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba35469895)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc214426849) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1121ab) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1d232462889)) (.fork (leaf 0x1de1c43784f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3185309611021c41006) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10a20c02803)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(prev h 46 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 4, 100] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(prev h 59 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 26, 22, 14, 62, 94] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x149e8c288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1842e81d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1c237c50861)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc34831) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d46c879)) (.fork (leaf 0x1822844e899) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1736df2a0)) (leaf 0x1822fc50841)) (.fork (leaf 0xde19c31827) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1b22844c897) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10317b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x14a8e4)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1c21842e859) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16a25449885) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233464891)) (.fork (leaf 0x1ee1e43b837) (leaf 0x122894))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023f47d87d)) (.fork (leaf 0x16e29c51827) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1578fe)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b886))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422744d88d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x5a034)) (.fork (leaf 0x1111b3) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 55 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x15369f28e)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1be1fc2f857) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e27c4780f) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ba3346288d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x120890))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c62cc538a3) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17e6f52a6)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1762744d893) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1c23644c859)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc708c1)) (.fork (leaf 0x1822c456831) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1686c929a)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1d62b45582b) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d2364648c7)) (.fork (leaf 0x1de1c437867) (leaf 0xbc571238))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1c237c6d85f)) (.fork (leaf 0x12e23c44887) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 58 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [99, 108, 116] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1468dc)) (leaf 0x1f23045c8b7)) (.fork (leaf 0x1be1842f85b) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x20238468861)) (.fork (leaf 0x19a27446885) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0x1e21c436831) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c230450821) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1528f4)) (leaf 0x202304588a1)) (.fork (leaf 0xe21a432829) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfa1d43683d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x17e2c45788f) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1626bd296)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a885) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1131d1)) (.fork (leaf 0xf21dc3a859) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762b4558a3) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x2b7)) (leaf 0x19231c43847)) (.fork (leaf 0x10616d) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fa3846e89d)) (.fork (leaf 0x18a25444885) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x73)) (.fork (leaf 0x1ea2d459895) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1576a7290)) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2c851) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0xe210418829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x10a175) (leaf 0x121892))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1558fa)) (leaf 0x1ca32462845)) (.fork (leaf 0xda1ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x17626c4981b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762d4598a3) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f86e)) (leaf 0x118a2f)) (.fork (leaf 0xea19431845) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x16e25c49817) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x124898))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1622b45588d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x10716f) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x112a23)) (.fork (leaf 0x1be2844f88f) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19226448889) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11221404805)) (.fork (leaf 0x1ee2dc59897) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1842e81d) (leaf 0xd212414809))) (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x19626c4788b) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0xe21bc36831) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c23045089f) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1508f0)) (leaf 0x1822fc58841)) (.fork (leaf 0xee1bc33863) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b22644b895) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ae34c63897)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1da2c45688d) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x15b6af55c)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xc21742c851) (leaf 0xc216428849))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c718c7)) (.fork (leaf 0x13a25449885) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x16e2bc538a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x188f0a612)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xfa1c43686b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023c458871)) (.fork (leaf 0x11519b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f636c6989b)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12781e))) (.fork (.fork (leaf 0xb215424819) (leaf 0x54028)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 48 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 61 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1478de)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ca38c51863)) (.fork (leaf 0x13e23c4380f) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc8589310))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x17d6f32a6)) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1d21e438869) (leaf 0xb0559232))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23846c899)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1822c456891) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x14d86a)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1c61ac32863) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x10e1e9)) (.fork (leaf 0x16e2644b893) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c49853)) (.fork (leaf 0x1f21e434859) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1d62b45588b) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3384f) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3744e85d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 71 [67, 79, 7] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 58 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x14d69328a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe1842f85b) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c2364688a1)) (.fork (leaf 0x19a2b44888d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d63346584b)) (.fork (leaf 0xe21b428831) (leaf 0xc458123c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c230450899) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1776e72a2)) (leaf 0x1822e450841)) (.fork (leaf 0xd219c24829) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da394668ad)) (.fork (leaf 0x1722844c889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b899)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1622bc5588f) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1616bb296)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c218428821) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225442815) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234464851)) (.fork (leaf 0x106a0b) (leaf 0xd259d244))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x2b3)) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43284d) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x115183) (leaf 0x128820))) (.fork (.fork (leaf 0xf216424819) (leaf 0x64048)) (.fork (leaf 0x16a2cc52895) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 56 7 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1566a5290)) (leaf 0x1762cc5589b)) (.fork (leaf 0xc217c2e859) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16a29451885) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x181efc5f6)) (leaf 0x1aa32462885)) (.fork (leaf 0xf61b435863) (leaf 0x11a884))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1dc3783f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2023f4708c1)) (.fork (leaf 0x16e2d459893) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x16c6d129c)) (leaf 0x1101bf)) (.fork (leaf 0xda19431845) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e2644b817) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1f43d85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc778df)) (.fork (leaf 0x1161ab) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1d236464849)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x14227c4d88f) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444885) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x5209404805)) (.fork (leaf 0x16e2cc53897) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(inc h 47 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 59 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 53 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 100 [108, 116, 36] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1458da)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c2374688a1)) (.fork (leaf 0x15a2744688b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e21c437851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2023e46c879)) (.fork (leaf 0x1422744c821) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee05be)) (leaf 0x1822e4588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23846c8d7)) (.fork (leaf 0x10817b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x15e6b5294)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c21842e851) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16a2744c895) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ce2dc53827) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x18c711620)) (leaf 0x19e32463847)) (.fork (leaf 0xe21b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x5d03a)) (.fork (leaf 0x1161b3) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 55 7 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 49 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 62 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x153ea053e)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x10615f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1622844888f) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1e43a865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1548f8)) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a424829) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1762744d88b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f236464859)) (.fork (leaf 0xfe1ec3785f) (leaf 0x12689c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1696cb29a)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432863) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2644b887) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba354698c5)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xc214427849) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1d62ec5582b) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x19231c44849)) (.fork (leaf 0xfe1c43782f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x12e23c43883) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1201c02803)) (.fork (leaf 0x17e2dc598a7) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(prev h 46 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 100 [99, 68, 36] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x14fe9828c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1be1842f857) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x20238450861)) (.fork (leaf 0x15a2344280d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e21c428831) (leaf 0xc6585308))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1151a1) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x17a6ed2a4)) (leaf 0x20230458841)) (.fork (leaf 0xf21a432829) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3345686d)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1b235464899)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x14c8e8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x19231444885))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b635469853)) (.fork (leaf 0x1f21e43b859) (leaf 0x123816))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2ac5182b) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x2bb)) (leaf 0x1ce35c63887)) (.fork (leaf 0xe21bc3584f) (leaf 0x11c888))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1422744681d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3105209411822042804) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x7c078)) (.fork (leaf 0x1ea2d452895) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(start h 5 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x157ea8290)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1c21842f859) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1e43b867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1141fb)) (.fork (leaf 0x1ca2b452885) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1857032aa)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac3184b) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023c4708c1)) (.fork (leaf 0x1762d459833) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x16f6d729e)) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xca18c22825) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e25c43817) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x10a16f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1151df)) (.fork (leaf 0x15623c4688b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x9a11406805)) (.fork (leaf 0x17e2dc53897) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44e089837d831a0df66ab837d99ce0df66b8837d99fa0df66c6837d9a220df66b6837d9a460df66a9837d9a66350a025c04b06fb0db46a2404b80960df61b38d3480970dbc025c04b1a490dbe1b4836f86de34521b4c36906fb0dd467f436986ca0da61b48cec86cb0d8c1b2c36519a10d8e66483638606332a0c6cd7b031b06346bc402980520d8e1b6836386ce0d8e025836386de0d8e1ba836386d20d8e6c783639b220d8e6bc83639af60d8e02283639ae20d8e08983639aae0d8e6a283639a6a0d8e69283639a2a0d8e67f836399d6063666e818d980a337a089cd7b022735e4089cd49022730746a540459af601166bc80459abe01166108d60805300a4022c36f008b012c022c36d008b0d9c022c375008b0d94022cd75008b35dc022cd5f008b3584022c18d008b33fc022cd15008b3494022cd35008b3514022cd57008b3564022cd49008b352c022cd43008b34cc022cd23008b3444022ccfd008b0114089ccd10227339c089ccdd0227337c089c11306c71a145e14045999201160228cca831b0da40c6c365031b33ac0c6cced031b337c0c6ccd1031b0634665402986c600a61b6802986ce00a6025802986de00a61ba802986d200a66ad80299aba00a66a480299a8a00a669a80299a4a00a668980299a2a00a6683802999fe00a6675802999ba00a21b7c37506df0dbc680437599ea0dd61858cf686c70db41b1c3631a8d0db669c836d800634ea1b1c36706c70d8c69b43679a520d9e1878d2a86c7012c1b1c3631a4d012e1be804b86de012e68b804b9a32012e683804b9a02012e67a804b809633da1b1c36306cf0df468d436386ce0d8e1b18d0486cf0db41b3c36719e50db61ba836d86da336a1bac38706eb0dd46634387a1c60e1e8708cb286fb0d8c1bec36f1a050d8e1b3836386c633c21b3c36d06cf0d9c66c436d86ea0db61b68cc486eb43841bad0df19610dbe1b1836f86d233ba1b1c36706c70d8c66b436786da0d9e1b38cc286db437c1b6d0dd195d0da61b1836986ca33521b1c36706c70d8c6604367a1ba0d9e86d8cac86cb0d8c1b2c361197d0d8e86d8363a1b232aa1b0d0d906c3435c654434f869e425a1afd095069f2f6c848400b80163d421a5c00b1e9d0cf60058f4c8677002c7a5433980163d2219acf4700172f4c7a240098012002e62d800a86630024198cc590015001e004800798ae002a002c005000f314c003432f800a0cbe6288006865b0014196cc4f000d0cae004832b9866002a001c0050007306400340018002000e6098002864f0004193cc1100050c8e0008323981e000a187c001061f3034001430b80020c2e604800286070004181cc0100050bc65ee82f197aa2fb2175cbdb05d72f4c5f542e997aa0ba65ee8be885c72f4c171cbdb17cd0b8653b800a859b29d400542cb94e2002a164ca6d00150aee535800a8573292c005429d948e002a14dca4500150a5e51f800a851f28f4005428d9472002a145ca3300150a160058285945a0022141c00b050728ac004426180160986514800884bb002c12eca250011096600582599446002212bc9c7000d09564e28006849f270c003424d9382001a11ec9bb000d08e64dc8006846b26dc00342319312001a117c987000d08b64c18006845725ec003422992e2001a113c96f000d0866003821992ce001210ac007042b25940024203800e080e4b1800483f7001c0fdc961000907e600381f992be00120fbc00703ef257400241f5927e000a0f9c93d000507a63d0800283c71e7c00141db8f2e000a0ecc72d0015073e395800a839b1c9c00541cb8e4a002a0e4c7230015071e37e8002838b1be400141c38dee000a0e0c641000d06fe31f8006837b18f400341bb8c76001a0dbc639000d065631980068327182400141918c0a000a0c7c5ff000506362f580028317130c0044189898200220c3c4bf0011061625e800882ef12ec0044175897200220b9c4b5001105be246800882cb122c004415f891200220adc4870011051e23f8008827711f4004412f88f60022092c4790011048e23b8008824311d4004411f88e6002208ec4710011046e004811b88da002a08cc0090233119c00541178012045e232800a822b0fb4002410f87d60012086c3e90009042e1f3800482130f94002410787c60012082c3e10009040e1ef800481f30f7400240f5875e0012076c3ad000903a61d4800481cb0e9c00240e387460012070c39f0009035e1ce800481ab0e6c00240cd872e0012064c3950009031e1c98004818b0014062c38d000d030e00280c3870e001a060c369000102fe1b28000817b0d8c00040bb86c2000205cc22f000102d61168000816708a400040b1844e0002057c1cf001102b60e580088157072400440a9838e0022053c1c50011026e0e08008812b06fc0044093837a0022048c1930001023e0c78000811b0634000408b830e0002044c0c90009021e0638004810b0314002408381860012040c0c1000901fe05f800480fb02f4002407b8176001203bc0b9000901ce05a800080db02cc000406981620002031c00100c702bc001405f8002017e056800280af000402bc0ab0005015604a800080a7024c000405181220002027c08f0001013604680008097022c000404981120002023c0850001011602a8000806f0144000402b809a000200fc0470001) (ReplayFast.packedGroup 6 0x159c7fe45878ace3ffa2bdc56520b5159e7fa8567865e3fda2b2d0530acb0cc482a45638ac62f1a259c7630965158e1098563986a08322afc4170abf0fcc22f44d589aa404a2aec4d52029156626a90168aab40942aac425204d154e83d855389e241f22a8c8550aa321642a8c85b0aa32f842a8c54304d50ff61fe83a08a9f001c240454d89ca153626e82ea8a7721644544539909a2f3a29bc32d0a6f14c41d04525978e1496252820c8a272f84289c5c50a271304289c4e505d5143e1068bc682ab1acc0aac155179d14265e885098e16228a281c7ab042514062958501986a149227fc37908b913f642a88a889f70f1427dc3b905c513e643088a881c72f84071c0e309f303942e444f78f1e2f2227acbc909eb1d943c744d78e16228a26ad00d09ab001480744cb95be2f2a261c2c5061113062e284c1830a172225fc9d7097b2a645b544bb88d21f8225cc9cf0973277c17444b7978e12de0e984b783be084a118c231096f08b425bc2c5096b2e4c5f044b38eb60bc2258cbcb09631ecc3f344ad87021162255c7b30fcd128604f84a181322f8a24ec077093b125c24ec0d508b1024e5e380938412024e1058093812605960b282ea892f116c24bc459092f03d424bc0f905c5120e2518482891f2a6c247c4d517b112360bb848d831214a20d6c1ad091b1c3c5e2448b88be122e625845a891314a4244cc4d0a45121e11682e8890b27a417444838702148a23fc0db08ff11a43f0447d856e11f616a839888f71d7423dc76705e111e6180847998760bfa23bc4a5178d11d62038475880211d65e284738c422f62238c73b08e31ccc178446f88061172236c71708db1c44236cbc308db2f14236c0a308db034c0bc446b8af611ae59b8be088d31cf45e44467979e119e59784678d7e2132232c5cb17c1115e19882ea889f0f0c227c3b705c511362e48be0888b19543f0444397a2110e1cd88a2886b06ac21ac1af0867228c5e8443183562f42217d0d521c90e1e1c38fce885b0e1c7e64427870e3f2a206c3871f91044e0898e848813044c741440582263a021f6c1131cfd0fae0898e7c87d3044c73d40298052384a088c1111bf50f9e0888df887cb04446fb43e3822237d21f0c1111be50dbe1b78dd287bf0dbc6e843dd86de373a1edc36f1b990f361b78dca8097012c6e043c7809636fa1b4c3691b450f061b48da086cb0d946b543bd86ca35a206fc0df1a9d0eee06f8d4c86db0db469f43b586da34f21b3c3671a5d0ece1b38d2c82bb057468f415782ae34321d8c1571a150dd61ba8cfa875f0dd467c436386c6333a1d6c36319990d861b08cbc87570d8465d43a9a1ae329a1d3cbdd0f8d0e965ed858687472f6c29c432597a60c921cfc039073f2fbc01d439d97c20e7620e839d8b920e762e3839d81ca0e76282846087371c641cdc1a717850e664548bd0872f150c1cac7b3072b1efc138421384262f1a1c9c4590727038c22e433797ae0cde186833786e60cda1c8c9db16d50e3e5938b6e871b138c1c6c4eb05d50e1e7e1838780023f12089ce7702270c9c73c404b86d2012e6d3804b8096044a1b4c36506d30da41c3404b86d2012e0258d7286cb037c1b2c3651aa10da61b2836986d2355206fcd4901bf352c06dc0df01b72f1406dc65301b72f0c06d43879ade0e1e6c383879b120e1e0228d6886cb0d941c3c36d1a810d961b2838786ce34c21b2c15d06cb0d94690415d82ae05760ae8d0e82af341c0abcd09014b02940abcbc502af188c5e44029822200a60148dfc822337bc088c32b1be100a60148111809604461b481119bd604466eb81119bb204461c5811182ae04466c581119ae204466b981119abe04466b081119aa604466a481119a96044608883878d062f0a0abc36f02af00a40abc15d02af0d940abc36702af0da40abc36d02af37ac0abc38b02af37b40abcdd302af0e240abcdbf02af36940abc38702af343c0abcd2102af055c1c6cd31071b35046aa438b9bb20e2e6eb838b9af20e2e6128d7a871337641c4cdd7071336b41c4cc2f1b5d055e0ae815786ca055e1b3815786da055e6ec81579bae055e6d281579b4e055e6c981579b2a055e6c381579ade055e1c381579a1e055e69081579a62055e6a081579aa2055e6a481579a96055e0ab83898d922f121c3cd95070f364c1c3cdd9070f375c1c3cd07070f34241c3c159070f1b2c5e2402986de00a60148dd486df371c1b7c3231b9100a6014836f86d20dbe025836f9b860dbe6e2836f9b5a0dbe6d7836f86de0e1e6a983879ae60e1e08983879b4a0df66c9837d98523652089c1131b150dbe6d7836f9b5a0dbe6a4836f983e352a025c3690097012c6ac436986d20dbe1b68d4286d30da41b7c3671a650da61b2836986de348a014c15d00510d960ae836586d234420aec15d06cb0dd467e415d86ca05761b1815d86c20576673815d99d2057666e815d99be0576667815d997605765fd8cb6805300a40aec36902bb0dbc0aec04b02bb0db40aec36702bb36ac0aec11302bb362c0aecda902bb36540aecd9302bb34440aecd2302bb34cc0aecd4302bb35640aecd7302bb354c0aecd5502bb35240aecd4b02bb35040aecd3102bb34840aecd0f02bb341c0aecd0902bb05741bec6cf1789044e025811386ca044e1ba811386d2044e1b7811386ce044e1b68113808a)) (q (ReplayFast.packedGroup 6 0x17560c085d581b615163f48bca844f2f14113c2bb044f0b2c113c2cd044f036c113c17f044f0abc113cb73044f2b7c113cbc7044f1294113c2270a8b15142b7423da1964332113c66b0387150c2b74191978a06461e8819197860646228819187a606462238191870206465eb819186f206465ec8191870a064615d819185c20646130819184ba06460e181918322089e34c82278d3a089e05282278cc6089e49a82279792089e11e8227844e17563b185d58d8617565fe85d58d8a17560bf85d58baa1a9e34a86a794ce1a9e5e886a797961a9e63a86a791521a9e3d486a78ef21a9e5e386a78fd21a9e25286a78d1e1a9e32286a794ca1a9e17486a791fa1a9646986a59196172a34ecbc50d3b2f0c34ec17d0d3b060434ec6950d3b036c34ecbd10d3b2f2c34ecc750d3b1fa434ec8a90d3b1de45e4469982821a660a6844e8a8b151433a46978d321a5e479869791da1a5e7aa86979ece1a5e7af86979eee1a5a34ccbc30d3323e434cc8f70d3d1a5e5e1869797ae1a5e7bf86979f261a5e7d486979f7e1a5e1c386979fba1a5e7c786979f4a1a5e7dd8697885a1a5e7ed86979fce1a5e7f986978b0e1a5e80586978ab21a5e8118697a0621a5e81f8697a08e1a5e81d8697a05a1a5e81086978aba1a5e80486978b121a5e7f886979fca1a5e7ec8697884e1a5e7db86979f421a5e7c586979ee61a5e7b3869791d61a5e476869e8d2b0aac349cbcf0d271d8c5e4468d8f6614e2345c9e316dd1a1e5ef868787a215aa342cadf0d0b16745b942a7854e2f3a340c69f1785078617f8bd083bb07840eec1dd17c519de6af86778cee3582253c4a717bd19fe5fe817c8cfb2f6433ec9330cfb3224498467b87ea19ee1ff82e2829f053c5f146758a9619aa339c37502ad19ae5ca8be08ccf0f2c22c46618cce198633a82e888db0aec236c2cd08db287c236ca1508db11b45b7465f972e2f82236c65f08db2f14236cbc908db1d8c236cbcf08db0abc236c2e108db0aec236ca1508db2874236c66b08db198c236c40108db30c4236c46d0cc32f24330c7630cc32f3c330c65f0cc32f14330c2af0cc319845e3466b8cd62f22337cbcb0cdf22a4337c8270fd119ae052866b986219ae3b1866b88ea19ae5e7866b8cbe19ae5e2866b855e19ae141866b81a619ae5e1866b8e2e19aa32fc7110cbf2f4432fca150cbf30c432fca0b0cbf287c32fc2bb0cbf0b2c32fc2cd0cbf2f2432fc7630cbf2f3c32fc65f0cdf19bc339c2ad16dd19be1828bd08cd719845e3466392662f62330cbd10cc330c4330c23b05fd197e15e865f857e19765c88be08caf1a745e146538e162f12269cbd909a70d5c269cbff06b911ce268847389a611ce239878a8c9b105c326c41d05c513ee06784fb89f6193606c864d81e204a21cdc39b0c9b101c0bf464b827e192e0a482e28c8f2524323ca55159519060f6864183be0baa06ccbc301b3180c06cc5e301b3305406c435397b20d4e28383538a9a0d4e09783528c7f2f7c31fc61b0c7b150c2b5463b97a218ee1cd863b834a18ee453863b903e2f0a31cc2d50c73216c5e746378d3618de03786378bfa2f5a31ac70b0c6b101c14140cf9786033e07380cf819e04c2319cbd10c670b1418041279786049e0358127824e18ce5e5863381b61f8a0aac99502ab267c174415182a205560aa82e28c6321a4318c8610c63077c318c24504e501265ec804986a60126024835c8c5f0794317c1eb17c518b642c88a68c572f1c315c13b0c57127c2874629978a18a60bd8629983605f2313cbc30c4f01ac313c0cf025518965e28625814605ea311c24904e1187e1a98bd88c37207c30dcbc30c370f445ef46178de62f12055c0ab05d5184e1e482e28c1b108c5f140d981b20b8a2c2cb290b0b16145f046098e22117a186c30d0c132fe402146078a862f7a2a5c54b17bd0c3603d830d810a00ea0c1c183178904165ec8105820a0c361f8830d86ae0c361868607820e181e5eb860792a611721bbc6a5178504164ab810586ee2f5a06ac0d5020b0414303c07b05c5181613786058f7e18161248bce8b8717742e1c5c308c9180e5e186038252180e5fa812c8c032184300c8590c032f3c300c24904dd17fe2b685ff98ba15aa2fcc56b17bd17de11d8bc68be701f42f9c07704dd17c611d8bc68bdf0a945e745ed8f522f222f5cbd90bd70c5c1a945e9814a17a605185e98b7a2f62299c7a911590d662998bde861b2f64186c373061b0c341a9435597b20d561aa835998960d622f3cbe10bcf0b142f3c543089917964cc85e5931a0ba2141c17917890966141825984b2179627885e58bb22f822f1c127178517865f085e1964e178642c85e197422e522efcbc50bbf1bc42efcc6b0de5177655285dd95420bc22edc5330fc1176655985d9956e0bc22ebcbc70baf08ec10545d39792174e31085d395321e2a2e8cbd10ba32efc2e8c7a91145149639e85248b9f1eac105cbc70417129410545cb8f46172e3d38be48b93036c2e4c73d0fd1170e55485c395460bc22e0c763109d16fe1058bc68b7b2f242deca8f0b7b1ea43c545bb83a616ee0ea854c89272f24249ca8309271d8c3c6411f978e047e105811f823e124e24982ea8b6f1efc2dbc7b304e516ce5ff803c8b1f278c25e432597b20c965eb8325916a0c922b3c5671ff515962b290588b13) (ReplayFast.packedGroup 6 0x97607a825d81da09a2106c6450fc906be5e781af8d7606be3de85388047008c0d7c1af041b0b34106c2bb041b2dcc106c4cb041b2f1c106c4a50ad106be17081af857606be1c281af86f206be10681af978a06be20381af835e097612e82858d3a0a16011828588da0a1622f828585960a16142831f979e0c7e3b18bc8850b2f14142c64b05090b2e5e282cb97b20b2e19682cb8a620b2e06e82cb87420b2e14182cb863e0b2e0528934850b03b4142cbc7050b12942b5425d855e1a4a113cbcf044f2154346420d85c2083615d820c81b32f0c06cc06b01b3180c06cc0f501b108361bc820d870a08365ec820d97920836310820d93c6198a011c37900472f64011c38500470aec011c2e10047008c106cbc9041b1884106c9e30cc507ce5e881f384760782011c02303e72f3c0f9c7631791064600282e880471144011cbc500470f0c011c44700470edc011c2bb00470b2c011c2cd0047192c011c69d00470abc011cbcb00472dcc011cadf0047008c0c8cbc70323129404bc56f012f150c33a40238046025e5e2809785c2025e15d8097870a025e1bc80978702025e5eb8097888e025e2288097876e025e1e180978c96025e34e80979796025e12480979d2e025e1668097855e025e5b980978fb2025e7008097a15e025e3ed809796de025e5ec8097939a025e56f809795ba025e1e880979786025e34a809797a2025e38280978e2a025e63a80979792025e3b580979c86025e86080979d62025e79580978eae025e12e809784c2025e23d80979cba025e6c980979076025e77a80979b5e025e6eb80979fd2025e21d8097a04a025e80c809787a6025e7d680979e1a025e8698097885e025e2368097a06a025e83980979f32025e85d80978596025e44180978c72025e74480978f16025e23b80979e36025e05280979256025e30e80978302025e65b809781a2025e1d58097889e025e1b18097853e025e2c18097a192025e8668097a18a025e85f8097a16a025e04b81918d1206460dd81919206064611782e8812f2f8404bcf55012f417404bc3c7012f0dbc04bcde7012f044404bc029012f383c04bce29012f0f0404bcdbb012f0f7c04bcde5012f0f9c04bce0b012f389c04bce41012f396404bce73012f044c04bce95012f426404bcee5012f35e404bcbc3012f400c04bcbd7012f3f4c04bd07d012f002404bd067012f097404bd04b012f358404bc69f012f0ef404bc5f5012f17f404bcd83012f2f9404bcbc7012f38b404bccdd012f367404bce3d012f338c04bcdb7012f395404bc375012f0f7404bce6f012f055c04bcde1012f102404bc15d012f0f9404bce93012f0d9c04bce09012f3abc04bc36d012f389404bcec5012f037c04bce39012f359404bce51012f35fc04bce6b012f366404bc405012f36cc04bce91012f0f6c04bceab012f377404bcec1012f0f8c04bcee1012f381404bcef1012f388404bcf09012f38d404bcf19012f393404bcf29012f399c04bcf41012f0fb404bc00b012f3a3c04bcf63012f3a9c04bcebd012f3b7404bceef012f3c1404bcf17012f3c9c04bcf3d012f0d2c04bcf61012f3df404bcea1012f3ae404bced9012f3bb404bcf01012f3c5404bc56f012f3c9404bc54b012f3ce404bd0a5012f2e5c04bc33d012f42ac04bc1f3012f428404bc905012f0d3c04bc697012f414404bc57b012f419404bd06f012f41e404bd083012f423404bd087012f147c04bc209012f082c04bc1d50c81008e22880238786008e1e880239786008e2238023876e008e15d8023859a008e1138023978a008e0c88023838a008e353802397a2008e441802398ea008e31c80239792008e3b18023979e008e32580238d3a008e15780239796008e5b9802395be008e5e280238ec6008e5e7802385c2008e15d8023870a008e1bc80238702008e5eb802388a2008e1db80238786008e32580239796008e3b580238876008e5ec80238706008e1b8802384ba008e0118097814a025e49a80978f16025e45a80978e7a025e5e380978132025e25280978ade025e2a38097812e0836240820d8a2e0836108820d84c608360cb862e812f2f1c04bc009012f0a1404bc641012f0bac04bc20d012f091404bc02103a1008e5e280238ec6008e5e7802385c2008e15d8023870a008e1bc80238702008e5eb8023888e008e2288023876e008e1e180238c96008e5e580238ed6008e12e802384c2008e23d80238876008e5ec80238706008e1b880238012008e14280238302008e2ea80238b92008e3bf8023978e008e49a8023894a008e0688023916a008e2b78023889e008e2a38023812e008e28b80238902008e320802385d6008e1068023848a008e01181d0812f2f1c04bcbcf012f082404bc211012f008c04bc251012f098c04bc29f012f065c04bc10d012f025c31746a7844e1a9e5e286a788a21a9e1e186a7888e1a9e1db86a78d2a1a9e34e86a78c961a9e5e786a78ec62f22113c379044f2f64113c2270d4f18845e442278576089e1bc822797b2089e1c2822785c2089e4f1866283230f0c0c8c3d103232f0c0c8c4510323111c0c8c3b703230b340c8cbc503230644113c539044f192c113c69d044f1a54113cbd1044f31d4113c22711511a765e2869d82fa1a760bf8bfc844f31d4113cbc9044f1de4113cbcb044f1fa411345d5978a))) (q (q (ReplayFast.packedGroup 6 0x402a204c4092011101620290068acf1a742c3440988121622202c4050acd1a767f386f288133f9437b44059fc61a7219acf2f06690fb637e86d087d71bfc37c43e98e061bea1f0c7270e450afe39482be879b1c841e6cef70e490eee766872a8227044c36c43b588121c721d9c4050e3d0ec61f68730875f0fac39a43ad8d3e0eb673083e886db376c1f0415d9b620f3206fc15d01bd0d9e1b383ba82bb05741b64367875a0ed20aec15d06cd0eb61d983ad9a3a0eb61d883ad99c20eba1d4c3ad07530ea465c46898b0a1a221e7c3cf07ab0f545eb4097812e2f7a1a9c50d06a519be3378bd08c6b1c6431a439b87362f1231bc6371785047e08f82128d8b13443b646c18d8a2f1a31dc64f0d8118b63168bd08c0306ac31d45ff8c72180227ec4fd17a10ff619683fc895712ac5e545698ad22f7a1bac37517890e261c48bc48b5b2ca42d645b38bfe2f7a260c5b300850fbe2608be0860700141f740cb8006032a02cc30300b1131600484c485530aa45e742a385462f3a0e8c32b03a10a7e14f8bce8b8b17145f047b190a22f3a3d7c8a717a11e463c88bc88f1b1e345e4478f8f1e2f223d6c8ab17a11e964528bd08f4321245e7479f90962f3a3cec56917bd1e6e5c68be08de31bc45e2421184222f1a107c20f178d08261048bc68f33213c5e747978fce2f2a3cac7e517951bb63768bc48f2700044a0460b8616182a321c0030c851e2e197898a8f1323fc5eb41978646065a2e3c5c717c10a861508bce8b9b17345f04787926a2f623c0c93717b11dfe4828bd6861f001c51d412d825a2f0a05bc30f016d0c061808bd0860f0c1c5e845718ae22f7a2b7c56f17bd0bfe17f8bd0860b0c145e8477d8f262f22377c6ef17891bae3758bc482fb05f45e2412982522f0a095c12b178504c60988bc28d371a6c5e146a38d462f0a3bdc7e317951dde3f08bca82ff05fc5e2418183022f121abc35717b10e8619683a086bb0d745ec435b86b62f620bdc17b17891a863508bc28eeb240c5eb477391fa2f5a3b8c90117ad1dbe47d8bd68edb10042d3476797a21d9e38888a68ebf0de429041e983d21d7e5538be48ebb24bc5ec446b8b0a11ae2358bce8eaf039c3abc0f105c51d4e19689768ea30adc3a8c2c50ea32f3c3a8cb2717c11d3607c874d820e134a3a4caab0e932ab45f2474795761d1e55c8be48e8b2f7c3a1c5430ad90c9e5e38327894a0822119c32704651d06200873f86f2116239bc7b30c090d861b08ce28d3f1a7c74547358d3e3a32398c69f1d1d1cbe7718ee88e5b3b8c775472b9dc63b9a394cf0d1e211c9e7868f128e4b3c3478742bf857e3c82391c2bf1e451c8615f8f1e8d3b1a747f746978d2e407a34ac695209d1a4e34990628d1b1a34836461d8c3a427a2eac5d52151198e33190bc8e3f1a7c748471d8d3e3a4a38dcee31dd91c3e7718eee8e0f3b8c77847039e1a3c5237fcf0d1e2d1bf67868f188df70afc79246f9857e3c9a37bc69d1fe11bce34e8ff28dcf1a5c81046e58d2e408a370c69520a11b7e34990648db71a3483746d98d3e3a52368c2bf1e511b3e33190be8097012c70746cd8c3a4282365c5d5215500a60148e288d931ea4364c7ab0a411b1e3b586c78ebe0bc2362c4950d8b07b410842a58c960a92361cbc50d870fe4361c14902fd1b065e186c181b61b062f1806a8adb15b45ef46b9934a2f0a35bc0d30bc50f564d883d587aa2f0a357c9d10cc11aae5458bd88d5306cc22c44ad835612b2353cbe10d4f15e45e7420d979608363db820c8b5b152c2d6c5ad172d10c60db8431837614e21e3c7b30fd10eae35583ab8d620ba21c5cbdf071712bc2b4434589a60cfe19f8345868a2f8a1c4c103071304540c0437581f20dd6085818086df1e2c5e44363976a10c20c6cbc9031b1d6c3c84157829a0b8a088c18d1b0500a6014804b8222012e025815786ca055e06f815786da055e1b3815782ba055e0ab836386ea0d8e1b0836399c60d8e66f8363978e0d8e0388cdc80970d8c025c3690097012c1b7cde706df0e2c6c1436380960d8e6f4836387be0d8e6f38363871236ea0c6c18d06c701141b1c3bd1b0906360c6836386c20d8e671836386ea0d8e0ab836382ba0d8e1b3836386da0d8e06f8363808a35921b0c36306c30d841b7c3a906df32941b7cca306df0eac1b7cbf3196d012e1b7804b80960f1e1e083c79b2a0f1e6c983c7878e1a9e6d686a7985236ba34fcbc70d3f3a1c34fc2411d110afe34f82bf979e0afe35382bf97a20afe78e82bf857e3c6a34fc69f0d532f84354cf1d0d5321c478d46a79e3a1a9e31c8f1a8d3f3c7434fc2df1e351a767f4869d865a3faa34bc6970d3b2f1434ed01b0d3b102c80c4697a0361a5e4f390188d2b412434ac00720951a4e82f8693894e4172346d0670d1b00248344663a172198e85d86638cc61a265988bce8cc742ec331c5852171187684c861d8996426a2ead0a30bab42942a545c985c6172632685c98836197a2b5c4070ad7102c5b741798a9a1192066cbc5019b05f4066c179019b305c066c459019b1174066c393019b03342b5c10b05c5008e0118bde807f00fc2b5cbfd0079120602e8be288db07c4236c1e717c50f4e7a983d3916a3d5218fcf65063f3d9c18fc8db063f233c5f242e189361902165c06b04110aee07582bb81de2f8a142c6410b7d) (ReplayFast.packedGroup 6 0x108c14ac4a1052b140414ac05d052b2a7c14ac4f7052b13d414ac763052b11c414ac331052b0bac14ac00f052b00fc14ac1d1052b031c14ac0870c9909a64fa82e884bb2f1c12ec71704bb1c2c12ecbc504bb101c12ec71904bb11ac12ecbc904bb1ccc12ec73b04bb034412ec0dd04bb2ff412ec17d04bb045412ec7c104bb0974134c89b04d3220c134c7a904d31eac134cbdf04d3113c134c69f04d31294134c45f04d32f84134c0ed04d3107c134c65d04d31764134c52904d316442b8425d8e1609765e2825d9792097638b825d880e097638c825d97fa09760be825d822a09763e0825d81ba0976068825d8e760976399825d978e097663a825d88d609765ef825d889e097634f825d88be09765f0825d883e0976134825d975209762ee825d84ba1972134cbc704d31c64134c70b04d32f14134c11504d31f04134c71704d3101c134c0d104d3113c134c0dd04d31a7c134cbe104d331d4134cba104d31294134c45f04d3107c134c0ed04d32f84134c46b04d30974134c39904d31974134c5f704d31764134c57304d31644294425d8f960976353825d90b209765e7825d8c82097623e825d852a097612e826988be09a6072826981d209a2007c04d001f003c5f146658cca0ba23f1cf990fc7244c7cb47d59ef21f567ba87d58e621f523f0c67117c91f567c787d59f161f567d287d59f421f5638f87d58e3a1f567ed87d59fb21f563b687d58e521f5681d855c8fa715242fc46a790aa1a9e43086a68f8b1f145e347cf8bba2f823e6c42317c11f2e2ba87cb8afa1f2e5f087c990b22f3a3e3c3810ccd1f1632082108f8702943ae47c181a21f0606e82e28da315242b6469f8c9a1a76227845e895312a4104468d830e024a1ecc3d917bd19ce7c18f9e8c3b3e0c7cd45d59eb23daa1e6cf591ee10cee1e6833a866b0f3419a458d9d6a1b421ddceb507750eb61d68e9c8b1738c4724439b8736393a1f1ce311c9d0db67028e1a86cf3814710436186c20db219cc36706d9057634f815d82ba0afe19c82bf857e0ebe34e83af8d1a0ebe33983af875e0f6e30e839b8baa0e6e2c6839b8b160e6e1b083e286cb1c2c1cd436186ca0f6a06fc36101bd1c3e1b087c082230d8408846cb86c21f1234fc3610e1d05761b0815c86730d8419c42bf86c20afa34ec3610d951a361b0869e8ce70d8434e43af86c20eba30ec3610d1917561b086728b1b0d8430e458b86c217521f1c36107c50f6e1b083da8acf0d842b3457b86c215ea1b2c36106c9155e1b087c2877b0d841de453d96761f22176c2ed0a790ca62ab832886d316342c5411182220da23e2c1111b391f0e08887c4877b0ef43e147c1877a1f022b3c5671b3115ee2bd8d9881bf037c6cc47c58ace367a3e1c57b1b3d1f0606f8d9e86cb037c1b246cf8d9e431a3dbc6cf21890d3e842834e8e4b4214392472ba1061c922aec55d20f1135626a872a8e471c8c395476d89aa40c239ac72320610e1e7d583868e433eac39047319f521c82397cf7d1f251cb67bd8f928e0f3df47ca400b80163d8a373c7071ec50fb637383ec8df71b9c37d46e58dca1bea2c4cead1d890f7e7568ec68227396c0894029805238fa1e0c3c107bd0da61b485888acf159c6bf40df81be35fa2bdc0df0af51c9e86490cc875332dc1d44565996e15922acc55920ed102620487268e5710248194729881240b2202c40520551c9e202902e81bf037c6b2411181be04422b3c0df0acd1b3e85a86ce8cc742c4331434fa11e0d3a392d08d069d0d7e845835e8abb40fc2ae44d59fbe1352391cfdd09a90e1e7e083868e433efc1c3442d9f7a10b238fcfbb0859109e7dc84268e3b3edc213440d9f6a103238dcfb308191c3e3878f6c82bb05747ad470f82ba3d5a005cf4300151c1e7a0800a86973cfc1a547039e7a0d2a19ecf3b06791bfe79c833c86773cdc19d46fd9e6a0cea19cc6fd06710cd6798833882bb057419a46fd82ba3cca1f6cf0b07d91bee78483ec87d73c1c1f546f99e0a0faa1f4cf0307d11bde78083e887c33bfc1f046f39dfa0f8215fc6f3057d0f3677c82be82bb05741e646f382ba3bea373cee10e0d1b9676f87068dc33b7438746df9db61c3a36dced90e351b6676b871a8da33b5439646cd9da61cb2365c6cb0e5d0eee767872e82bb05741dd46cb9da205760ae8eb28d3f3adc0aec15d1d351a760ae8e9e822739cc08943b59ce20ed234bce6f07690ece73683b28d2b39ac1d943b19cd20ec2349ce6707610ebe34983ae875b398c1d7415d82ba0eb2349ce6502bb0574723468d9c9605760ae8e2e8ce738cc0aec15d1c31187670e815d82ba380a2eac15d1c0d0f9e6f283e687cb37841f243e38baa0f8a1b6cddd07c505760ae836c8bab05746ef43df9b7a0f7a2c4cdbb07bd0f766dc83dc8b0f36dc1ee43db8b0e0f6a1b3cdb307b505761b3815c8b0f36d41b3c3671b2d0d961b38d9a82230d9408843bd877a04421b3c3671af915ee6c0836786ce358a2b3c3671acd0d861b08672885f434421743a999460ea22b2cca507510d3e1a786ca86bf0d7c2ea434f869e1b321afc35f0c3915762ae86da8ab31564346455d8aba1b7a2acc5590d2515762ae857a8ab315642b2455da08e1b822acd0450d29135626a86e4881310243734405880a1a5a26ac5670ab11026204855c880b101426a45678ace)) (q (ReplayFast.packedGroup 6 0x1d61bf807580ea02da04ec09d101b02845f1480b964e2dca0bac17506b52026052836e900f1d445b9480586f21172401c48509691ffe0a885ee8ff70de45ec474f95021d3e54982f08e971d3c3a543479f320d1e1a38f968ff3235c3c4424d81da09ba0dbc24d036d1d2e3a582f089cf1d445b844df89ce137e26f82ea8fef1ad43fbc6ad05d11fce3498ea08fdf2cb43f7ca7f16e51eae3d58bc88c470e54311c623179d1fb65e287ed8c9605fa3f5c64f17891bd611d830884ab1bd412ac2550cf90cde5eb83378c420cde5ec833780de0cda3f4cbe10fd30b7c2e245ff8c0a17fe2ff87e785be2f82281ce450a071b1c721447b8c2211ee23d878c850b2fdc142c1d505090b863d582e18a060b86170820885fb0bf421947e599ba1f960388cde8f9f3a5c3e7c2491d311f2e83e87cb871a41ea1b2cf9906cb3e5c1b2c3650f9724345f247639c2e1d8e0f78e14890b27bc24241018d4203ee08080fb81f60b8a243c32b0bb111ae0ad82ea829736540a5c14b1b250d967cc836592323e5a0b7c26f02df05bc139406980d22f2a173c1cb05cf07243cc41b7836e121a12ec64104d501ee1db82e680d3165c034c07b00d317b4034c07b00d31c5c034cbdf00d301a412ec70b04bb2f1412ec40704bb31d412ec71904bb2f2412ec7ab04bb2f1c12ec4a504bb14a412ec52104bb02f412ec18504bb09741b2c11506cb04d41b2c36508d7176c235c52f08d7036c235c28308d7011c235c1e706b32f1c1acc35901250d9663a83658e160d965e283658e2e0d96203836580d20d965ef836580f60d9638c836597920d965e383658f560d9625283658a420d9612e8365822a0d961c183658a520d9605e836591060d9644d836588d60d961b287638eee1d8e56d87638ad21d8e1e187638d321d8e1b487638a721d8e5e7876383861d8e3dd876397c211a62ec809686cb2f141b2c11506cb04d41b2cbc706cb12941b2c7ab06cb036c1b2c28306cb011c1b2c62f06cb173c1accbf7042101ee38b807b97be01ee034807b8e1601ee5e2807b880e01ee38c807b88ee01ee12e807b822a01ee234807b86b201ee5b3807b86de01ee052807b8c6a01ee03d836586ca1f02234c71908d31c2c234cbc508d3101c234cc7508d301a4234cbc908d311a43b1c2830ec702943b1c0a30ec70dbc3b1ca9917b11a76812869d84d2409a33fd07d0cff176483d45b185e216c63dd85b18eb61e622a8c9cd09eb2a645ba446981b61dda134c9fb04d107c683e81f1955e41ea034c71700d31c2c034cbc500d3101c034c71900d311ac034cbc700d311a4034c1f100d3001c034cbdf00d314bc034c49f00d301a427acbc909eb1ccc27ac25d09eb045427ac55109eb048c27ac53709eb2f3c27ac1c309eb2f8427acba909e914de2038537827e14de1b48537889e14de06e85368aa304542a8c49f0aa3001c2a8c54f0aa30c742a8cbb50aa30da42a8cbcf0aa3070c2a8cbe109eb177427ac85909eb19d42b7446d88be11b62d58570874b1f3c2f042e58632153a034c1f100d32f1c034cbdf00d3127c034c52f00d31c5c034c46900d31c2c034cbc500d3101c034c71900d31334034c54f00d30974034c31d00d30454034c13500d301a4172c37105cb0e0c172c2e5074b113c1d2c2e705c501a65e28069826a01a622c806988ba01a606680698a4201a62958069889e01a603483a581820b921b4c13f06d3192c1b2c44f05cf117c173c0ed0ae10b965e382e5978a0b9606882e5827a0b9614182e5805a0b96317850e852b117c14acc4708b90976385825d978a0976203825d8e32097633f8364848316a4120c5b104dd07c65e381f188d207c638b81f18e1607c65e281f1880e07c663a81f18e3207c612e81f182fe07c614181f1822a07c605281f197be07c609a81f183e209065e482418146090604f824197b209062528241852a0906172824186e20906120821085cb2f1c172c4a505cb1f14172c4c705cb06142964295951e0a563d48295822a0a562348295880e0a5628f82958bee0a5622c829587260a5614a82e587860b9622782e58c960b9604382e5810a0b965e782e58b220b9627a82e58c820b9623882e583a2115a14ac575052b1f2c14acbe1052b2ea41cc41f18e2e07c638c81f18e1607c65e281f1880e07c612e81f182fe07c608a81f197be07c609a81f1850607c65e381f188d207c625281f183e20a561b8829587060a565e48295852a0b961088240852b1c5c14ac719052b1c2c14acbc5052b101c14ac383052b0dc414ac17f052b045414ac135052b0a0c14ac047052b08dc14acbe3052b017414ac5250483011c3174135811e04d609a869c83e32f1c0f8c4a503e304540f8c46903e3101c0f8c46b03e311640f8c45d03e30e4c0f8c3c303e3113c0f8c69903e3023c0f8c64b03e3021c0f8c07f03e3089c0f8cbcf03e307c4120c7c504831904120c241052b17dc14ac237052b09cc14ac551052b0a54172c3a505cb0b94173c36905cd07c626381f1830a14aa0eec1dd03e311b417541e7813e079e0ee81e785d6079e0f881e783ce12822c8ca830b231d8c27b4295813e0a56023829588ba0a5614a859188421646211859183ba16465f1859183e20baa14acbc9052b1ce414ac0a3052b2f6414ac09f052b029414ac469052b116414ac45d052b108414ac5af052b) (q (ReplayFast.packedGroup 6 0xa0a22bc21f08ad107e06b82e28007107c001c41b000709a4001c00305c525565e78955964e1e62222c7390889093607a824c92a31d3c4a8c2f112a32c8c5b9494f97be253e1e8879c922b24545ef466b80fe0b8a15cc29d05730ae4335494d927612fa4a0cbc9128324743c6493f870a116249ecba1101503963ce80e581ca15ba49dc4cb0add24e64ed8bc48a272f84289c01b0a270ea4289c5650a271934289c01d0a2524de6ca89379b2624de359893782a22f3a248c2eb0923124449bc53f0add115e28184579232115a2abc6f30aaf0f842abcef50aaf0eec2abc9210aad24d681c88ed8ab2420200dc3a90037006c2b243e587ca23b2427c491109d248672289218eca390a26acfdb09ab1354490c7291241236646c8f66926701dc499c0810981127624e85e2924b2a34492ca9d124b2f1c492c925126722ec5ef48d991b23d92498ca8d12632a74498cbc712632494498c8bb17bd24be1f8892f882e1172493c3fb08b123e65ec88f98e9a23e2492ca99124b0de45ec4921a076157248fc327123f04ec049474b9c2e1d2e3a58e1490072f84401cb271005247639e891d80d6082235bc06b0d6d0b2e2dd82ca92370aac48341958d3606560ca86568d5b0b1435647cf9d2e1f3e74c87cf8f9e246e3df8bce9233391448cce43122f1d9448bc225179d22ee11d88ba8b830b1c2e0c7510b830adc2e0c5b10b8317045e74915894a1e72489c08304e1244684389118aa61caa46acf6711ab23547b2490f87960e2a486c75112170c1c485cc2b0601242634081918cd20642483c2b706112416052836e92070edc480c41d08b5119e5e784678f66119a47fcbdf11ff0edc47fc5410bf123f62018282846308c417441918cf206460c880fa91f7113c47dc64d11f30fc422e48f790b223de2a18be08933133c24cc4990a4123d629188f58a4223d6267854c91e7095c0aa48f1858e0c22477c48f0a4122e60e388b986de22e63c888b9831e2f920b2c0a702c922de268875e916701ac31b47e5894a2f1a3eacb2709691db620b845e8e1f22dc387c8b90fa9102645c8409916e1db21edc8b908110576459815d8fca057215fc8b3057f1f9415f43af91660ebe3f283ae82271f94089c8b307b500a6014811281bf1f9406f457b8fca1c3a2b3c7e50acd0f9e3f2857a877b1f941de439b8fca0e6e459839a86cf22cc1b343618fca0d82088c11107cd1b2e3f286ca8e4722e439144d5917213521b6c8b306d9157645b855c8ab322dc2ac473591721cd2394c8b90e51101645c840491db22cc70448eb9166382a025c04b1c4d1aae20186ab8d56102a473c79711cf20e43c8440b8816239e2038b6a8d732f1c35cc3270d7312a435ccbd70d7301ac35c447d85be11f65f0847d90b211f623e8bce88d70614235401380262f8a472c64f11cb20543ca48e390e2238e42c830091b72f1446dc3ab0de1233e4a488cf929a1482254cbc7095301bc25448c98476231e1bc88ba918b1d84462c75517c9230e05188c388260a0a0b2c18902c923060358bc2809f00ec027c39f009f013c5f148af915e1d4a45fc71b117f103430ec82f0c3922f626888bd847622ee25285208fd70ac43f5c7eb17950f064e8837d965e2dba014c04b005338b401441118fca0446088837d9b5e0df66d6837d86fa0f02417cfad105f20bc7d748b9a00222e61e79002916f41cc45bc48f20e1012e02588b3978e22ce70088b383ae37fa3f2c7e5178d0f0636583c0903b029440e48ab87a2220a454c8591159229e6af88a781f6358218acf53062b0c547aa42a5854a2f3a452c0f7114b03fc17148a38506228e023817e913f087c5e7489b90aa22b20bcc17917c1155e2c583ac877b0ef42abc0450aad224603f826e91172c9c5e74885803e2f8a441c4030e7d21ee251887987021482439c4a317ad21be552866a8d77365435dc6bb1b2506fe25981bf8f3e06fe0df8798837b06f4437c1c10a7121a6330868090c72f3c431c4b30f311046052835682b7056c13843f987f21046208875690bf151c138485d8f7a1e5242dc61910b71ce41b743d7893e0f5a285c4650a17142c2fc4851843e0a8a427c53f0bf1213683e884d890e41ea3b6cf790edb3e3c3b6cfa50edb1c7c3b6c7210edb3f6c3b6c76d109b1f54426c55d109b3d74426d03b109b1bf4426c729109b1bcc426cfd9109b1b34426c71d109b3ae4426cfa1109b3a84426cf8b109b1a4c426cf73109b3934426cf67109b3d94426c8d90a05212e7e9884b870a3f4224ec49d0251121e243838c90933d9c424cc451ec9210e7a9884386363d5241fcbd1107f0b141824837856e0c12359cd950d671acc6c9442b8de610ae726842b88561b323f9cea11d7110ae3f98eb888534094214d027085310ac214c42905c520d640b883593b61162079cd5f01e703cc6b0482f9f3220be6248f96869b3e641a6cf97069b0d34417c34117c50f5e24a82ea80f32f0c03cc07907ad0a6e14d865c8b6316c45e7429b853612d22a4c54904dd20960528825902e2072411cf6f1f0d2086404882186de207637482829037115c363440f8306103e605817e87af0f5c2f143f787ee103e20782e2901f252440746b58eae04b21bfc6b506fd205e4f3881793ca205e5e2880f88062f62406c7cb0e551ab65e886ad84760c1a1bfc15106ff1ab405bc32f05d1) (ReplayFast.packedGroup 6 0x3e44bfc1ff12ff0b8c4bfc0ed04d925ee31086ea92ef1c2c456496f97be25be25785f892a72a345b9494d91ea25362a6894d989a14a23cdcbe10f3712d43cdcc9b0f35251e265877692632f1c498c23b064d005600a8be291b7274446d490d9786243633086a09217218c485caa50ce923ae11888eb8fca0822472c4b90dd5127e24f864091872edc219447588ea230e20386ea91733e0445cc8491efd20fe41f8bce910f1984443c191110f19041394871939221c65928b6e90b7021c1374261979e0986130885b965a218a421cbe110872bc4421c9f710872ad43cd41418c9605061718141979e05060a0883f964e20fe42c85388da32f7c368c3b70da120865e7882187fe20862b588218c96208634485ee835b12bc10441a7834e06b60d68bc28f432f3c3d0c4b30f430eac3d0c7b10f4332143d044098486102239ec96f178d0da61b48bde8a6f14dc5ef4725910e22e22acc81710410d3e2ac834e8e331564392404b809638f2088c11111d51c4e124877a836b1cf45e541a7834e06d65e281b58e2606d60da8bd0835b1c640d6c1ad17a1079e04c81e688f724345e8428588f62f2209ac285178d022e045813480f701ec5ef43d387a62f820ebc1d7178920264618bc48f5723945e54075847e01d23b8c85b179116462c88bc88d5b1ab45e8474392162f42342c2311011103e2078bc48bcb0924153414f829e0b8a2b0c54705d511fe7c3847f9f1211fe4bd8f8088ab21644c6444b97be112e1e8874284571dc4115c22b0edd0f4e169897686b3160417542df928e0b7e2f28a2085ab12bc16ac3cb0f39090e421824387a62f620ebc70b03af193c3754195832a075e2b08bde832b11540cac19503af075c121cbc90487090c16ac2d505bf2f4416fc23105bf132c16fc45305bf07cc16fc8ef05bf167416fc8070601090e546824285ab065416acbc905ab08c416ac45305ab1ea416ac97f05ab260416ac52305ab048416ac17305ab2f1c16ac64106b1090e11882438996090e3d4824397a2090e17f82438602090e2d0880683e714840f9c6c903e508c63d581f384862f420ebc45503af10fc0ebcb9f03af324c0ebcbb703af2f7c0eb419588aa065621f8195832a07ce5cf81f3992607ce5db81f397be075e26581d797a2075e5f081d7907e075e2f381d78b42075e34481d79792075e4928b6c832b2f7c0cac3d1032b2f0c0cac94d032b06540ebcbd103af1c5c0ebc7a503af0b7c0ebcbe103af0b540ebc871179d06564a6819587a206565e18195879606565eb8195899606562b08195876e065622a8195889606562298195979606564a98195978a06560ca81d78bfa075e5e381d783e6075e5e481d79262075e0eb8231841208c617782318ea208c65b9823196ea08c6342823193ae08c65ec823189a608c60518231918608c60be8231821e1f020ebcbcb03af075c118c47f04630dbc118c0a504630a0c118c5a104631d445b94195978e06564a68195858e06561e88195899606561e7819583e606565e48195926206563a8819596ea065650a8195939206564e981958cae06560ca823083e72f2c0f9c94d03e70f440f9cbc303e7132c0f9c81f03e71d440f9c1f3131f16844c7cb73131f24c45e441f388aa07ca4a9c94d12a7132c4a9c9db12a71d444a9cb7512a724c45e4494d979225361e8894d978625364a689538e1a254e4ed89539796254e4c98953931e254e1e5895397ae254e2658953879e254e22a895388a6254e49889538722254e5ba8953978e254e2ce89538b42254e45d8953860a254e4a98997903e265e4568997970228824a6c993129b263c4a6c4cb129b156c4a6c561129b0edc4a6c0c9129b11544a6c44b129b2f144a6cbc9129b24c44a6cbc7129b25344cbc2b10de925365e2894d929a265e405899797b2265e5e789978556265e3258997814605f24c9c98f1327132c4c9c55b132710fc4c9c44d132716544c9c68913272dcc4c9c9251791263e1e8898f9786263e5e8898f8e2e263e219898f903e2f2a4c6cbe1131b0b7c226481997a2206640c898d90c21eba4c5c4bf17b126263d58989847610ca4c3ca99130f27345b54985870a2616507845892ef150c232404197ee01024abc9571789007e210801f8846007e5e3801f850a007e104801f8422007e3e2801f803e25de033897783ca25de4bb898592be19324c1cbc5130725744c1c81d0f1d25765e2895d984e25764ae84f693031b244bfc7e517bd25f626e897d899214024bdcf7f12f721242ea49799f4625e6216897992b2212a306c1eb0c1b18bc306c3710c190b765f082dd88460b7616e844c92ef2f1c4bbc31d12dd257e5e2895f97c6257e250895e8c1b148c306c45d0c1b13bc306c4ed0c1925d6326844c9207240c4bac67b12eb11644bac45d12eb105c2274973805a153a0cbc423032d25c62b58971886e25c6344844c92df2f144b7c96f12e302644b8c09f12e312844b8c62f12e301742b1496f92da06023c4c78912df32243b9496d873e25b601c896d807625b6033896d809a2f8a448c0871121212e488884b909625ae7ec84d492d32a644b4c9cd16dd259e26488c692cb02943c6496386e211624b0c18102af05040ab495f827a06024aec0a50301256e216895b89aa256e7ec89598e3a25662138959905e3e721bec9cd06f9255e0c08957984e))))) (q (q (q (ReplayFast.packedGroup 6 0x284622c8a11817628465e38a11894a284628f8a118c5e08424b8cbb512e331c44b8c64f12e319644b8c64512e3036c4b8cb6f12e32dac4b8c4cb12e31f7c4b8c7db12e317a44b8cbdf12e325c4508c1a714230a0c508c18314230fd4508c3ff14232844509cbe1142715b42a149c997c2272609f89c8938f19344e34971976a25c62f684328adb25c42b64a11964a284605b8140941f283c508c1ab142317c41844a0f941a283e6388a0f8e2e283e2e88bc8941b2f44506c1ab0609026e7bc809b8e0e135204ac0950137026c153485190a22f3a4dbc4130c491c3e0da870f8ef61c3e638879686270c4c387c1d5007113564df84d59ef213567ba84d59f2213567d284d58e3e13561c384d589aa1c3e38789b79fb226de45c89b694170de44be4a09987e28262a18270940f03cc5e14a059ede28167c3895b937e256a501c3cb14070f3c3b948bf8ce622fa500c11114031fcc500c3151403090c500c9bf1403388c500ce3914033944500c69514033a94500cebd14031b64500c57b1403161c500c3e51403387c500ce3514033934500c69314033a84500ceb914031b34500c3e914031bfc500cf5f14032f3c500cef51403052c500c6f31403037c500c6fd14030ce4500cf5d14030db4500cf751403162c500cf8b14030eb4500cfa714030eec500c38714030cd4500c3cd14033e1c4adcfa312b527fe5e789ff827e17ba4b5c11112d700a44b5c04b12d70c544b5c24312d726fc4b5ce5512d71a5c4b5cea912d73b044b5c3df12d71bec4b5c6e712d738b44b5ce2512d738e44b5ce5112d71a544b5cea512d73af44b5c6e112d71be44b5c70312d73d844b5c72f12d70d9c4b5ce3512d739344b5c69312d73a844b5ceb912d71b6c4b5c6f712d71bfc4b5cf5f12d73de44b5cf8f12d72f1c4b5c8d712d71bcc4b5c6fd12d73d744b5cf7512d73e2c4b5cfa712d70e1c4b5c9fd12d73dbc4b5c82f12d73e1c4b548d7862a235a4fec11113fb012c4fec02913fb26fc4fec24313fb0c544fec58913fb39544fec69713fb3aa44fecec113fb1bec4fec6e713fb1cb44fece2d13fb38944fece3913fb39444fec69513fb3a944fecebd13fb1b844fec6f913fb1c0c4fecf6113fb3ddc4fecf8f13fb1c844fecbc713fb0d9c4fece3513fb39344fec69313fb3a844feceb913fb1b6c4fec6f713fb1bfc4fecf5f13fb3dcc4fecf8b13fb3e9c4fec71f13fb13544fecfd913fb1c744fecfa313fb3e1c4fecf6f13fb3d744fec6fd13fb1bcc46bc58d11af0eb446bc76311af0db42c547cf89661f3e46b88c48053012c014ce5d0051012e088804b9c5a012a18ac7cf1795090e121831597ae0c524fac0db13eb034c2ef49f3841227ce25b83d686f701c4104436b86d60dee1bd8be2822304443f9cdd90fe7069c6eb43b1937e0ec65e583b18f9e0ec675883b19c9a0ec61d983b19d4a0ec675e83b18db20ec637b83b18dfe0ec67af83b18e1e0ec67ae83b18dfa0ec637983b18b160ec636683b187621fca4f8c9f1179525e67c589799ede25e67d389799f0e25e61c3897893e3193c3bb49ef97fa05fa4f6c9110f6d27ae4f189eb8ff620d24f4c4a313d3120c4f4c38113d315c44f4c5b508b5279e32789e781b6279e14189df93be259200ec3a9003b00742b249e58356279620189568d7f1afc5e749df8eb62f224ecc13f13b3192c4ecc44f13b315042b849d59cba1a52424cf7910933e3c424cf9110933dfc424c8491ee5274e75e86d890d32f0c434c15510d1273e0aa89cf915e0ba249ac729126b101449ad03b126927260a489c98c9a272617189c78a8211324b5cfa112d73e744b5c42d12d7109c4b549c5898e271626682ea9387000c22e497b978a25ee4f1897a8233046c08cc11913871c9c4e1c7b713871f2c39549c186de27060e4878e937f3f4c4dfc3851fa126f6471865c937721ec5eb47d597c21f5643587d482eb05d430f41b5836a2f223c2cb710f0b323c5b9478397921e0e11887838f061e163bc87858f0a25024dcc23113731ea417f49b79ede26de38e89b79f1a3e82299c8590a6526d65e889b5974218b241bc83717a126ce5db8b6a93631ea445649af856226be5b989af924a2f224d6c817135b1ba40c046b78d6e2f0a4d5c925072110ae5e7842b9de610ae490842a930326045e149a989ba19024d3c4390b8d22be25c88ae87730ee44cc40138086004e01580128cd72f0c335c1a50cd719ac09649a380fe17ba2bacbe10aeb046c2bac57502f11ec65e787b190aa1ec63d987b1844e1ec616687b09343228c4d0c17f13430234317499d834e26760d984328cd72f14335c4070cd705fc335c45f01eb042c07ac0f50cd50bf60d382fd84620bf24cdc231073103fe31780ff84e203fe13680ff859e03fe07f8be29333107422f410184de04063ab8100888b11145e54997978e265e03781ac93272f1c4c9c32713270dc44c9c3830901263e5e1898f87a21ada4c0c06b0bc525fe40b897f880625fe203897f897a2f62480cba11203070c5f042f585ea2406118890188fa0e623f3c2f50fcf08c43f3c4330fcf1eb43f3cc870fcd230632788c085ef069c17bc2f70f59056e0b2815a892f19644574197826e065e0cd8196878b06941e2c3c5092f19ec24bc3b912010f1622e83c588b20f161e2864c81f3116407cc49701f3116c07cc12901f3) (ReplayFast.packedGroup 6 0x72621981c98732072634881c98d1e072638b81c98e2a072638281c997be072647b81c9978e072618281c98f0a072641581c99062072638781c98f1e072605281c8860b2f7c182c4a5127507265da81c99516072620581c996d607263c281c98fde072614a81c98302072634481c990aa072642b81c990b2072647b81c9839a072622681c997ae072620b81c9929207260e48305894e0c162fc830587860c1640e844e852b1e1414ac82b0f2d0a2e0f0828b95160a2e5e8828b976a0a2e5e4828b8f520a2e5e3828b851a0a2e115828b8c9e0a2e06d828b85160a563ef82958e760a56399829588160a563c2829592ba0a563448295859a0a56238829597be0a562a182958b860a5625282958c8e0a562fc829587962f5a145c64f05172f44145cbb505172a2c145c28b052b0a3414ac22b052b036c14ac5e9052b255c14ac6ab052b132c14acbdf052b150c2b6428d97a20a365da828d98e20a365f0828d85160a365e7828d90b20a361828398851731c4145cbd105172f7c145c22b05172ed4145ca8b0517193c145c0db05172f24145c7a9051710cc145c39905171a44145c68305171c5c145c71505171c14145c28b051b255c146c0a5051b17a4146c9c1051b1f7c146c73b051b1774146c951051b191c146c7c717ad0a2e42c828b90ca0a2e0f0828b97920a2e3d4828b984e0a2e5da828b95160a2e32c828b8c8a0a2e40b828b8d560a2e2b5828b938e0a2e3ef828b95b60a2e592828b96f60a2e5c0828b8b7a0a2e3c8828b85d20a2e3c5828b8c220a2e197828b8cf60a2e123828b853e0a2e363828b91ba0a2e46f8be484572f44115cbb5045731c4115c63904570e64115c7a91791073603781cd861a073614a81cd80720736188864c83930a2c0e4cbd703931e240e4c22b039323440e4c8cb0393234c0e4c92b0393248c0e4c2f103932f940e4c1c9039b0734146c6bd0c150a2e145828d851a08aa182c7a91791078618281e18856078616281e197c207865ce81e197c2078621581e183c21cd65e4873581b61cd6327873583561cd6203873585061cd605287358e6a1fce5e787f38fe626e60da89b98e7626e639989b98bba26e65e489b9951e26e65e389b9937226fe27b89bf896626fe32389bf97ae26fe03789bf92622f7a3f9c42b0fe707843f9cbc90fe72a3c3f9c0db0fe7193c3f9c1ab0fe7101c3f9c2830fe717a43f9c68505fd1cd62158735860a0ada0f0c30503c310ac0f0c1e10e6b2f8416241e19516078621581e18356078632781e181b607865ce81e18e6a07865e781e1964e07862b581e196e6078614181e18fbe07862f481e18d0a078239ac42b0e6b0c1415b469f82fe1a7e361869f827e1a7a215c30508572f44215c639085731c4215cbb508570e64215c7a91791090e1b682428763286c4e9424384860ec218ac315085511fe121847e87cb1fcc1f24557862a155a204c315081326fc204415d862a05763f9815d8486057215fc315057f1fcc15f43af862a0ebe3f983ae82271fcc089439b8fe60e6a1b0c7f306c10ce63f983388017090c00545d584861752391c9bf0e450f3612183cc8dcf26fc39a458984861b9a1d6c315075900a60148589862a16221efc31507bf00a41ef4a23862a3a82510c2431eb9287e4df8fd68097012c72a41118222389250ec04b1cad286e18a8ea494330c547544a1784863d7a50ac2431ec128464df8fd8941f26fc7ed45ed8222388a1b1c4cb0f2d0c162f68305976a0c161b183048bdb17b4507cc71141f2844507cbc9141f284c507ca15141f2f24507ca0f142f26e450bc433142f17c41844a15979228565478a15814a28563448a1596e628563ef8a158d0a28562de81e0942331c4508c64f1423036c508ca11142b101c50ac283142b2f24509c1ab14272f44509c7a9086928462f68a1198e228463278a1181b628464e38a11902e28461418a11835628465e88a11886a28463d48bc891c33d9c470c8e11ec9244e29789138a62244e12e89138c82244e48982e2941f069c507c069060928360e98a0d83aa0baa411c8d51045271e34489c795162dba4b8cbe112e30ffc4b8c9c70cf51afe6ca86bf82961afa186c0850619216e02e82128bdb17b442dc1ab10b717c418445ed941a17b65da85ec903b03d442d45ed97be17b650785ed903a17b620385ed951617b650685ed98e217b632785ed81b617b62f68971814a25c62f48971979225c639d89718e6625c63d48971888625c61cc8971886625c627b897192e228465088a13979e284e47b8a138966284e2e18a138c8e284e3e38bd694232f84508c407142305fc508c13f14232724508c903142314c4508c5190b4d25c6203897182fe25c63d489718e6625c639d897190b225c62ee8971979e25c63e389718d8625c609f897197ae25c622789718c8e25c622c8971804611c22f6c81d0bdb101c2f6ca0d0bdb31c42f6c64f0bdb036c2f6c2830bdb17b421a481d903a25c60d589718be20c2240eca0d103b2a2c40ecbb5103b283c40ecc71103b20744b8c43512e31ea45e4481d92e2207640b881d976a2076638881d8c9e207606d881d903a28461418a1182fe28464518a11813e28462f48a11979228460da8a118fbe28463d48a1192a628461cc8a1189ee28464188a1197be28465e78a118292284609f8a11826e28462278a1188be)) (q (ReplayFast.packedGroup 6 0x171a1c7cbc7071f12941c7c3d3071f13b4167c62f04150aa603782a980e20aa65eb82a982aa195a0edc78503b700040edc64503b719640edcc7103b72f440edc64f03b7036c0edcb8503b72e0c0edcb7d03b72c8c0edcb2503b718040edc7af03b70e640edc2e903b71a440edc68303b71c5c0edc70503b70cbc0edc78b03b72f240edca9903b712f40edc97f03b720940edc28303b71f1c0edc7ed03b7028c0edcbd703b70f0c0edc8d103b71a940edc93f03b711c40edc28503b71e340c9c8b10327064c3c3400197be00065e8800197c200065d0800198e20006327800181b600061678001899600063ef80018002076e11881db8732076e23b81db90b2076e2b481db979e076e1db81db8786076e32581db9792076e0bd81db95321a12000c2cf00032b6c000c7df00032f44000cbe100032e84000cc7100031964000c6450003036c000c42b000300040edc62d03b72c9c0edc37d03b70e3c0edc85903b7069c0edc69103b71a3c0edc71703b715ac0edc2e903b720940edc9e703b71f1c0edc49303b70bc40edcbd703b72bc40edc2b903b717840edc28f0f11000623b80018392000632280018cb20006638800197a2000626580018fbe00065e780019792000621580018c9e000606d80018ad200061e78001876e00061e1800187a20006325800182f60006052800192ca00061b780018f4e00060ed8001978e00060bd80018132000604f8001979e00065d080018416000649d800184b600060f6800184a2000615480018bde00064108001891a00063b480018b0a00060bf8001941a00064b48001834e00060cd80018c0200061bd800185d20006317800190ce000632b800180021f820bdc18302f730b40bd42df97a20b7e5d082df93ae0b7e38b82df890a0b7e43882df85be11f65eb847d879615a2215ca9917910b3e5e882cf97c20b3e5d082cf98e20b3e32c82cf8c8a0b3e06d82cf8f0a0b3e59182cf964a0b3e17482cf859e10ae118842b85fa10ae219842b873210ae348842b8d0610ae38b842b96f610ae5c0842b8f1610ae5e4842b953210ae25e842b92fe10ae2ac842b8f8e10ae238842b91a22f5a167c2cf085712945e342cf83920b3e32282cf8cb20b3e5e882cf97c20b3e5d082cf8f0a0b3e21582cf964e0b3e59282cf85d20b3e32782cf88fa0b3e20582cf859e15b6197856d8d1215b606d856d979e15b65e3856d841615b60ef856d83ca15b60f5856d895a15b60d4856d833615b62b685bd829216f60a185bd827e16f632585bd889e16f631785bd8ad216f61b885bd8a6a16f626f85228adb07ac2b6c1e50adb0a8c2b6c17b0adb17bc2b6c48d0adb12842b6c2510adb19042b6c3710adb15bc288c1210a4112b64ab84ad82fe12b63f684ad826e12b61e184ad92c61282105cbc704170844105cbf704150b3e32782cf97c20b3e59382cf979e0b3e32c82cf8c8a0b3e59282cf85d20b3e19782cf97a20b3e5d082cf98e20b3e06d82cf8c720b3e30082cf87320b3e4ab82cf91460b3e0bf82cf8fda0b3e04f82cf97920b3e04682cf87860b3e22c82cf86e20b3e5e382cf859e12b631784ad932612b65fb85ce88fb2a645e4442b974210ae3c2842b964a10ae4eb842b8e2e10ae242842b936610ae16f842b891e26ea188c8e716d90c1651084d4852b1afc6c941e18a8624ea0e4c1e10393072414ac7eb052b2f4414acbb5052b078414ac1c9052b2f2414ac7eb052b2f4414ac7a9052b0abc14acbcf052b101c14ac655052b31c414ac64f052b036c14aca13052b0e6414acbc9052b1ea414acbc7052b11f414acbdf052b23dc14ac295060b164c182c4a50add0a5642c829597c20a5647b829588aa0a562328295894a0a56288801f89ba007a146c791051b209c3cb41cd921e2f7a0e4c1c9039b0734146cbb5051b2e74146c1ab051b2f84146c5f70c650a2e5ef828b879625ba115cb2f045727345b641cd97be073632c81cd8c8a07360f081cd951607360e481cd855607365e781cd86fa073617481cd978e07360e6822b879e08ae0aa822b932208ae5eb822b871608ae265822b881612b20e6c28b039b07840e6c1c9039b06ac0e6c2ab039b2f1c0e6c645039b19640e6cc71039b2a2c0e6cbcf039b0df40e6c2e9039b08ac0e6c655039b036c0e6c28d039b073414ac3050a8507365e481cd9516073620581cd96d607363c281cd897e07363f781cd852a073641881cd836a073623881cd8f1e073605281cd935a073649481cd925607360e6831197ae0c4652a831191a21dfa146c28d06230c142a1428d8cb20a36322828d95160a361be828d85d20a36638828d97920a363c2828d8fde0a36473828d836a0a36238828d851a0c462fb8632851b31c4146c2f9051b26c4146c68f051b265c146cbd7051b2954146c8d10f110a2e0f0828b83920a2e0d5828b85560a2e5e3828b8c8a0a2e32c828b95160a2e5e7828b86fa0a2e174828b84560a2e5e4828b84620a2e3d4863284572f24115cbcf04572a2c115cbe104572c9c115c80b04571f6c115cadb045708ac145c23b11c508ae5f0822b90c608ae578886e839331c40e4cbd103932ed40e4c1c90457284c5e441c997a207265da81c99516072632a81c998e2072632781c98cb2072632281c981b6072611581c9851a072614581c9979e07261be81c985d207265e481c98f52) (ReplayFast.packedGroup 6 0x14464c68542895b1184256c41d095b105c256c5b5095b15c4256c535095b04bc288400f98e2003e015800f97a2003e01f800f834e003e3f3800f8336003e0d4800f985a003e0ed800f9792003e23b800f9532003e5e7800f8002003e322800f8cb2003e5d0800f976e003e32a800f8c9e003e06d800f82f6003e0a1800f8292003e09f800f889e003e5e3800f846e003e14c800f8b0a003e2c0800f828e003e5b6800f939a003e174800f865e003e325800f8642003e236800f8b8a003e230800f8a7e003e1b8800f97c6003e4b6800f80ba003e18e800f8086003e00782ea88db1084236c5ab08db035c4b64321909e283214ccbc705332f3c14cc0db0533193c14cc17b0533052414cc13f0533113c14cc19b053330b414cc6550533272414cc3d3053308dc14cc50d053313b414cc5bb0533118414cc96d053316d406bc0d70ae1051e28681478b5e118201fc1c9007f2f4401fc1db007f00ac01fcbc9007f11dc01fca99007f193c01fcdaf007f2f3c01fc14b007f1b2c01fc587007f0f9401fcef5007f000401fd0c1007f191401fc659007f10bc01fcba1007f08f401fd0af007f1edc01fc911007f2edc01fd035007f155401fcf2b007f195401fc0db007f0b5c01fc685007f397401fcbc7007f06d401fc237007f3ac401fc2d3007f051c01fc585007f160c01fcb6d007f205c01fc9cd007f05fc01fc7c7007f0ba401fc13f007f0a6401fcbd7007f3dfc01fc32f007f235401fc44f007f0b8c01fce43007f12b401fc45f007f11b401fc96b007f017401fc5ab007f035c01fc339007f1a1c01fc03f064335e4190c011064315942b34147979e051e5d08147976e051e1e98147979e051e28681479206051e4ff82468057193c015cbcf00570724015c00100571914015c65900572f44015c1db00572e84015cbb700571954015c0db00572f24015c4770057051c015c321005715b4015c5bd00571604015c559005700ac2f4c5230bd311042f4c5c50a85173610d8be28057066c015cbc7005713b4015c4ef005716a401545bd833616f604c85bd813e16f65e785bd80020e3a2b6cbcf05a500ae250802b80ba00ae109802b83ce00ae015856d807a15b6097856d824615b62b8856d88a21482190cbc706430264190c09f06432a64190cbcf064315b4190c3210b7b058c2dec137084910e64e6843996da10e6127867c86432f3c190c17f0643205c190cb6d06431a24190c97106430a8c190c5ef064310e4190c0ad06430224190c0830643065c190c3210b7b269c291432181460c86052832189da0c8627783218a9a0c86250832180ba0c8601f832182460c8619085bd8a4216f61c2875c8adb2f3c1694511807a144600682e288732f3c21cc5bb08731c3c21cc5230873092421cc4390a230a84288c5cd0a231234288c53f1419051e23b81479532051e5e7814782f6051e0a181478292051e09b8147827e051e227814785ae051e0d481478a22051e0a3856d8b0a15b62c0856d96da15b64e6856d85d215b6197856d8c9615b62ac856d8ada16f629185bd888216f62e285428adb13b42b6c4ef0adb16a42b6cbe30adb15c42b6c0d7073d156623b85598ab215b6291856d888215b62e2856d8a7e15b65068bc68ab316ec5e341478352051e6168147979e051e0a48147827e051e2278147826e051e0a181479392051e215814789da051e277814797c6051e0a38559873e156606b879c828f02540a3c54d028f04ec0a3c147074114465e782d288fb017423e449389da124e1b8852285af05ec16bc14905af04fc16bc44f05af04dc16bc14305af2a6416bc28305af240c16bc88305af205c16bc67b05af0e1416bc38105af0e0c16bc37105af10e416bcb6d05af0cbc16bc54105af2f5c16bc68905af0ba416bc97105af173416bc24f05af0b5c249c78109272f8c249c8b509270e7c249c5bb178d0a5e22085c483b731c40edcbd103b7036c0edc78503b7076c14bc297092708c4249c2fd09270e64249c83109272f24249ca99092712f4249c82509ed0a5e3c2829783b60a5e59382978d120a5e000829783920a5e327829781b60a5e5e48297897e0a5e4bf8297852e124e14184939146124e04f84858a86121616e8425978e109625284258c1a082a14bcbc7052f129414bcbd1052f180414bc639052f20ac14bc8f7052f10ac14bc70f052f113414bc4dd052f10f414bc441052f15cc14bc5110f89076e3c281db8002076e32281db8cb2076e63881db97a2076e32781db81b6076e5e781db9792076e54c81db897e076e25e81db92fe076e4c381db85d2076e5e381db865e076e0ed829784620a5e17e829793120a5e2ac829793060a5e3e382978fda0a5e34882978d1e0a5e34182978e760a5e3998297859a0a5e5eb829787860a5e1788297930a0a5e22f829791a20a5e3b98297884a0a5e14b878a83b72f240edc97f03b72f3c0edc1db090b1e14242c689090b0004242c64f090b036c242c4850927027c249c0990927124c2b6c19b071d124e06d84938c9e124e00084938f0a124e3448493979e124e0ed84939792124e4bf8493890a124e04c8493813e124e0bf8493826e0e3a013cbc7004f037c013c3e7004f35e4013c3a9004f01ac013c027041112160bd8485850612160a18485826e12160d4838e88fb084c23ec02b008510ae291842b8882))) (q (q (ReplayFast.packedGroup 6 0x1fe2a1807f9af201fe42a807f8af601fe2c3807f87ca01fe03f8147814a051e342814782b2051e2c881478f1e051e72e8147978e051e23881479b26051e41981478516051e758814791c2051e06f81479de6051e7bf82da80ff05ec03fc0f700ff17e403fc43d00ff113c03fc5c500ff263403fc08700ff01fc12041158cb204563228115801e04565e4811595320456115811585d2045616b8115865e04566388115839204565e8811588ee0456490811581ae04561188115800204568608115885e04560ed81159742045611e8115a15e04563db8115922204565db8115a06a04562aa81159e56045632781159b5e045632a811581b6045608a8147828e058e05281638d0a058e0b183318b220cc672e833188e20cc63e383319d620cc647083319efe0cc62a183318d0e0cc62fc83319af20c462bd83118b0e0c461f2831187860c4634c83118c960c466ca83119de60c3606f82db867225aa16bcd5f05af19e46b041479532051e115814785d2051e19781479242051e1188147a06a051e2aa81479b5e051e16b81478506051e7798147902e051e201814787ea051e1ff81478cf6051e7d68147914e051e0ab81478036051e6ca8147877a051e1f381478b0e051e19c814787ca051e72e81478272051e186814797ae051e7bf814791aa051e75889fc827306d418841158cb204563228115801e04565e4811595320456115811585d2045619781159242045606b8115846204560e4811580020456860811597a20456217811583b604565d08115847a045685781158f6e04564888115976e045681a81158aaa045679581158c9e04566d781158caa045606d81159b2604560bd811582fe04563658115814a04563428115902e04561fa811587fe045633d81158b0e04562c881158f1e045672e8115978e04565b68115914e045600d811587ca045623881159d620456422811587ce045647081159de6045619c81158a8604564b5811585163dfa07bc10b01ef04544c640d7801e035e5e880d783b6035e5d080d78002035e32280d78cb2035e0e480d78caa035e32780d781b6035e5e480d79532035e23b80d78456035e17480d7865e035e07b80d78352035e0cd80d78926035e09c80d782f6035e5e380d7852e035e0a380d7807a035e5f180d781ae150a01ec4ef007b150c01ec2db00790a5e2dd82978a460a5e22882938a8617e20a3cbc7028f017410440d7828a035e09e80d7809a035e17180d7889e035e06b803a8273026409ccbc7059d03de00780f7979203de54c80f7845603de0e480f797a203de0ed80f7976e03de00080f79e5603de07b8139828e04e604f8139813204e60b18139884a022e09c808a828f07240a3cbd1028f3cac0a3c645028f19640a3c001028f076c0a3c00f028f2f240a3ca99028f08ac0a3c0f7028f24840a3ce5d028f0ba40a3c32f028f43040a3c42f028f2e840a3c23d028f42bc0a3c7b7028f24440a3cbb7028f40d40a3c555028f193c0a3cdaf028f19540a3c0db028f0b5c0a3c283028f3bcc0a3c403028f0fd40a3c3ff028f19ec0a3cfad028f055c0a3c8a7028f006c0a3cd95028f0ef40a3c3e7028f161c0a3c339028f0f940a3cbc7028f051c149cbd705273dfc149c8d505273ac44fe41478906051e2dd830c81ef11dc07bc92101ef430407bc42f01ef2e8407bc23d01ef42bc07bc7b701ef244407bcbb701ef40d407bc55501ef193c07bcdaf01ef195407bc0db01ef364c07bc17b01ef103c07bc17f01ef027c07bc09901ef3eb407bc81701ef0fd407bc3ff01ef2f1c07bcb6d01ef229c07bc68901ef009c07bc33901ef03dc0a3cef3028f051c149c48305270f2c149c381052721ec149c9e9052701bc149c4dd052713b4149c5bb0527116c149c1210527084c149c42303cd051e7bf814797ae051e32781479b5e051e6c981478d96051e2c3814787ca051e72e81478cb2051e322814785d2051e46a81479d6227f207bc54301ef0b741c7403f82f200fe29f82ea807b0a5c291402b8dfa2882007c1c9001f0004007d0c1001f1914007c659001f31c4007cbd1001f10bc007c1db001f2e84007c23d001f42bc007c7b7001f2444007cbb7001f3cac007c64f001f36bc007c655001f036c007cbcf001f3bd4007c02b001f08c4007cbc9001f2a64007c477001f00fc007c1a7001f30b4007c1a5001f066c007c7e7001f1eb4007c00f007b029401ec159007b1e3c01ece5d007b2f1c01eceb1007b00f407bc58501ef2db407bc9cd01ef0ba407bc0f7028f0a4c0a3c147066310f4198c5c50a850a4e22082938b8a150a0a3c461028f16ac2fc40f78b0603de0a580f78d9603de2c380f787ca03de5e380f7846e03de05180f79f5a03de6bc80f7a06a03de2aa80f789da03de0a380f7894203de1e180f7879603de22780f7914e03de5eb80f79efe03de00d80f7801a03de46a80f786c203de4fe80f79c8603de14980f7819603da01ec237007b2a6401ec685007b1cec01ec1b5007b056401ec19b007b30b401ec851007b0a8c01ec917007b1b1c01ec331007b0bac01ec4ad007b171c01ec43d007b108401ec441007b128401ec52b007b017401ec123007b048401ec03d0a230e84288c00d0c9912b611b84ad953212b634284ad836a12b60cd84ad985a12b628684ad89da12b625084ad80ba12b62568511887a) (ReplayFast.packedGroup 6 0xba40c9c78503272a640c9cc7103272c8c0c9cb8303272df40c9cb8503270e640c9c7af03271a0c0c9c78b032723440c9c951032711c40c9c8b103270c3c0c9c965032723a40c9422d84ee08b6246803e83271e140c9ca9903272f440c9cb8303272df40c9cb8503271ebc0c9c68303271c140c9c78b032723440c9c6a50327064c4a8402198e2008632a80219792008654c8021800200865e7802183b6008616d80219d62008632780219b5e00860a580218d9600862c3802187ca0086088802192fe008671680219c72008632c80218c8a00864c3802185d2008616b80218392008623b8021804e008619c802186ce008671a80219ca600864ea80219436008675e8021814600867d6802182ce008604c8021813e008606d8021897e00860b1802197ae008646a80219efe008679580219dea008601480219cba008650e80218d2e008650c80219d82008637d80218b1200863968021978e00860aa8021a06a008625e8021885e00868608021a10e00865f080218e4e008634e8021845a008612080218cfe00864a8802191a200865788021a15e00863db80218e5600864b580219c8a008672180218ed200863ac802180420c161058305870a0c164a1830592960c16291830588ba0c16060830584d20c1631783058f160c1619187e080431b2c010c58700430f94010c111004338b4010ce3900432874010c69700432864010cec100431b84010c6f900431c0c010ca1500430d9c010ce3500432f1c010cbd700431d8c010c20900430db4010c5fd004301ac010c021060b0f8c182c775060b35e4182c3a9060b1a4c182c923060b044c182ca23060b3e64182c3ad060b3ae4182c6db060b1634182c6f7060b1bcc182c6ff060b1bf4182ca170609090611682418cb2090632282418caa09065e48241930e090617482418392090623b824192fe09060ed82418002090606d8241897e09060b18241a06a090216dc73305b7259416dc1d90f2d090632c82418c8a09065f082418d3a090632782419b5e090632a824185ae09060e4824188ee09065e782418296090601382418672090605182419f5a09065eb824191aa09067bf82418d9609062c3824187ca090672e82419d62090677a82419e5609062178241a18209068438241800e090685782418f8a090648c824193fa0462116cbe1045b1964116c645045b1a74116c1c9045b10bc116c727045b193c116cdaf045b1954116cbc9045b261c116c2e9045b0b5c116c477045b2f3c116c97f045b052c116c1db045b009c116c339045b0004116cbc7045b036c116c4bf045b058c116cbd7045b2354116cf7f045b40d4116c6cb045b161c116c3e5045b3974116ceb1045b3bd4116cf2b045b4304116d087045b074c116c1d5045b1f2c116d0af045b1edc116c72b045b25ac116c9190269076e32c81db8c8a076e5e481db930e076e17481db81b6076e32a81db8392076e00081db97a2076e63881db88ee076e25f81db92fe076e3c281db8d12076e0b181db97ae076e46a81db9efe076e79581db9dea076e5e781db9d62076e01481db9cba076e32781db9b5e076e0a581db8d96076e2c381db87ca076e08881db9c5a076e71c81db943a076e34b81db9432076e76081db8df6076e2c481db8e5a076e5e381db82aa076e16b81dba06a076e25e81db885e076e86081dba10e076e4ab81db834e076e0d281db8352076e0cd81db8886076e30081db9af2076e3d381db8f46076e31c81db81be076e19c81db86ce076e71a81db9ca6076e4ea81db9436076e75e81db8dc2076e37c81db8e06076e50a81db9eee076e7c781db83b608b65c2822d892608b6215822d89ba08b6278822d89de08b62dd822d848208b63e2822d824608b61cf822d807208b65f1822d8bfa08b6154822d861608b6336822d845a0b6e11782db8ce20b6e5f282db92860b6e3c982db92461dd2120cbd104831b24120c441048326342a141db9c5a076e5e381db8cb2076e32281db85d2076e46a81db9cba076e75881db9e56076e5f081db8e4e076e34e81db9032076e5bf81db9d96076e83e81db8ec6076e36c81db86da076e37b81db87c6076e37f81db8d26076e50b81db9446076e7b981db9d72076e7c581db8d9a076e7d381db8de6076e1c381db8dfa076e51081db9ede076e7c381db92b6076e39581db8f6e42ba0b1c48302c721ec0b1c7c702c705cc0b1c16702c72f1c0b1c06f02c70c4c049415981be0ce208acba1022b2c9c3c2400197be00060008115894a2f1a000c001022b04540acc23b178d045600081158356045608a82fe828f205c0a3c40b028f32845b64115822a051e00081478356051e18481479276051e12d820a822b000408ac1ab022b04540a3cbe1098504560008115835604565d081158f0a04565938115979e241a000cbdf0001035e07b844e801f3914007c4571c850006000800f801e035e23b80d79276150a03fce4d00ff0f8c03fce4300ff0db403fc76b0e95003e000800f8aaa003e322800f8cb2003e638800f8392003e5e8800f885e003e795800fa182003e327800f9b5e003e06d800f83b6003e5db800f9742003e81a800f847a003e857800f8f6e003e488800f801e01fe06b807f846201fe5e4807f953201fe490807f88ee01fe115807f85d201fe16b807f822a01fe0d3807f834a01fe3f3807f8f5a)) (q (ReplayFast.packedGroup 6 0xee3db803b922200ee010803b92ae00ee0d2803b835200ee0cd803b9af200ee01e803b81be00ee5f1803b867200ee1b3803b9c6a00ee726803b8d2600ee511803b9d7200ee36d803b91ae00ee1f5803b87d200ee381803b8dfe00ee50a803b942e00ee424803b9ee600ee390803b9f1600ee7d3803b92b600ee38f803b9f0e00ee425803b9ede00ee38e803b944200ee7d0803b8dfa00ee7cb803b87c200ee028803b875200ee3b183ae80432f84010c54300430a4c010c437089900560e4801597a200565e4801588ee005654c80159e56005621780158002005686080158c9e00566d780158caa005632c80158c8a00565e780159dea00560a580158d96005675880159cba00562c3801587ca00560108015974200565db801597c2005611e8015a06a005685780158aaa00563db80159222005600a803b814a00ee04f803b813200ee051803b82e200ee0b3803b8f8e00ee5eb803b9efe00ee21c803b85d200ee16b803b91aa00ee013803b867200ee4b5803b9c8600ee1408484802b2f4400ac021002b2e8400acbe1002b072400ac655002b036c00ac0ab002b2f5c00ac0db002b195400ac1c9002b2f4400ac021002b2e8400acbe1002b191400ac659002b31c400ac001002b2f2400acbb7002b02ac00acf7f002b430400ac42f002b08f400ad0af002b1edc00ac911002b11dc00ac493002b155400ad035002b193c00acdaf002b2f3c00ac14b002b1b2c00ac587002b0f9400ace5d002b3ac400acef5002b2a6400acf2b002b013c00ac957002b069400ac1a9002b066c00acd79002b090400ac1db002b088c00ac2e9002b001400ac9cd002b2db400ac015007700ec03fc33900ff037c03fc8a700ff0f0c149403b9f5a00ee127803b9d6200ee088803b9c5a00ee71c803b9ca200ee34a803b943600ee75e803b939a00ee488803b953200ee4b5803b80fe00ee7b3803b8e7600ee458803b861e00ee4748780802b2f1c00ac493002b231c00ac379002b0d4400ac94d002b148c00ac1d3002b13bc00ac123002b005401d41db9c86076e14081da848302ac120cf7f04831b2c120c58704830f94120c111048338b4120ce3904832f1c120c91104831554120ceb104832a64120c00704830754120c1230483073c120ce5104831a54120ca1b04833af4120c22304830ba4120c00504832734120cb6d048308b4120cfad048301fc120c3390483037c120c8a704830f0c120c53504830c741d0422d86f21262111c6cb0447161c111c3e504470b5c111c8d50619073e72281cf9c86058e11185cc82472f1c23e404f81b6013e32a804f8392013e5e8804f8042013e5d0804f97c2013e322804f8cb2013e638804f8002013e5e4804f976e013e055804f9efe013e327804f9b5e013e5e7804f8296013e365804f8b0e013e1f2804f8222013e716804f9c72013e5e3804fa182013e217804f847a013e857804f8f6e013e488804f88ee013e249804f8aaa013e81a804f9cba013e758804f9dea013e54c804f9e56013e40b804f8806013e1fa804f87fe013e5b6804f9f5a013e453804f82c6013e003804f83aa013e0b4804f8672013e1b3804f9c6a013e729804f93aa013e50d804f9d7a013e03f804f85d2013e197804f8426013e33d804f9c8a013e721804f84ee013e10d804f809e048e09181cf8a42073e2238292809f00e4027c03b009f019c027c081009f065c027407f9d6201fe014807f822201fe716807f9c7201fe50e807f8d2e01fe50c807f9d8201fe37d807f8b1201fe370807f8df201fe381807f942a01fe397807f86ce01fe71a807f9ca601fe488807f8fc601fe595807f80fe073e46c81cf8a06073e23881cf85e2073e3cb81cf839e08b63da822d9c2e08b6765824280ff00a403fc11100ff38b403fce3900ff287403fc69700ff286403fcec100ff1bec03fc58900ff1b8403fc6f900ff1c0c03fca1500ff1cbc03fc73100ff0d9c03fce3500ff244403fc9fd00ff3ddc03fce4500ff3e3c03fcfa500ff1c7c03fc84b00ff1c7403fcfa100ff3e2c03fcf7300ff285c03fc6ff00ff1bdc03fc6d900ff1b6c03fcecb00ff3ae403fc07f03271a4c511416987ce05a600d816991fe19ea0b1ca9902c7205c0b1cb6d02c71a240b1c3f502c70ffc0b1c8a702c7100c0b1cfad02c705a40b1cbe102c702ac0b1cf7f02c72f1c0b1c55502c740d40b1c14b02c71b2c0b1c58702c70f940b1ce5d02c73ac40b1c1630327064c116c1db045b084c116c2e9045b093c116cb2b045b1e04116c8b1045b22d4116c039045b01ac116cd79045b037c116c339045b27f4116c8d9045b0bc4116c32b045b15341e942138d96084e2c3821387ca084e197821391aa084e33d821392d6084e00d821387ce0ce20edcbe103b708b47224193870a064e46781938a46064e481819382e6064e2a6819389b2064e00c819389b6064e01d819386520c920b1cbc702c72f840b1c5bb07a502ae5e380ab890602ae03780ab89ba02ae27280ab8b7602ae18980ab808602ae055821280430004010cc7100430724010cbc9004311dc010ca9900431954010c0db00431e14010c4bf004325fc010c6890043058c010cbd70043076c010c09f00430264010c16700430b6c010c0210327064c242422d9c8608b610f822c8327028c0c9c0a50327261c0c9c645032705540c9c6590327) (q (ReplayFast.packedGroup 6 0x8625880218f66008633080219022008657c8470803f150c00fcbc7003f129400fc785003f25fc00fc689003f119400fc01f089900360068bc8802b3e2c502400d802a0036857800d97a2003654c800d807a003681a800d8002003672e800d8392003623b800d885e0036860800da10e0036327800d9b5e003632c800d8c8a00365e3800d804e003649e800d845600365f0800d847a0036174800d8aa600363db800d8e56003600680219de6008649080219e5600867588021809e00861e58292801b2f44006c93d001b2f84006c237001b11dc006c64f001b036c006c279001b309c006c27d001b0a1c006c021001b150c006c465001b1134006c50d001b13b4006c423001b105c006c03b001b255c006c459001b240c006c4a1001b0f0c006c00d00ff2294065403b97c20142013cc71004f0054013c231004f2f44013ca99004f00f4013c64f004f1964013c645004f036c013cbcf004f009c01dcbe100772e8401dc14700771e1401dc987007710cc01dc44300770e6401dcb2300770ba401dc69100771a0c01dc95700771f1c01dcb7b00772e0401dc68500772f5c01dc78b0077234423840278392009e217802798e2009e00a80278462009e03f8027847a009e5e880279532009e01e8027a06a009e00080279cba009e23b80279e56009e86080278c9e009e6d780278caa009e06d8027a15e009e01d80278f6e009e00280278fc6009e4e680279222009e5b680278d12009e1278027804e026e04d8161814a0586051816182ce058633e81618f8e2f5a04dcbcf0137255c04dc1a701371f9c02840278aaa009e77a8027979e009e75880278052009e71680278296009e36580278b0e009e1f280278222009e71c8027943a009e34b80279432009e76080278df6009e2c480278806009e1ff80279f5a009e453802782d2009e19c802786ce009e71a80279ca6009e4ea80279436009e75e80278dc2009e37c80278e06009e50a8027804e026e716809b978e026e726809b8d26026e511809b9d72026e36d809b91ae026e37b809b8de6026e37f809b8dfa026e50b809b9442026a013ce43004f09dc013407f97a201fe5d0807f8f0a01fe5c283988077196401dc64500770ba401dd0af0077000401dcbcf00773ac401dc14b00773bd401dcbd100772a6401dc03d007740d401dc0150077397401dcc710077072401dc47700773cac01dc42f0077430401dc64f007736bc01dc6550077036c01dc23d00771edc01dc911007700ec03fc17100ff059c03fc68500ff1f1c03fc1b500ff058403fc07f009d05863e3816197ae058646a81619efe058616b81618aaa05866d781618d9605862c3816187ca058681a81619cba05860b081db8446076e4b581db9af2076e19c81db929e076e1e881db87ce076e29a81db88be076e00d864c82c32f1c0b0c23702c3390c0b0c28102c3150c0b0c3d302c30b740b0c4ed02c315bc055c12f0e7900ee23b803b807602ae1e5829280ff390c03fc28100ff391403fce4300ff246403fc27700ff087c01f403b85d200ee5eb803b9efe00ee860803ba15e00ee217803b847a00ee3db803b922200ee2aa803b9b5e00ee5e7803b829600ee758803b9dea00ee5e8803b953200ee01e803ba06a00ee72e803b9e5600ee01d807f92ae01fe0d3807f834a01fe3f3807f9af201fe111807f9c8601fe14080518a8601461498051887a113201dd0c1007742bc01dc42f007708f401dc7b70077244401dc2d70077155401dcbcf0077052c01dceb100773bd401dcbd100772a6401dc03d007740d401dcf2b0077205c01dc21300772db401dce4300771a2401dc277004f150c013c293004f10dc226401597a200565e480159532005601e8015a06a005632c80158c8a005600a80278456009e174802785ae009e49e802797c2009e2aa80278392009e2178027847a009e490802788ee009e79580278002009e86080278c9e009e6d780278caa009e06d80278076009e7798027a15e009e02880278f6e009e0b0802782e2009e0b380279222009e72e80279b26009e3e380278d96009e013807f97ae01fe7bf807f8b0e01fe19c807f91aa01fe1f2807f9d6225aa028c65900a31914028c2e900a3193c028c65500a3036c028cbd100a324f4028cbe100a34304028c42f00a308f4028d0af00a31edc028c91100a302ac028cef300a340d4028c92100a311dc028cf2b00a336bc028ceb100a33974027cbd7009f2354027cf7f009f0b5c027c32f009f1554027c543009f0a4c027c687009f35e4027c223009f0c446c9403b97a200ee54c803b807a00ee23b803b927a00ee5f0803b84f200ee143803b9cba00ee010803b8076013e04f804f8132013e0b3848480772f4401dca99007711dc01dcbc70077008401dc03d007740d401dc93d00772f8401dc921007700ec027c957009f10ac027c297009f13743e2403d93ae26ca010c93d004100ee116803b9f5a00ee5e3803b83aa00ee091803b845600ee174803b97c200ee055803b97ae00ee46a803b9efe00ee795803b9d6200ee025803b8d2e00ee50c803b9d8200ee014803b9c5a00ee6d7803b829600ee365803b8b0e00ee1f2803b822200ee71c803b9ca200ee34a803b943600ee75e803b8dc200ee1f6803b8b1200ee396803b85ae00ee249803b8aaa00ee217803b847a00ee860803ba15e) (ReplayFast.packedGroup 6 0x1b0c016c137005b04fc016c9d9005b079c016c44f005b00b41fe42438d0a090e31a898880672f44019c23100671a14019c6350f5900b6019802d805a083a091c17b0247048c121c14317c5088e38d8a1e842715e4109c6c50427101c109c28304271f1c109c17f042714dc109c69f04270294109cbd7042722d4109c0c7042724fc3ae41db8492076e2bc81db9532076e20381db97a2076e0ed82139076084e416821392ca084e31a821382f6084e1418213936a084e3d68213826e084e0a182138352084e118838e83b70b4c0edc57903b727fc0edc5ef03b705240edc44f0525051e00081478b42051e5ef80cb8a8615ba006cb2f0aa1000632780018cb20006322800181b60006000800d801a032e3ef80cb8fb6032e5ef80cb8196051e0a381db88ee076e0ed821397be084e49d8213978e084e11d8213803e084e12d820a83b70aac0edcbcf03b72f840edcb2703b72f240edca9903b706ac0edcbdf03b72b6c0edc4cb03b72e840edc83f03b721640edc79d03b724ec0edc24103b719d40edc56b03b71a640edc95503b7218c0edc3cf03b70f2c0edc2e903b706040edc76103b7210c0edc29b03b70ae40edc28f03b72f5c0edc0a503b727e40edc78903b70dbc0edc5f50b95051e006814797be051e23b814797be0782065cbc901974304065c00d019742bc065c1c901972f7c065c42f0197032c0a3c727028f1edc0a3cbd1028f2f840a3cba1028f132c0a3c659028f19140a3ca99028f11dc0a3c2df028f40d40a3c241028f0ba40a3cbdf028f132c0a3cc71028f2f440a3c477028f15a40a3c3d1028f35e40a3c3cb028f3dfc0a3cbd7028f0edc0a3c3c3028f009c0a3cba1028f19640a3c645028f1a740a3cf2b028f3ac40a3cadb028f1f6c0a3c7df028f421c0a3c64f028f36bc0a3c0db028f2f1c0a3ce2d028f1d8c0a3c93b028f076c0a3cecb028f084c0a3cbcf028f3bcc0a3c14704472484111c9df04473974111c67f0447088c39542139cba084a120cb2512d1084e79582138c9e084e6d782138d96084e2c3821387ca084e08882139c72084e50e82139c3e084e71a82139ca6084e1da82139432084e76082138052084e4ea82139436084e75e82138dc2084e1f682138b12084e36c821387d6084e3818213942a084e397821397a2084e5d082138cb2084e32282138d3a084e843821398e2084e06d821385ae084e46a821381be084e7bb82138672084e7c7821386da084e1f182138d26084e51182139d72084e366821387d2084e2ab82138dfe084e37e8213942e084e51082139ee6084e7b782139f16084e7c382139f4e084e1c3821382e2084e4ad82139dea084e3958213936a084e59382138cfe084e0d382138ad6084e4ef895683b72f440edc26703b721840edc99b041505c684381718d9a05c637981718dfa05c651081719ede05c67c381719f4605c64ac817192b605c62168171942205c63958171941e05c63948171a0fa05c683d8171a07605c612c81718e3205c62818171a07205c62c58171880a05c61d68171943e05c61dd8171917e05c619a85d482d327b411e41678dee059e08c840882c30c641754147979e051e5d0814790b2051e5938147907e051e30081478ad6258208cc6ff142d032e00680cb97be032e5e380cb894a026a00acbd7002b3dfc00ac31f002902ae38b88c281372f7c04dc543127501fe5eb807f9efe01fe46a8978809f1294480400d801a2f7a00fc23b0e850036000800da18200360e4800d8caa0036638800d8c9e003632c800d8c8a003606d800d801a007e0d5801f8556007e5e7801f9792007e72e801f9532007e115801f85d2007e00f804f97c2013e34e804f927a013e405804f828e013e5cf804f8f8e013e81a804f97ae013e7bf804f9e5a013e5e7804f9242013e758804f9de6013e5e3804f8476013e3a1804f978e013e252804f8476013e105804f816a013e217804f8e4e013e857804f8f6e013e197804f8356013e843804f9b5e013e161804f84b6013e0ef804f8bf2013e343804f8ade013e1e1804f9af2013e013804f8446013e395804f8232013e83e804fa0f6013e3e5804f826a013e27980aa803f0aac00fcbcf003f2f2400fca99003f08ac00fc2e9003f06ac00fcbc7003f08ec00fc633003f2f1c00fc23b003f129400fc20b003f38b400fc555003f0aac00fcef3003f3ac400fc029003f397400fcbc9003f2f3c00fc921003f012c00fc697003f286400fcec1003f1bec00fc2d7003f0cbc00fca99003f08ac00fc1ab003f10bc00fd0c1003f36bc00fc2f3003f045400fc03d003f08f400fd035003f150c00fc763003f07bc00fc5ed003f38e400fce51003f1a5400fca1b003f3af400fc6e1003f1be400fc00b003f007c027c88d009f42bc027c5f9009f1a1c027c7b7009f0f0c027cd79009f15ec027c587009f0f94027ce1f009f38d4027ce4d009f1a4c027ca23009f3ae4027c6db009f1bdc027c34b009f2854027c027009f037c027c339009f235c027c6f3009f0cf4027ca17009f013c03fc28b00ff3de403fc33b00ff2f5c03fcf7f00ff1c1c03fcf8f00ff288403fc8d500ff3dd44bc404f979e013e490804f85ae013e06f804f8672013e1b6804f8b16013e1d6804f9d62013e1dd804f875e013e765804f8a26013e3d9804f8042013e0038260804f3654013c1571b25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1465f0805191fe01460d380518a86014640080518fea014614980518136014602881e78f2e079e38781e7879e079e1e181e7887a079e2c181e78cae079e17181e78fd2079e03881e789da079e0098524809f2f84027c543009f013c0f3c29303cf01440f3c43d03cf09ec0f3c7e903cf28240f3c1df06a5055e000815797b2055e638815797a2055e5e781578146055e06d81578c9e055e201815792ae055e5e4815782ae07265da8a1282af2f840abc22d02af11dc0abc94d02af046c0ed403f979e00fe01f82a4823f2f1c08fc4b7023f0b8408fc11f02af07f409a4147975622a201fc24705c500965f08025899a0096263803e80032f7c000cbc700030004012c0db004b00940a3c64f028f07240a3c23b028f11dc0a3c14702af13340abc4c703b5051e0d581478562051e11d81478612051e1058147880e051e1418147813e051e45d814786e22682053c0a70f2102b65e780ad8c9602b200bc4ed002f0dc429540118aca00461d480118022005e00b8be2826f0f3409bcf8d026f11fc091cfa7024500ce5eb8033909200ce84380338aa600ce39580339eea00ce26a803380fe00ca091c38712b5032e64387ac816f2f1c05bc493016f148c05bc5bb016f13bc05bc123016f128405bc1e710b502b615280ad815a0a8a054cd930153009c054c6bf016d029e636877c80671f8c1744025806600965e4802597be00965e88025800200962038025804a029e5f080a79742029e05380a9953202a65e380a998e202a632780a981b602a605480cb8462032e11b80cb847e032e4c480cb85fa032e12180cb8732032e38b80cb8c6a032e45180cb82fe032e0da80cb90b2032e04580cb979e032e36180cb827e032e22780cb88b2032e1b880cb8942032e31780cb80ba143a054cbd101530004054c40701530094054cbe10153029c054cbc701530724054cc710153193c054c0db015302a4065c52101970e0c065c3710197032c09bcbcf026f26d409bc1a7026f1c5c09bc8a3026f05fc09bc08b059d032e20380cb978e032e10580cb83ca032e0f580cb819604de0cd81378c5e04de2508137828605ea065c283019705fc065c137094102a600080a9899a02a626381da814f0724053c001014f2f44053c025014f2f84053cba1014f31c4053c2af014f1694053c5a1014f2f3c053cbc9014f2164053c399014f08c4053c529014f2f7c053c231014f2f3c053cb27014f2164053cba1014f029c054c79901531de4054c75b01531e5c054cadb0153176404b40a7978e029e3dd80a7812e029e10580a789d6029e2ec80a789c6029e0ef80a7800e0baa012c025006711dc5ef402d814e00b605482a6804b2f24012cbdf004b0094016cbcf005b2f1c016c147005b0004016c407005b2f44016cc71005b193c016c0db005b00b4019c2310067150c019c03301972624065c2fd01970bd4065c399019713f4065c069019705fc065c859019703dc065c98d0197032c0abc46502af10740abc4dd122500ce638803397a200ce0198157804a055e01681578a86055e5e38157828e055e0008157880e055e327815781b6055e5a581579742055e2b781578b2a055e47f815782ae083e0bf820f834e083e3f3805082af14c40abc52f02af055c107c227041f14e4107c639041f03dc107c575122500b6012802d979e00b65e3802d828e00b6000802d839200b6638802d8c9e00b606d802d841e00b6294802d8a4200b626e802d8b7600b60168213842e084e10982338f8a08ce4b98208842f101c10bcbd1042f18d410bc283042f1ebc10bc451042f23dc10bc7c5042f14bc2b9402d800200b60e4802d841e00b601682138a5e093a016c02d178d083e000820f899a083e26381db826a1f12016cbd1009d00965e38025828e0096000802598e20096327802581b60096012802d97be00b62bc802d953200b6203802d97a200b601681db8b4e076e29881db83b6083e4c4820f85fa083e38b869e83b715e40edc40703b72f440edcba103b72edc0edc69f03b7069c0edc7e7007500b6203802d97a200b62ce802d8a2e00b601681db9312076e17e81db8e2e076e0bf81db827e240a016c579005b2f44016cb63005b2e84016cbb7005b00b40edc1a703b71f9c01d402d8d86084a012cbdf004b0724012c001004b00cc012c147004b1954012cc71004b193c012c1db004b06d4012c025005b15e4016c407005b169c016c52f049d00962638025899a00962ce8025892600965e3802581b600960168025835200960cd8025804a083e04c820f83ce083e107821780ba085e5f1821789de085e291821788a215a2012c02d004b066c012c1a9004b2f1c012c17b004b009410bc123042f050c10bc291042f0a2410bc4ef042f077411941db8f2e026a019c7db00671f5c019c14700672a64019c00100670724019cc710067193c019c0db0067076c019cbcf006700cc10bcbdf042f085c130c52f04c316741274033846200ce1468032849f2f1c127c20b049f26a429442178a8615ba0edcbdf03b5009620380258af200962d38025899a00962638025805a00960cd8025835200965e3802582f600960a48025827e00960a1802593b20096227802583ba00961fe80258ae2009629f8025938a00965068025841e00960918025804a085e10b81d0805b2f1c016c407005b0a0c016c17f005b) (ReplayFast.packedGroup 6 0xf0c02ccbe100b3042c02cc0f500b316dc0a0404f8462013e180804f8f52013e3f2804f92ce013e11681da80772f2401dc04f007700ec02cc15700b3000402ccbd900b32f4402ccc7100b32f1c02cc059015f1c5c057c13f015f231c057cbb7131101665e380598caa0166000805997b201665e880598c9e0166638805981b6016602c80af8f5202be057815f855e057e5e7815f976a13f202ccbd900b3104c02ccbd100b3028c02cc8c700b30de402cc23100b317ac02cc05500b3069c02cc1fd00b31eb402cc6a700b3215402ccbcf00b30abc02cc9c9136d01565ec8055814601561bc80558c3e015618c80558a0201561ab8055817e01560c380558bd601564638055847e015611b805583020156441805591f2015622e80558116015602a8059889e016607a805983ba01665f18059810a016602e80598086016602c815f82be28320abc03b02af00040abc4d117b104fe0cd8bd0815f2f44057c1c91011013e000804f8076013e32a804f98e2013e327804f8cb2013e322804f81b6013e5e3804f809e02be11880af97b202be20980af97a202be05180af815e04fe5f0813f83fa04fe4ab813f830204fe5e7813f828e04fe045813f979204fe0ab813f86f204fe11f813f89a204fe1ab813f8a0204fe09f820f80aa083e05f862e828f1c5c0a341fd97a207f60d381fd8196110a09fcbd9027f028c09fc379027f17ac09fc181027f220c09fc8f9027f117409fc44f027f03d409fc08704e502be5e380af809e02be5ec80af882602be05180af827e02be05781fd82ae2f22057c543015f08c4057c0af03fb0a4c0fec56f03fb0f0c0fec1fd041f2024107c181041f164c107c89112e907f60d381fd83fa1eb2057c543015f0804057c207015f0814057c271015f09ac057c043015f00e4057c083015f02bc107c317041f1934107c3ef07ad07f62a181fd852607f647f81fd8ade07f621e81fd87de07f64c681fd8aee244a09fc543027f2f1c09fcbd9027f282c09fc379027f129409fc4d1027f17ac09fc357027f187c09fc501027f1a1c09fc8ff027f15bc09fc319027f16ec09fc913027f190409fc25d027f001409fc10f027f143c09fc191027f060409fc1a70551013e5ec804f8826013e5e8804f8146013e5e3804f809e04fe5e4813f82ae04fe5f0813f827e066e38b85d082af2f440abc7a902af2ea40abca1302af0e640abc9570f9104fe5e3813f97b204fe027813f882604fe5e8813f814604fe5da813f979204fe509813f86f206a2027c4a5116d00ee32a803b800200ee638803b8c9e00ee06d803b809e00ee0cd803b80762f1a09ccd5f027306446b0403b97a200ee118803b821a00ee5f0803b815600ee5ec803b880600ee051803b807604e642a81398f5a04e61cc8139834e04e64ab8139830204e6045813986f204e611b8139847e04e627f8139910604e64818139884204e634c8139810a04e64af8139844e04e602e8139969204e65a38139968a04e609c8042815702ac5e8403b97b200ee051803b846200ee086803b97c200ee23b803b832a00ea07bc0f702ad00ee23b803a821b04fc5e8403b97b200ee1bc803b880600ee5f0803b8a8600ee149803b8ade00ee0d4803b8076043621e810d8b8a04362a1810d97b204361bc810d8a0e04361a9810d86ae04360ef810d821a07f613881fd8496113a0d4c543035306040d4c8911205066e0cd8bc8832b150c0cac293032b06542b7419b809e066e5e8819b8002066e5ec819b8146066e638819b8c9e066e06d819b8236066e5da819b8f52066e1cc819b8886066e27e819b90b2066e47b819b97c2066e201819b8302066e07b819b978e055e4488157889e055e2528292827f2e8429d411b978e046e23b811b8002046e5ec811b845a046e4b381da816f2f6405bc051016f0d5c05bc527016f187c05bc187016f0c640ed40518992014626781da809f2f3c027cbd1009f0004027cbd9009f028c027cc71009f193c027c0db009f100c027c957009f013c028cba100a32f24028c2fd00a30724028c7e500a308b4028cbc700a3259c0ed404f979e013e32a804f8002013e5ec804f8146013e06d804f8c9e013e201804f92ae013e5e8804f98e2013e027805180a202de17e80b7976e02de5e780b78c9e02de32a80b7800202de5ec80b7880602de06d80b78c4a02de09f80b797c202de0a480b7889e02de1bc80b788c202de32680b7814602de2f580b7899202de28a80b792ae02de0cd80b7978e02de14c80b7846e02de190846c80a32f84028cbc900a32f3c028c40300a3028c028c95700a3066c028c1a900a32f44028c1c900a308b4028c47700a30de4028c94d00a3046c05b404f98e2013e5e7804f9792013e32a804f8002013e5ec804f8146013e06d804f8c9e013e201804f92ae013e0d2804f8336013e0d4804f82ae013e5e8804f85fa013e0d3804f8462013e3d6804f88ee013e5e3804f846e013e027805083cf00a40f3c6cb03cf161c0f3c3e503cf04440f3ce3903cf28740f3c69703cf28640f3cec103cf1bec0f3c58903cf3de40f3c70703cf037c0f3c33903cf0d9c0f3ce3503cf0db40f3c3e303cf1a4c0f3ca2303cf3ae40f3c6cd03cf1bcc0f3c6fd03cf28840f3cf7503cf13540f3cf9103cf3e640f3cf9703cf04dc0f3c34103cf0cd40f3c01103cf0eec0f3c1130759)) (q (ReplayFast.packedGroup 6 0xa4c5ef415b933e125a08bc11702b5068626584ba80eb068403a41fd83fa2f420bdc17b17890aa6118837a832f0b640cb42a389960e8a14dc61f05370c6c3a9429990b207f214bd025052f000c813429189c20baa146cf8f051b21247c0426184c20a361af866285131c7c50742878e062852091cf87024509f625b827d93e609f61eb813484f720541e342798c8209e642f82ea84ef19e417441599cba05665e48159862a05662ab815982960562136cd5f04db3584136c2d704db19a417440458ace011602283e6828f1ea40a3426b81e21522134c72104d30e1c134c82f1f4907265ec81c99f5e07220cac69d032909861e6826188fe09867c682619f4609867ce826192b2098638d82619422098650f8934849f0294127c817049f1ba44ab424b97a2092e38b824b903e1742050c54704b901d6050807484872f44121c81309f1050672e8141979205061f18140846719c433240c38f22030e41c877a80432f0c010c0c30041089e05289ac842f1f0c141421386ea084e1c4844c80430efc01040a98d7602a2107cb2716e907f61cc81fd98ea1e920f7cbd903df3ebc0f7c34d09a907762c383e483930d1c26a41a9834e1e920cdc695076105660ac836c832b256c0cac82305d105860d3816183461eba0afc21f05d5055e03581578416055e131812a82831a4c0a0ca2302833ae40b8413d8ed2390a08fcbc7023f01ac08f411b97c2046e2c183d281ef275c27a40b3855602ce44589ae813b09243cb408d813a02365f1808d828618a201ec489007b14a401ecbd9007b123c01e406780ce2f1a042c3f50ed9019e320856280c7077c0bc405f87ca017e2c3805f87ba017e6d7805f8d66037a02ac71d1421010619c836c80772f7c01dc4a5129d008635a8bc280032f7c000c03b00030004010cbd90043028c010c64f0043036c010c0410043017c010cbe10043008402ac03b00ab30ec02acbcf00ab2c9c02ac03b00ab008402ac2ef00ab0154031cbc700c726bc031c4a500c7082c031c93b04b5017e01d805f80420b1202ac05500bf008402fc03b00bf2e7402fcbe10589015601d80558042015600080558c9e015606d805597b20156051805580820156177805597b20156201805586f20156051804f978e013e25280b68077013c01dc03b00ab008402acbd100ab18e402acc7100ab0e6402ac7a91791013e01d804f976a2f4201dc03b009f0084027cbd1009f31c4027c2f5023500ee5e8803b976e00ee5d0803b978e00ee000803b97b200ee1bc803b880600ee5f0803b804200ee32a803b814600ee638803b8c9e00ee06d803b941600ee252803b809e00ee0d3803b92ae00ee0c0803b910600ee27f803b872600ee481803b80aa00ee033803b979e00ee046803b878600ee2dc803b884200ee07a803b8076017e043805f899e017e059805f847e017e0ee805f82ae017e0da805f9276017e255826c809f2f44027c021009f31c4027c7e7023501362f28bce808306ac47e403b814600ee02f803b80c600ee0a2803b809a00ee09e803b85c600ee18b803b808225b2010cbc9004300ec010c1ab00432f1c010c085004303dc010c04f004300ec010c141004308ec010c00100432f64010c0a30043036c010c64f0043255c010cbcf00430604010cc7100431964010c64500431d0c010c7a900432154010c89b0043119c010c71700430ba4010cbcf00432154010c46700431ecc010c88300431a64010c83f00431ec4010cbe100431294010c20b0043026c010cbcf00432154010c02103dd0506000814188062f62042c03b010b06ac042cbc7010b03dc042c04f010b00ec042c001010b2f64042c0a3010b193c042c659010b1914042c0db010b08ec042c743010b0c24042c2ab010b2f3c042c855010b02140a0cbe10283100c0a0c1810283119c0a0c2e902832bd40a0c7d50283200c0a0c2691009021611d80858caa0216000808597b20216327808581b602160338085894a0652033c4a500cf028c033c88300cf100c033c37900cf0f0c033c8fb00cf0604033c52300cf0214033c5bb00cf13bc033c04300cf019c0ab40f7807603de07b8141976a05020abc18102af022c0abc45d02af240c0abc42102af02140abc95f02af01740214141978e050611d874281ef000407bcbd901ef00ec07bcbc701ef08ec07bc4a501ef259c07bc22d03b502be08580af91220b8a02cc56f00b303242fc404f978e013e000804f815e013e06d804f8c9e013e01d804f98e2013e00f804f97b2013e464804f8356013e027805981460166201805993ca01665e78059850601660c0805985f201665da805981ee016638b805997b201662018059814601661bc805988ee016602c814186ae050630f81418a5a05060f6814183be05060c38160815f2f1c057c03b015f007c057c001015f2f64057c03b015f06ac057c04f015f028c057c0db015f193c057c9e5015f2f3c057c403015f0a0c057c181015f31c4057c2f9015f02bc0a0cbb5028303dc0a0c7170283036c0a0c64f028300040a0cbd90283028c0a0c03b028306ac0a0c9e5028305045e740f7915a03de29980f791ee03de07b8be0828313240a0c4cf0283190402c40af92ce02be11680af88ee02be32080af80b202be0a380af832a2f8202cc37900b3100c02cc18100b3220c02cc1a900b30e4c02cc45d00b3) (ReplayFast.packedGroup 6 0x14602e80519796014640f8051979e01461558051827e01461e18051876e01461e88051976a01463d48051879601465eb80518732014631c805195ba014656d8051899601461e78051800201461d98051951a01460da80518e6601460fe805182d601460b6805181a201463e08051800a01460288105849604162ee8105894a041649d81058a9604162e4810588ba04161c281058a32041628f81059596041610881058412041652a810584a204160388105805e041623881058d0204162a781058012221a028c73300a32b6c028ca8d00a30b24028c24b00a32c8c028cb7f00a31294028c2f100a32b2c028c64700a32f64028c10500a3146c028424b97c2092e252809a83fb2f2c0fec73303fb01740fec81f03fb0aac0fec13f03fb0f0c0fecbb503fb1ea40fec43303fb0f2c0fecbd703fb135c0fec2af03fb2b740fecadb03fb0ecc0feca8d03fb07f4125cb6f049715ac125c2cf04970ef4125c0a304972f64125c4a50497026c125c93b04972f84125c54b04971774125c6470497197c125c4710497000c125c02308b907f65e581fd8e6607f602e81fd976a07f640f81fd8f5207f615581fd879607f65eb81fd89ae07f61cc81fd95b607f61d981fd951a07f616481fd849607f617881fd80f207f65bf81fd959607f632381fd901e07f203cc05d00f30f2c03ccbd700f32f8403cc54300f10b2625382c994aa0b2604d82c988e20b265918be084970b34125c2c904972574125c80f159501e63448079979601e63998079903e01e615580798f5201e65da8079873201e631c807989ae01e602e8079876601e6546807980f2092e2e1824b889a092e178824b8c8e092e21b81fd97b207f605183bc80f31a2403cc2cd00f3113403cc43712b901765ef805d978e017602e807997ae01e61d9807983fa01e65e1807980f2034a0fec24b03fb01740fecbd703fb12bc0fec1fd0703132c1c5424b9796092e02e824b97ae092e1d9824b976a092e5e7824b8556092e1258381871e0e063558381870211621c7c05d071f2f5c1c7c4af071f132c2b4421b97c2086e593890a80bb129402ec3a900b907a62fa81e880bb0ecc02ecbcb00bb2ed402eca8d00bb0ed402ec33b00bb1aac02ec45f00bb116402ec81f00bb000402ec7a900bb129402ec1fd00bb2f3c02ec05d04370abc10dc77704371cec10dc7330437034410dc0dd0437193410dc37904372f8410dcbd90437177410dc64712a107f654681fd8f5207f65da81fd878e07f615881fd871e07f65f0829280bb02ec02ecbcb00bb2ed402eca8d00bb1aac02ec81f00bb000402ec3b300bb1ea402ecbcf00bb309c02ec2ab00bb0abc02ec3bd00bb1ddc02ec79500bb142402ec1fd00bb2dcc02ec06d00bb06d402ec73b00bb092402ec95d00bb18e402ec68900bb0a7c02ec09900bb028c02ec51f00bb0c9c02ec6c700bb086c02ecbd900bb01741e6c647079b2f8c1e6caa50f990f1e1a085f8877b2f2c1dec81f077b0aac1dec50912ad0cee5e5833b903e0cee000833b84960cee38b833b85620cee155833b93620cee5b9833b86762f3a1dac6b707671ea41d9cbb507672f2c1d9cc2b0767110c1d9c81f076706945e143af8cc20ebe1d7890c87631a841d7cc6906ed0ea6265879c8747295417843a191ee1152186c30d17850e7e4ee815a873709245e7433b90561e52071c6cb01c70774071ce1f01c738d4071c39b01c7064c071ceb901c7044c071c3ad01c71634071c6f301c700ac071c3bb01c70cd4071c33b01c70c8c071ce5301c70b64071cebd01c71b64071c6f701c70464071cf7501c70f34071cf8d01c73e8c071c2df01c73b04071c6df01c71be4071c28701c700a4071c6e501c71624071cf7901c71c1c071cf8f01c709a4071c00f01c50a765eb829d8ede0a763b9829d91620a7614e84b2871f2e744054389976a254a1c3c403070f2f641c3cbb5070f2a2c2b5433197be0cc61db83318bf20cc6076845e85ab0b545ef415d88be057622a815d87a20cc2074c40701d31b2c074c02701d32664074c3b901d303a40aecd7902bb357c2bd40e3909a038e0ae80e381c61caa126c231049b0bd4126c53b04990dee174837b8ca2273a1bac0690b4d0db60018366837f2f3c0dfc8d5037f23640dfc1bf05d105a60b4842e847b08f421743698e4e10ba1b3cb2706cf216425a436192ee0d8647884d68173084405cc209017302e4442424d849a0a921afce5105bd0d4670f8110869712445ef42e1965e2db2071c67305c102b60bc80ad81c602b21a0c8f703f90cf628f833d8a36187a19dc3cd08fd0ce63e78339919a12ca198c1fd178505a60b48be0829b1b2c0a6c57b029b36540a6cd93029b0534453432b82e6024a186c0610bc50b8618682e186560b8681d82e187b60b8611182e18c3a0b82197c3d907a90a4626f829197c60a46274829083930b8c0e4c42903910cae391855c86531b9c2ae42e1881a287a16fca1d05c1012e02582de864b287416f4111822238ea191c1111c710c862f68e38863b0ce41b3431386c20db2188c33b14410c3e2168a0e861b109c508430b86962852182c33d142d0b861da8a1885bf1a5c50c42db8766286a16cc69514350b5e1ee83e4811b02345e242cf902e260a0a4c14906d10b0e0a48536857319ac5e241f783ee22ba13dc27b1795007e00f8bd08527))) (q (q (ReplayFast.packedGroup 6 0x8ec045c20b01170c24045c25b0bf1017629d805d97c20a4a01fc051007f00fc02ecbb500bb1aac02ec02300bb1ea402ecbcf00bb0174045c1b5011702cc045c08b013f08ec1b0408b88b2022e252808b88be022e05d808b8116027e06e809f97fa027e0be809f8c960cc2045c4a5011705fc045c8a301170a0c045c08b013f027c05ac23b016b082c05ac327016b0c2405ac0b5090102ce3d480b3976a02ce26b80b380a202ce01f80b38d5602ce01180b38f5202ce5e580b3979e02ce22c80b388be02ce05d80b3800202ce05980d181ba034606880d797fa035e32680d78f2a035e0be80d797c2035e1c180d78492035e04580d78286035e32580d78486035e07680fe81671164059c4a50167117c059c0bb016705fc059c8a301670a0c059c08b0167027c059c51f0167082c317405d9796017601f805d80021dda028cbc700a3014402ec3d11785014602e80518046014602880b3827e02ce0a380b397c202ce11d84c280a32f2c028c05d00a300fc028c02300a32a34028c7a900a32ed4028c6ab00a302cc028c1b500a31cec028c05101af035c082c8ad020b25dc082c705020b1c54082c105028b0edc0a2c0cd028b05f40a2c283028b022c0a2c7c1028b05140b5c6f502d724c40b5c37102d70e0c0b5c2c1090104161e5810597ae041605281058146041627b810597b204163b081058966041619c81059292041652a81058c8e04160f48a0281af18e406bc23b061101461db8051807e01465da80518d56014602e8051804601463d480518732014629d805189fa01461a0805189ae014631c805181ae01464f7805081af224406b40b3979602ce01f80b380021dda02ecbcf00bb00fc02ec02300bb1ea402ecbb500bb1aac02ec3d100bb0edc02ec3c300bb2f0c02ec05d01671424059c23b06c101e60e38079979e01e612480798fe201e60dd807990ea01e61d380798a7a21da02ec64b00bb1fb402ec05117f900fe3d4803f976a00fe21a803f807e017603c8bc6807f2f1c01fc03f00bb2f2c02ec3d100bb041402ec05d01671294059c4cb016705ac2b7405d80ba02ca0b5c8f702d71f640b5cadb02d72ed40b5c1e1043504165e58105978604160008105807e0416252810595b6041626581058ade04162a581058a8a04163dd810583c20e92059cbc701672ed4059c7a9016700fc059c53b01672f84059c4a5013501e62658914807f00fc03ccbc700f3132c03cc4a50ad100fe3d4803f976a00fe21a803f807e01e61e88bc2807f2f3c01fc03f00bb2f1c02ec02300bb08ec483403f979e00fe011803f8f5200fe5da803f873200fe26b803f8c7200fe1db803f878600fe325803f80a200fe5fe803f8fda00fe1c3803f87ea00fe344803e80a3060c028c17d00a30fd43e0402397be008e02e8023804601461e88bc280472f1c011cbcb0047207c011c00100470174011c3b300472a34011c7a900472ed4011c02300a30edc028c3c300a3014403cc079016705ac059c2b101670bcc059c9af016702cc082cb6b020b1e54082c689020b2f84082c839020b181c082c5e7020b041427b416b976a05ae3d4816b979605ae000816b903e05ae011816b80a205ae03c816b873205ae14c816b868205ae5f0816b8f2a05ae31c816b80ba05ae1e1816b876e05ae1d9816b951a05ae3d4816b976a05ae415816b904e05ae1c4816b96ea05ae27b816b8b3205ae1d08105882e041605781058f82089a03ccbcb00f31ecc3ca405180ba01465e58051976a01465468051867601461e5805197ae01461db80518d56014640f8051800201461d980518f5201465e78051855e01463bb805196e601460da80518e760146399805180a201e62ee807992a201e625280798c8e01e65ec8079814601e61bc8079877a01e623780798f8201e63a680798a3601e6267807989921f12028c68900a31ea4028cbcb00a3207c028cbb500a30aac028c39900a318e4028c73b00a30174028c3c300a32f84028c07900a3150c028c0d112e9008e5da80239796008e265802395b6008e011805180a204163998105820a05ae5f0816b964e05ae42c816a820b11dc04d4051804601465e5805195b601462658051903e01460008051951a01463d48051976a01463c88051831a014602881058a8a04164138105820a05b65f0816b8bba05ae2528096820b11dc04d405190721512011cbcb00472b74011cadb00470174011c3cf0047207c011c00100470ecc011ca8d00471ea4011cbb500472f3c011cc2700470aac011c43300470e64011c13f00470714011c3cb00471c54011c63900472f5c011c3c300470144011c36f00471e44011c54500470294011c18f0047078c011c1d900470924011c105004705b4011c24b00471774011c4a50047026c011c93b0047152c011c547004705ac011c65f0047000c011c45d00470e14011c02303fb0e8c565416b97ae05ae5e7816b8d1205ae166816b853e05ae178816b843e05ae112816b94aa05ae323816b85d605ae565816b97b205ae267816b870a05ae4a2816b8c3e05ae5f2816b863605ae2fa87f8820b0294082c05d020b2ed4082cbcb020b207c082c7a9020b0aac082c3cb020b2f5c082c399020b0abc082cc27020b2b6c082c3b3020b2a34082c227020b0ef4082cb6f020b100c082c2cd020b2f64082c24b020b0bc4082cb7f0c8d) (ReplayFast.packedGroup 6 0xb5c06bce1f01af0d4406bc29701af3dfc06bcbd701af0f3c06bc00101af3bd406bceb101af40d406bc02301af421c06bcecb01af035c082c403020b38b4082c105022b1cac08ac015022b262408ac637022b259c13e410586f204165e48105909a041633f8105845a041626781058e66041611881058a8a04160ec81058f2204163be81059532041605281058c3e0c6206bcf2b01af397406bc32501af3b0406bc6df01af1be406bc28701af2f0c06bc81f01af2f2406bc0e501af0f0c06bc29701af0f3c06bd03501af041406bc7af01af10cc06bc86701af1e9c06bce2d01af38d406b41059e56041672e8105864a041676081058dbe041637c8105850e04165e18105903e04165e4810581ca041638581058e2a041638281059b5e041602081059c6e035e72980d78336035a072c7a301cb21941cc40d78052035e37280d78b12035e39780d79cba035e5e480d797b2035e7d680d79532035e12080d781da035e04f80d782ce035e39580d7a0fa035e83d80d78cfe035e12c80d78e8e035e3998284802b35e400acbc3002b1c2c00ac715002b1c1400acdaf002b3bd400ace5d002b2f3c00ac14b002b1b2c00ac0df002b0b5c00ac323002b0c9400acec1002b1b7c00ac6f9002b0a1c00acbd7002b0c7400ace35002b394c00ac2d9002b3af400ac6d9002b1bdc00ac119002b212400acf7f002b010400ac3e3002b064c00aceb9002b1b3400ac6f3002b00ac00acf75002b3e2c00acfa7002b00a400ac6e5002b162400ac72f002b09a400acbc9002b280400ac01501af04f472240b397b202ce54c80b3978602ce38580b393c602ce31080b384aa0eba057cbcb015f02bc059c1a5016722ac059cbd9016702cc06bc11501af2f8406bcbc701af18fc06bc98f01af2f2c06bcbc701af000406bc0d701cb1ddc072c1b501cb1e0c072c06b01cb24c41cc40b387a20ea2057cbc9015f008c057cbcb015f2f0c057c001015f207c057cbc7015f0394057c97f015f1e54057c7b3015f0414057cbd9015f0de4057c0a3015f02dc057c231015f0bd4057c2fd015f2624057c23b015f03fc057c883015f0e4c057c45d015f1c2c057c10d015f0f0c057c0af01672f84059c0b30301041675881059792041649081059cba041602581059d8204160148105979604165e18105903e0416000810581ca04163ca81058f66041676581058dbe04161f681059c5a04165e381058ec6041619081059ca2041616c81059d7a041636c810587d6041600581058f7a04164bf81059af204168608105a06a041601181059532041606b810586fa041608a81058f0a041625e81058b1e0416300810597c2041611e81059082041641e810593ba04166d781058f8e04162aa81059de604166ca810584da0416174810597ae04167bf81058dee0416365810581be041602f810591aa041618581058082041618e81058e5a04167bb81059c6e04162c581059f1e041618a8105875a04161828105877604167b981058622041603f81058f6e42ba072cbcb01cb2f0c072cbc701cb008c072cadd01cb0ea4072c93b01cb0f0c072c54b01cb23dc072c60101cb0394082cbd9020b100c082c379020b1174082c0ff020b1224082c5b5020b0db45f040ff846203fe11d834081cb2f2c072c4cb01cb039407fc3a901ff0f0c07fc02701ff1b2c07fc93b01ff23dc07fc60101ff152c07fc3cf01ff2f0c07fcbc701ff0b5407fcbc901ff38b407fd0af01ff2b7407fcd7901ff3ac407fc92101ff397407fc04b01ff3b0407fc02901ff430407fd03501ff2a6407fc37d01ff09b407fc0df01ff017c07fc32301ff394407fc2d901ff3af407fc6e101ff0fb407fc09b01ff2f8407fc36901ff2c9c07fc36701ff1edc07fc68b01ff15ac07fc00301ff36bc07fc45d01ff0c7407fc38501ff38d407fce4d01ff064c07fceb901ff1b6c07fc3eb01ff002c07fcbcb01ff24ec07fc54b01ff2f0c07fc81f01ff23dc07fc09b01ff178407fcbe101ff0d9c07fc1f501ff2c9c07fcadd01ff000407fcbd701ff027c07fcf7f01ff38b407fcadb01ff2f2407fc92101ff397407fceb101ff008c07fd08701ff1d8c07fc04101ff162c07fc3ad01ff163407fc3e901ff0c2c07fc72f01ff03fc082c23b020b246c082cef3020b06fc082c6f3020b3ddc082c305020b3e3c082cf73020b09a4082cf8b020b3e9c082c105027f09ec09fc545027f3b2c09fc7bd027f1eec09fc3bb027f19fc09fc311027f06543954105836a04163ec8105864e04163cc810590c604160388105851e0a7207fcb2701ff2f2407fca9901ff2b7407fcbc301ff207c07fc10d01ff1ebc07fc7a301ff1e9c07fc70501ff2f9407fc8c501ff184407fc78d01ff06d407fc7d901ff0aa407fc85301ff06dc34040ed8fc603b604f836481af23dc06bc93b01af1e5406bc82b0f09008e0118bc881a32e045f040b591ee1cda059c5f31205027e5e1809f8466027e2fa868081170ec45e1405d879e1a6a028c68900a315e45b9403f95e20ba2011cbdf00472f2c011c023007f2f1c01fc81f007f2f0c01fc61b007f069435b40238f52008e5da8023886a008e5e3802380a2008e35b8023804600fe5da803f807e017609f805d8e2e01764d8805d8c72017611d8308807f014401fc023007f1ea401fcbb5007f129401fc03f00bb0174045c4a50117)) (q (ReplayFast.packedGroup 6 0xfac0a3c00b028f0c2c0a3c72f028f1ef40a3cbd9028f3eb40a3ca99028f00cc0a3c02b028f0c540a3c159028f21040a3cdaf028f278c5b64107978e041e5e18107903e041e4508106827b075409e4145835605162fb8145857a05161558308827f00a409fcef5027f1b9409fcbcf027f052c09fc6cb027f037c09fc2d7027f0c8c09fc325027f3b0409fc6df027f1be409fc00b027f0a1c09fc72f027f0c7409fce35027f394c09fc2d9027f3af409fc6d9027f1bdc09fc119027f2124500413d899e0b9208acba1022b2f8404d41078c6e24c2082cbc7020b2f0c082c543020b0824082c2d3020b01c4082c90904dd03965e180e58bf6039638a869a815f05f4057c17b015f0fd43e0406f925e1f02017c02f00df0694037c8ab00df2f64037c0af00df2f2c037c06f01cb1e14072cbc901cb12f4072c58f01cb2f1c072c0e5020b207c4c740e5834a039645580e597b2039654c80e5978e03961e880e592fe039622c80e586e2039622f80e5979e039606980e592ae03960728105846e04163428105836a041603581058266041628780918122041601b84a081cb2f2c072c97f01cb2f3c072c1a501cb034c072c24f01cb1a24072c8ab01cb2f64072ca9901cb2f1c072c3d101cb1164072c37101cb0e0c072c45f01cb038c072c77701cb1e5c072c00101cb0924072c30d01cb04b4072c09101cb17e4072c0e5020b2504082c163020b013412f40e5834a03965e580e592fe03962fc80e588be039606980e5825a039604880e5979e03965e380e588b203961b880e58706039661380e5928203960b180e5853e097a071cbc701c706d4071c06b064d01be1e883a8805f02bc017cbcf005f2f1c017c02f00df06ac037c23b123500be5e5802f81ca00be5e1802f903e00be5e4802f800200be3bb802f92fe00be057802f979e00be037802f97b200be051802f804600be1bc802f978e00be5e5802f903e00be05b802f846200be17e802f8a1200be198802f88de00be4ab802f8f8200be47c802f820e00be264802f899e00be1ad802f8c8200be017852481af1c2c06bc92f01af1f040c0406f979601be5e1806f800201be40f806f81ca01be5e4806f978e01be4bf806f8eee01be0da806f81ae01be03780e38f8e038e17e820881af2f2c06bcbc301af2f2406bc10501af2f8406bc00101af039406bc78501af0da406bc0af01af035c071c98701c712f4071c9dd01c7163c071cdaf01c738b4071cbc701c72f3c071c14b01c73bd4071c02301c73cac071ceb101c73974071c6cb01c70774071c32301c70c94071cec101c735e4071cbc301c709b4071c0df01c70c74071ce3501c7394c071c2d901c73af4071c6e101c71be4071c28701c700a4071c6fb01c71624071cf7f01c71cbc071c81f01c71ddc071c79501c7072c071cbc901c71cec071c95101c72f5c071c8d901c73ddc071cf8f01c709a4071c1b501c74304071d03501c71d8c071c04101c70f8c071c19301c73ae4071c6db01c71bdc071c11901c73dcc071cf8b01c73e9c071c0e3022b0aa408ac399022b090c08acb81022b42bc08acecb022b409c08a40e39786038e5e480e3888a038e3ca80e39d62038e071813d9d9604f6106886881c73974071c6cb01c70774071c32301c70c94071cec101c735e4071cbc301c709b4071c0df01c70c74071ce3501c7394c071c2d901c73af4071c6e101c71be4071c28701c73ddc071cf8f01c70104071c3e301c7064c071ceb901c71b6c071c6f701c70464071cf7301c73e2c071cfa701c700a4071c6fb01c71624071c72f01c709a4071cbc901c74304071d03501c7421c071c6cd01c71bcc071c02b01c73dbc071cf8701c73e8c071c30f01c704f4071c15501c742bc071c56901c70704071c7b701c71594071c14101c7038c09fc535052d04f6860813d8d0204f60dd813d8d3a04f6857811582e21eda082c0af020b0394082c29301af2f2406bcbcb01af12f406bc9dd01af261c06bcbc301af000406bc81f01af2f1c06bc77701af1cec06bc1b501af430406bc3cb01af041406bcbe101af0da406bc11501af23ac06bc24301ad04561e58115879e04565e581159786045640f811580020456860811580e2045634081158cc2035e85780d781ae1eda082c3cf020b2f24082cbcb020b261c082cbc3020b12f4082c9dd020b1e14082c689020b163c082c001020b207c082cbc7020b25fc082cbcf020b1e54082c249020b1ddc082c1b5020b041408ac231022b0bd408ac2fd022b08dc08ac23f022b0e6408acb85022b0f0c08ac3b7022b092408ac543022b0b7408ac3d3022b1fd408ac271022b263408ac4ed022b07ac08ac417022b193408ac7c112bd04165e3810597860416193810580e20416340810583760416330810585d2041633c81058a860416169826e81cb2f2c072c4cb01cb2f1c072c2d501cb24ec072c3a901cb42bc072cadd01cb2b6c072c0af01cb2f3c072d0c101cb026c072cbe101cb0da4072c7b701cb0394082c1ab020b08ec48d40e5879e03965e480e5979603965e180e5903e039600080e581ae039613380e58486039611880e58b9e039610880e580e203960da80e58d0203963fe854481af2f2c06bcbc301af207c06bcbc901af039406bcf2b01af1d8c06bcbcf01af052c06bc6cb01af35e406bc3c301af04e406bc0df01af) (q (ReplayFast.packedGroup 6 0x3e210800f8942010a005c02f00172e84005cbe100172f2c005cbc300170004005c81f00170454005c79500172f1c005c01d00172f3c005c2490017002c007c00f002b0a4c00acbc3002b0cb400acbcf002b2f2c00ac81f002b000400ac3b7002b0f2c00ac64b002b2f5c00ac39f002b2f6400ac379002b0054037c08b0ff9003e196800f9796003e40f800f8002003e5f0800f8046003e2a1800f8526003e169800f8ade003e1e7800f876e003e1e5800f84e2003e325800f97ae003e0ef800f873e003e5ec800f8806003e1bc800f8146003e47a800f86a6003e00a800f82360402005c023001700bc005cba100172f84005cbcb00172f0c005c0010017207c005d0c100172f24005c11500171ddc005cbc700170074005cbcf00171e54005c249001706d4005d0af001705a4005ceb10017002c007c00f00df0a4c037c37900df2f3c037c14500df2f2c037c1b500df2f0c037c81f00df0004037c3cf00df0edc037c3c300df0f2c037c64b00df2f5c037c01500df022c037c63700df1fc4037c8eb0f5900560518015880600560d380d6801f1554007d035001f150c007c293001f0164007c3cf001f0f2c00a400b8046002e017800b9742002e5f0800ba182002e5e4800b822a002e00e800b847a002e857800b8f6e002e0b4800b8526002e72e800b9796002e5e1800b903e002e000800b8f2a002e5e7800b8492002e77a800b8eee002e0da800b9742002e5f0800b8aaa002e758800ba06a002e011800b879e002e1e1800b8796002e5eb800b802a002e106800b8166002e6d7800b8052002e716800b8296002e365800b9af2002e5e1800b8cee002e06f800b85ae002e191800b864a002e760800b8df6002e18e800b9c6a002e729800b85b2002e75e800b8dc2002e37c800b8016003e7bf800f9f5a003e5ec800f9796003e39d800f836a003e5e3800f903e003e000800f8aaa003e81a800f8a86003e3b1800f8ffa003e2b7800f820e003e020800f8d02003e795800f87c6003e038800f850e003e0c9800f8412003e292800f8e5e003e75c800f847e003e0f5800f84ca003e36d800f832e003e37b800f8232003e019800f8056003e379800f8b1a003e1d6800f8b16003e007806f839e01be0908016802b3dfc00acbd7002b397400acbcf002b38b400acbc7002b2f2c00acbc3002b207c00ac001002b35e400acecb002b041400ac543002b1d8c00ac2d3002b04e400ac23b002b09bc00acf2b002b064400ac6a1002b1c2c00ac01500df36bc037c13f00df3914037c7591c8500765e5801d979200765e1801d8002007640f801da1820076017801d822a00763bb801d8e7600760da801d9c5a00765e3801d8f2a00760e5801d888a00766bc801d9742007611e801da15e00763db801d804600760b4801d97c20076758801d91fe00762a1801d852600763b1801d851600762b7801d80b200761e7801d97ae00767bf801d804e0076083801d9e56007600e806f873e01be5ec806f880601be1bc806f814601be05b806f846201be037807f891e01fe5af829a80df2f2c037c39f00df2f64037c37900df3cac037ce5d00df1ecc037c14d00df009c037cecb00df2484037c81f00df1554037d03500df04dc037cdaf00df01fc037c84100df20b4037c83b00df192c037cb6d00df1eb4037c4f700df069c037c06f044d04de385813793c204de3d6813790562db203fc32100ff0d7c03fcec100ff1b7c03fce5100ff0b6403fcebd00ff1b6403fc3eb00ff0a1c03fcef300ff1bdc03fc11900ff212403fcfaf00ff2f6403fc02900ff0fb403fc00b00ff1cbc03fc1dd00ff387c03fce3500ff0c5403fc16700ff00ac03fc34700ff3dd403fc13700ff072403fc8a700ff006c15f401d92420076716801d978e00765e5801d8f6600763b1801d864200761af801d9d820076014801d9d96007636f801d87da0076728801d9cba007616c801d9d7a007636c801d87d60076005801d9af200760a6801d9efe00765eb801d8a8600765e1801d800200762aa801da06a007609c801d80be007670f801d9c6a0076726801d8326007675c801d8d9a00761f4801d86160076397801d82320076424801d84d200760a3801d880600761bc801d94160076051801d80fe0076247801d953200763a7801d91de0076295801d91b200761a9801d9ee600760ef801d803a05567c58155872a055618981559f4e055616981559de605c203fcf7f00ff248403fce2d00ff2f1c03fc7b300ff1d8c03fc32100ff0d7c03fcec100ff00a403fcecb00ff1b7c03fc3ed00ff394403fce5d00ff0b6403fcebd00ff1b6403fc3eb00ff002c03fce4d00ff064c03fceb900ff1b3403fc3e900ff0c2c03fc72f00ff150c03fc7bf00ff1ef403fc07f02ab21040aac83b02ab0b4c0aac10502ab2db40aac27102ab08c40aac64102ab13dc0aac12102ab04bc0aac92d0c3d01fe5eb807f924201fe726807f832601fe75c807f8d9a01fe1f4807f823201fe424807f9efe01fe779807f862a01fe015807f9eea01fe03f815585d2055617081558456055611a81559f5e05567cc8166828f2f2c0a3c7b3028f3b2c0a3c921028f0c840a3ce51028f39740a3c2d9028f3af40a3c6d9028f39340a3c193028f3ae40a3c6cd028f0fa40a3c119028f3dfc0a3c35f028f3b040a3c029028f1b7c0a3c3ed028f) (ReplayFast.packedGroup 6 0xe62d08039978e00ea00ec015003b003400ecbcb003b000400ec777003b11dc00ec3d1075100560068015979600565e18015800200563bb8015979600560058015801a00565e180158002005600a801d8462007600e803985fa00e62ed8039880e00e65b380398d0a00e65e38039931200e6385803986ea00e628b80cc803b0ac400ec2af003b2f3c00ec777003b19bc00ecb670f2100565e18015979600560068015800200563bb8015979600565e38015802a00765e1801d8046007623b801d801a0076005801d800200762ed801d880e00762b4801d927600761e7801d8a8e0076105801d83be00764e2801d8b4e00761ba801d8a52007631b801d830a09f200acbc3002b008c00acbcb002b11dc00ac00d002b002c00ac001002b176c00ac599002b169400ac2af002b148400ac529002b2f3c00ac777002b151400ac7bb002b0ea400acadb002b2d4400ac43b002b026c00ac3a1002b11a45f0400d979600365e3800d801a005640f80158c3600565e18015834a1ada006cbcb001b2f24006cbc7001b002c006c407001b0074006c00d002b069400ac3d1002b034c00ac0e3002b01ac00ac98f002b116400ac45f002b08dc00ac989002b149400ac133002b0dc400ac0910c69003600e800d979600365e3800d802a0036005800d880e00365e1800d8002003601c800d80860036298800d8b2a00363ca800d801a00fe118803f847600fe17e803f85ea00fe121803f821a00fe5e7803f849200fe126803f854a00fe1db845e801b0054006cbcb001b2f0c006c001001b002c006c043001b1e54006c52f001b1654006c59d001b00e4006c01d001b008c006cbc9001b2f1c006c4a5001b22dc006c879001b1484006c529001b2f64006cbd7001b0e0c006c371001b0e7c006c063001b2f2c006c73b001b1ccc006c5d9001b008c006cbc7001b1294006c1b5001b1f14006c009001b1234006c471001b003401fcbcf007f013401fc249007f0b4401fc2a1007f050c05c400d801a00fe3de803f807e1782031c00b00c7008c031cbc700c71294031c04300c71674031c52900c714bc031c4dd03b5010e01c80439786010e00e8043978e010e0058043880e010e02180638462018e11d80639312018e17e8063821a018e284806386ea018e5e780638a2e018e22c80638726018e1e180638c96004a021c00b0087101c021cbc300872f2c021cbc700871294021c01d00870004021c1b50087010c031c4c700c713340ed40439786010e5e3804386ea010e10480438c6e010e1e7856880732f2c01ccbc30073000401ccbc70073005401cc00b007300e4021c595008714bc021c7950087010c031c23100c708ec031c2f500c70e6402ecbe100bb150c02ec7f500bb018c31140438046010e005804397c2010e5e38043894a010e01c80438b3a010e29780438a52010e26e81da80732f8401ccbc30073007401ccbc70073002c01cc407007300e4021c231008708ec021c98900870bf4021c2f500871424021c375008701a4021c39d0087004c021c5170087141c021c4590087240c021c46500870f0c021c087008703fc152403997c200e600e8039804600e65e38039894a00e60058039880e00e60178039898e00e626681da805f2f1c017c4a5005f169c017c529005f16a42b7401d979600765e3801d894a0076005801d85620076157801d979e007600e802f834a00be1e8802f8f0600be1e3898e803b002c00ec2af003b2f3c00ec2b1003b169400ec599003b168400ec023003b2f2c00ecbc9003b2f1c00ec4a5003b1cec00ec733003b005400ec1b5003b101c00ecbc3003b000400ec795003b0074017c859005f2c9c017c10d005f08c4017c529005f176404b401d8f7a00765e3801d97860076252801d97c2007600b801d8a8600762b9801d85ba00761e1801d803a00be118802f847e00be11b802f85fa00be17a802f8a1200be1cc802f82ba00be1cb802f816a00be326802f83d600be03b895e803b2f1c00ec4a5003b150c00ec573003b0f2c00ecbd7003b0f3c00ecbc3003b22dc00ec521003b14a400ec327003b2f6400ec385003b137400ec071003b003400ec39f003b1f1400ec681003b0ba400ec54f003b08bc00ec8b50ee900560da8015801600565e58015899600565b3801596d200563ee80158fbe00563ec8015805e00565f08015979200565e38015894a00560218015803a005600a803997ae00e61e58568803b2f1c00ec4a5003b06ac00ec23b003b0c2400ec56f003b084412d4015804600560058015880e00565e38015807600565e180158086005600e801597b200560da8015807200560378015802a01760d3805d80ba10d2037cbc300df1424037c70b00bb0aa402ec05d0ad1010e1588043855e00e65e7803990b200e608680398ef22552017cbc7005f129404d401d916e0076268801d86ea262200ac407002b01ec00ac013002b052400ac2c3002b031c00ac0dd002b22d400ac93f042d004e0bf801397fa02ba005c00b00272f1c009c4a517bd002e5ef800b805e002e5d0800b97c2002e005801387a218f2007cbc7001f0f44007c1a5001f0214007cbcb001f06d4007c739001f038c007c237001f08fc007c06b001f04cc007c525001f00dc007c00f00270dc4009c4a10027004c00ac41f0071003e0d2800f878a003e22d800f8102))))) (q (q (q (ReplayFast.packedGroup 6 0x4c017c13100d5009e5e38027802a009e11d80278016009e11880278156009e5db802785fa009e006802781a6009e4c480278e22009e1cc802785ea009e47b802790b2009e10980278042009e0358027819e009e30986b6803b2f1c00ec00d003b132c01d40158046005600680158016005600a801d803a00965e38025894a0096105802580d600960f6802583be009613e8025938a00960b9803c803b002c00ecbb7003b003400ec01d004b0584012c015004b2f24012c0d3004b0094013cbcf004f246c013c767004f25fc4ab4025804600965e48025802a00965e38025894a00960058025976e00960128027964e009e07b80278ebe2f62012c023004b0034012cbc7004b1294012c529004b2f84013401d802a0076011801d978e0076252801d801a0076005801d976e00765e5801d8c72007600e8025891e00965e4802581a60096071802580720096017802590aa00964308025979e00965f0802580a200960128033897e00ce01e8033872200ce5ec80338a0a00ce0b9803389de00ce276803392ae00ce03a8033899e00ce47a8033833200ce049803380c200ce046803397c600ce6138033843a00ce3cb80338f720a7a012cbc7004b1294012c5a5004b0094019c02d00670254108402f801600be00a802f803a00be011802f801a00be071802f805e00ce01980168073123c01cc8170073168c4d94033979e00ce31c8033978e00ce2528033807a00ce2d28033899a00ce26380338b2e00ce3e28033812a00ce04e8278805f008c017c00b005f18e4017cbc7005f1294017c8f7005f2164017c017005f00f4017c59708c9009e1658bc6803b008c00ecbc7003b129400ec529003b005400bc639002f008c00bcbc7002f129400bc00d002f01ac00bc27d002f123400bc4dd002f061400bc0e3002f2f8400bc797002f216400bc04d002f2f3c00bcc27002f027414f4015978e00560068015899600ea009c0f10027039c009c3f900270fdc4c5400d801600365e1800d8e2e00365db800d801a004e4c48bc6801b2f7c006c00b001b2f0c006c717001b2f2c006c001001b0034009c013002b1ddc00ac00b002b06d435c4013978e004e31b8013864e004e0da8776801b2f2c006c023001b002c006cbc3001b0004006c717001b11dc006c4cb001b2f1c006cbc3001b0034009c569002718dc009c3270027114c008c5210023148c008c1250655003e5ef800f894a026a006cbdf001b0cbc006c9a5001b21cc2b4400b97be002e5e5800b801a002e5d0800b97c2002e005800f978e003e252863e80170034005cba100172f84005c00b001f101c007cbcb001f2f24007c011001f0694007c3d1001f0ee4007c0d3001f117c007c423001f2f1c007c03b001f2604007c001001f003c4a3401180160046006801196ba00465d08011979600465e180118002004600e8011805e00462ca80118a5e00463ca80118bee00465e380118022004e0d3801680230034008c47700232e84008cbe100230a4c008cbcb0023002c008c00d00232d74008cbc3002300bc008c00100231e54008c52f00231654008c53100230074008c01500232e84008c40700230edc008c55b00230044009c7b300272f3c009c0ad0027192c009c7e700271c2c0094011979600460058011801a00465ae8011978600460178011800200465e38011803a00462fb80118f2a004629780118b2a004600a8011974200462038011802e00463858011804e00465ec80119f5a0042013c379004f028c06640178462005e3f3801780ba1eb2008c02300230074008cbcb00232f0c008c0010023002c008c02f002317dc008cf2b00233b2c008ceb100230034008cb5d00232f24008cbc700233974008ce2d00231d8c008c32100230c94008cec100231b7c008cba100232f84008c531002303a4008c3b70023009c008c23f00231114008c47700231674008c017002308dc008c55b00231654008c2dd00230044019c04500670b5c019ce1f006738d4019ce5300670b64019cebd00671b64019c3eb00670a1c019c40700671f1c019cbd7006735e4019cb630067056c019c13900670c4c019c3e30067064c019ceb900671b34019c3e900670464019c84900673dfc019c557006700ac019cf7500673e2c019cfa700670a24019c02900670fb4019c58900671cbc019c3cf00670394019c0150067154c019c555006708f4019d0af00672d2c019d0350067421c019c88900671c2c019c705006736bc019c0130067044c019c64b00671a64019c3ad00672f3c019cef3006706bc019c79f00670eec019c03300731d5401cc33500731b3c01cc0ed04c100be23b802f801a00be5d0802f97c200be2a1856e803b008c00ecbcb003b2f0c00ec477003b000400ec00d003b2e8400ecbe1003b002c00ec01d005f1674017c52f005f176c017c529005f06d4017c4dd0f890076005801d8046007623b801d801a0076203801d974200765f0801d802a0076017801d899a007626381da802b003400acba1002b2f8400ac00b002b168400acbc7002b12940e1400d979600360068015903e005630d8015978600565e38015834a1ada006c015001b0f44006c1a5001b003400ec00b003b2f2c00ec01d007300e401fc043007f176c01fc531007f034c01fc03f178d010e00a804380762f1a01fc63b057100e60058039802a) (ReplayFast.packedGroup 6 0x35615d80bd882a0c0a037c85900df14c4037cbc700df02cc037c2e300df15fc037cbc300df01ac037c52f00df0a9c037c29f00df166c037c15300df043c037c06f017b03bc05ec263017b143c05eca0d017b074c05ec291098901be059806f85c601be42c806f853e01be087806f82a601be5e2806f82a201be5e1806f80d601be139806f825601be318806f804e01be317806f93ea01be262806f817a01ba069cbcb01a72f1c069c81f01a72f0c069cbdf01a7021c069c0cf01a71a1c069c03901a70f44069c4cb01a70944069c25301a701ac069c50f01a704ac069c1b501a7036c38940cf978e033e2528bde819b069c30440cb955e1972063cbc5018f18ec063c45f018f118c063c711018f0dac063c5df17b102d65ef80b5978e02d625280b5979602d631f80b597422f8201ccbcb0073207c01ccbc300732f7c01cc3d100732f1c01cc039016b2e8405acbe1016b129431e4039978e00e65ef8039894a00e60638039816a00e65e78039979600e640f8039978600e65ef80398d0e00e647b803980722f22063c0b5018f021c063c59d018f2f3c063cbdf018f14bc063c4cb018f2f2c063cbc7018f207c063cbc3018f002c063cbc5018f000c063c4a5018f18fc063c687018f2f84063c54b018f23dc063cb27018f1784063c7a5018f08c4063c8b7018f14a4063cbd9018f121c063c9e3018f2a445ba40b5978e02d65ef80b5894a02d604380b58b3e02d600580b5978a02d638880b597be02d65e580b5903e02d65e180b587a202d60d380b588be02d65e380b5912a02d65e780b58c7e02d634380b597c202d62a580b586ce02d620d80d8815b1554056c29717c100e60018039815a00e2033cbc700cf01ac033ca0d00cd02ce5e180b381ce189a057cbdf015f1254057c5470d0d021e5e58087978e021e40f808780762f0a001cbcb00072f7c001cbc700071294001403f979e00fe0de803f886200fa001c003010f2f1c043c81f010f2f0c043c0af17bd000e40f8003912e000e44080039126000e44c8003816a000a01fc3ab007d000e3ce800397be000e2fc80038526000e5f08003810e000e29880038a96000e5e180038016000e5e28003818e000e059800393c6000e4f0800396ae000e5ec8003896a000e0d980038006122a063c00b018f2f7c063c79d018f17e4063c293018f2f84063c087018f1654063c531018f132c063cbc3018f010c063c1b3018f2f24063cbc5018f2f1c063c63b018f1bc4063c925018f083c063cb75018f180c063c751018f094c04640878996021e5e380879786021e11d808780ee021e273808680ef002c03bcbc500ef278c03bc7fb00ed02d640f80b5978602d61e88bde8167002c49c40af903e02be1e880af85f202be17d80af8bf202be0358099813216fa056cba9015b18fc5f040ab8146029e2528bde8147070c5ef40a188c20286611845c80eb1c6403ac34f00eb421c03ac1f111d901a60348074813b07e446d40958c72025612f809481370f44354409984c604a204bc4a5129d02563d28095834e04a2037c0db00df2f3c037cbc500df1904037c46b00df01bc04ac187012b0a7c04ac151012b035404ac4110c2d024e3f281f2803300640e840918ebe2f62046c7ff179d021e0d98308810b0dac269408186f214b203fc9e10d5d01ee1e7807b978a01ee5b6807b8dd601ee378807b91e60cda03bc9db00ef205c03bc3d100ef20d403bc6a9035101d648b881a80df0624037c11705d501b65e4806d953201b6310878e80d31d9444f40639ef20a3202ec00b17a10146035852480872f7c021c3bf0fa500fe3de8642807b12940e140398f521e92019c47703b500be0658432804f0974013c6310ac100961b986668047012c011c3df00471b94011c58900473b04011c6df00471be4011c28700471cbc011c6cb00470774011c35100473944011c2d900473af4011c6d900471bdc011c11900473de4011cf8f004709a4011ce1f00473eb4011cbd9004735e4011cbc300473dcc011cf8b00473e9c011c2890047256c011c32900473e1c011d03b00473dbc011c729004700ac011c05500471bcc011cfa100471b34011c7e300473ae4011c26d0047064c011c0df00473934011c0411c6d004e0538bc880172f2c005c00b0027207c009cbc300270694009401d978e0076252801d82ae2f0a00bc4cf002f132400bc0a105d5005648b815e80272f2c009c00b00272f1c009c81f00271adc009cbcb0027186c005c00b17bd003648e8bc680170034005c00b00272edc009cbc70027034c009c013002b08c400ac2fd002b08ec00ac0ab002d004e0118013801a004e0058013802a004e0128013978e004e00680138016004e5db801380260076118801d85fa007611d801d81560076069801787a2005e03585e28027008c009c00d0027038c009c0150027034c009cbc700271294009c52900271484009c0bd0027004c00bc06d002f002c00bcbb7002f005c00ec161003b2f1c00ec4a5003b2f2c00ec20b003b026400ec06b003b079400ec777003b0aec00ec0010261005e5e380178046005e25280178a52005e00b8015899600565e38015801a00ea009cbc700270054009c23b0027002c009c231002702ac009cbb700270bf4009c00d00272f24009c01d0027034c009c98900271c44009c02700272f3c009c9570027)) (q (ReplayFast.packedGroup 6 0xe2006cbcb001b2f1c006c81f001b2f0c006c00d0027132c013400d97be00365e5800d978e003600680139792004e0098043903e010e5e180438016010e5e280438b1e010e5ec80438086014e118805392ce047a021c0530087123c021c00b00872f14021cbc90087004c021c58f00872f64021cbdf00872f2c021cbc700870034021c4a50087207c021cbc30087009c021c37900871d7c021c0af0087010c033c52b00cf08fc033c23700cf2f64033c37900cf2f0c033c3d100cf2f1c033c06b00cf02cc033c07700cf01bc033c2e300cf0fc4033c4d300cf0d0c033c33f00cf019c042c1eb0c5501de5ec807786f201de18b807787f601de29a807786ba01de0c3806680a7002c029cbc500a72f24029c01300a7163c029cfaf00a72f64029cbdf00a72f2c029cbc700a70034029c4a500a7421c029c00300a73cac029c81300a73b2c029ceb100a738b4029c76300a70c84029cdad00a7207c029cd7b00a72f0c029c0f300a715ec029c1dd00a7387c029ce3500a7394c029c2df00a73b04029c6df00a73974029c2d900a73af4029c6d900a70fac029c28700a74304029d0af00a71dc4029cb6b00a70e44029cb7300a7205c029d03500a700ec029c63f00a71a1c029c04300a701dc029c06b00a70f44029c06f00a70de4029cbe100a70da4029c85900a7021c029cb7f00a71cfc029c7b700a73bd4029d07d00a706c4029c72b00a71bdc029c11900a7014c042c36f010b2414042c6d3010b02dc042cd95010b08dc0f340539c5a014e5e380538ec6014e19080539af6014e5e1805381e6014e2bd805383ba014e70f80539c6a014e729805385b2014e75e80538db2014e37b80538232014e7d7805397b2014e16f80539d82014e36f805387d6014e143805381c6014e0288053846e014e029808583ce02160708936801b2f24006c013001b2f2c006c81f001b002c006cbc5001b2ed4006c7a9001b2a34006c085001b025c006cb6b001b0e44006c817001b0254006c1b5001b2f1c006cbc3001b2f7c006c3d1001b02cc006cbd9001b01ac006c4a5001b253c006c00d0133143c04cc5f90133010c04cc3790133146c04cc0530133028404cc74d0133038417140959796025640f8095902602565e38095979202563d48095801602565e28095802602565468095978602565ef8095976a025604b8095872202561e88095816602565b58095902e02564a9809580060256042809597b20256035809586de025605280958dc6025636e8095818602563bd80958f4a02565e780958492025631c809584d602561bc8095815e02560508095812a026618b809986320266171809980ce0266264874c812f2f2c04bcbc7012f207c04bcbc3012f132c0134095978e02560ba8095867a09f2043d027010f15540684085979202162c780858fba174a037cbc300df0674037c0eb0251015e7bb80579ede015e7c7812280a7098c029c1ff025500e65d0803997c200d65ef8035894a0a4a018cf8d00633e2c018c8b91edd009e04b8bde80272f7c009c087002714c4009c52f00272f2c009cbc70027207c009cbc30027002c009cbc500270f44009c039002702d4009c0cf002718fc009c6870027010c009c013004f08c4013c88f004f21f4013c027006300c401ac5bf006b077c01ac251006b098c01ac641006b04ac01ac57d006b036c01acbc9006b131c01ac7a9006b22dc01ac529006b123401acbd9006b0e3401ac5df006b19d401ac151006b211c14f4031978600c65e3806a804f08c4013cbc7004f096c013c5bf00d5004e5e58013978e004e40f80139786004e5ef8013819e004e3438013816a004e1e880138006004e0358013812a004e5e58013903e004e5e180139026004e5ef8013810e004e06780138086004e2988013978e004e1e880138166004e171801387e6004e01c80138afe004e035801381a6004e34380138a96004e31f8013816a004e05780138996004e0058013978a004e0098027834e009e43f80278e22009e06680278c06009e04c802781f2009e07a80278836009e131802780e6009e25a80278a1e009e06a8027836a009e14f80279082049a009cbcb00272f7c009c087002714bc009c81f00272f0c009c3d10027204c009cbc7002702bc009c039002702d4009c0cf00271a1c009c63f00272f84009c0d3002701ac009c043002714c4009c0b300270b8c009c57f00270fcc009c00b00272f14009c00300271e94009c8590027009c009c6030027178c009c0ef002703ac009c2630027143c009c1b500272834009c035002700c4009c4c70027004c029c29f00a701bc029c15100a7042c029c15300a7015c06340139792004e00a80138316004e0098354804f2f24013c531004f2f1c013cbc3004f0f44013c0b3004f0b8c013c3f3004f15fc013c06b004f14bc013cbc5004f06c4013c19d004f01bc013c015004f02f4013c151004f014c013c10f004f009c042c0ef010b098c042c50f010b16fc042c1b5010b2834042c0b1010b004c042c4c70109009e5e1802780d6009e1e8802784e6009e0958027804e035e0f280d783d6035e4fa80d782ee02160428bd8817b2f1c05ec0d5017b09cc05ec027017b079405ec1eb017b088405ec18b017b02f45f140d5978e035603580d584c6035628780d58b7e035650680d58162035611080d58316) (ReplayFast.packedGroup 6 0x3ac4037cbcb00df0004037ce5d00df3cb4037c08300df01dc037c07900df1e54037c0cf00df01bc074c0d301d30844074c73b01d31ecc074cbd901d3096c074c67f01d33b2c074c09301d32734074c9e301d30164074c72b01d31a74074c1bf01d336bc011c0a90045039e72e82d881cb2f7c072c4a301cb0f2c1d4401f803e039600580e597a203960d580e585fe039611d8bc681c30f0c4e1401f8016007e070801f803e2f1a070c4cb01c3002c070cbd101c32f7c070c0e101cb15bc072c2ef01cb096c10540e1894a2f1a06ecbd101bb0b143a140d78cd209da06acbc901ab002c06ac92517a1034e4b380d3845a034e25287c480071e94001c0031159034616c80d185b6034672f80d192423932067c85d179503265e780c98f6603264358538818f00045e540b1836a02c604580b186ee02c60588bd6818b02dc18440b180e202c2061c81708e902f63df839a816f08ec5e340b5978602d61e880b586f21272059cbcb016700043bb40319eea00c2058c1ad178d00fe324803e802707e400940af978602be0d180af8d6e2f1a01fc1fb007d028e27d8bc2814318f45ef409f84fa2f1a04cc1fb03ed025e005847a812b18e417b409395ba0e7a043c49b02790086062802080bf15ec02f40138406004a042c1a7010b1c2c3194083836a1dda03dc57b00f7077403dce1f00f738d403dce4d00f70f8c03dce4300f7010403dc27f00f7364c06f40798eee01e60e5879480270a54009c01317890006327800080ef2f2c03bc9f100ef1ddc000c001178901a65f080698b8a01a62e380698a7e0d62019c083134500be5ef802f802200be00e802f894a00be019802f805e01a65f0806987a218f2019c23b00670044019c03300d3132c0374033802200ce252894e80232f0c008c00d002300cc008c4cb0023002c008cbc500232f7c008c4a5002301dc008c79500230044034c70b00d325ec034cbd900d301a403cc23b00f324c403cc92500f312a403cc07100f322cc03ccbd700f30ddc03cc99500f3267c03cc1bb00f30ba403cc9d100f31bc403cc07b00f3095c03cc8b700f32ed45ba406997be01a6252806980ee01a60058069978601a65e280698e1601a64bd806997b201a61bc8069801a01a60198069899601a63ca8069928e01a60088069979601a600e80698a1201a601780698f5a01a65da806997c201a65058069852601a61e780698ab601a606480698d4201a631b80698a4a01a619380698fe201a611b8069847e01a62ff80698c8201a60f5806981f601a607e8069824201a61f8834480670044019cbdf00671294019c07700672f0c019c00b00672f14019c70b00670034019c01d006700cc034c02f00d32f84051403397be00ce48a8033847600ce1e780338c6e0c9a008c00b00232f14008cbdf00231294008c07700232f0c008c70b002300cc008c6eb00231884008cbd900230de4008c6f100232fdc008c00d002306d4008c545002301e4008c23b002301a4008c011010b20a4042cbb5136101e60058079978a01e603b8079978601e63858079806601e637580798c4201e65ec807986f201e60ea807983a601e65e58079801a01e60d08079803a01e62848079805e01e65da807997c201e64be834a80d32f2c034cbc300d30034034cbdf00d31294034c07700d306d4034c54500d32f3c034c24900d31ddc034cadb00d32b74034c00b00d32f14034c70b00d300cc034c6eb00d31884034cbd900d30de4034c61500d31bc4034c1d500d32fdc034c1a100d30074034c91500d308ec034c1cd00d30f3c034c3c300d315bc034c01100d32f5c034c6a100d31a6c034c92500d30dfc034cbb500d326c4034c5f500d306dc034c79100d318e4034c1e300d31c94034c1d900d301a403cc079010b2aac042c5ad053d00ce5fb8033978600ce006803397be00ce252803380ee00ce0da80338a8a00ce3bb8033979600ce0d08033801600ce5e280338e1600ce00e8033845200ce5ad803392f600ce4e8803396ca00ce5a78033915a00ce4c48033922a00ce0e6803397b200ce3c8803386de00ce31c803383c600ce1e780338ade00ce5eb803386f200ce0ec8033904e00ce30780338c2a00ce35080338a9600ce04f8033802200ce0dd8033838e00ce03c803385d200ce3a48033806602160e1865e80ef2f0c03bc00b00ef2f1403bc64f1795019e34684d2803b0074033c00b178900ce4fc803393ee2f9200ecbdf003b2f2c00ec033003b003400ec3d1003b019c00ec64f0039011e0238356803b2f7c00ecbc7003b129400ec5f9003b08c400ec0db003901be071877680cf00cc033cbc700cf08c4033cbdf00cf009c033c94701c500ce5e58033801600ce5e28033978600ce327803280a72f14029c62111c900ce01980538016014e029806792f6019e1bc8bd88067019c019cbdf00671ea4019c09300671324019c23100671264019406797b2019e0058067978a019e4f180678016019e5e2806797b2019e31080679786019e0eb8bca80230044104405380a601765e1805d8016194a029c89d00a70174029cbc500a7223c029c1a700a72f1c029c23100a72f7c029c4a500a70f44029c94f00a7132c029cbcb00a7038c029c63b0eed010e08480438206117a009cd9500271fdc6c9400d97be00365e5800d903e00365e1800d978e0036006801387a2))) (q (q (ReplayFast.packedGroup 6 0xf44017c0cd005f1164017c0bb005f01cc017cbc9005f1d04017c51d005f2f64017c06d005f03f4017c833005f2f1c017c05f005f0364017c051005f0ea4017c043005f1064017c10b005f00dc017c795005f058c017c0bd053d00565e58015802a00be056802f800200be5e4802d801a00b60178bc6802b003400ac085002b2e8400acbe1002b048c00ac231002b2f0c00ac3d1002b0054016c095005b117c016c459005b16e4016c51d0d0d00560068015810a00565e1801587a200565d0801597c200560918015802a00b60d3802d819a00b62af802d81b22f1a00acbcb002b003400acba1002b028400acbe1002b15e400acbc3002b0f4400ac10d002b2d8c00acb61002b08c400ac125002b14fc00ac541002b2f1c00ac03b002b2f2400ac52f002b168400ac531002b00bc00ac015005b036c016c107005b0d8c016c12b005b1494016c033005b00b4026c64d009b15340344015817a00560268015811a005607c8015979200563eb8015802a1e42092c3d1024b2f84092c5790a150436050810d974204365f0810d8af20436006810d816e0436118810d80ee04365e1810d87a204360868125824a049e3d6812791ee142a092c00d024b0214092c077024b2f0c092c3d1024b2e84092cbe1024b048c092c1a7024b0334092c55f024b03645e3410d801a0436042810d80ee04365e1810d87a204365d0810d97c20436091810d8462043604a810d88be043622c810d8b72043628e86868143048c050c00d01430214050c0b7014308c4050cbcf01430434050cbe1014301dc050cbc301430494050c3d101430254050c459014314740504125979e04960068125816e04961188125821a04965f08125978604961e881258a86049622581258b2a142a091c123024b01dc5e14123978e048e2cf803a810b033c042cbb7010b08c4042c0b70865014e5e88053803a10ca025c9eb0095001e003805280ff01fc025407b810a012a02cc05900f501b6036804a807f00fc025408d811a012a066c0cd0095010602c8040823f016418e411b80b2077208bc3c1009504562c7804a8227001c4bd410f86f6012a04cc099009504264d5804a820f230402541058f42012a081c7ab009504063b8804a81ff11cc02540fd8ba6012a07dc60f009503e600386f081ef12e402540f5800e1bb2079c621009503c64f0804a81df272c02540ed93a2012a075c9e3009503a630c804a81bf1c2402540dd8e02012a06ac6e30095034e386804a819f1c4402540af8dae012a056c70b009502a6637804a813f196c025409d800e0aca04bc6b10095024e00386ee8123001c3754083891e020e54c809080c3012c030c00700c3080c04e403780c200de01b812880ef01dc5e54079979601de0258077801a01de00080778e1601de5e38077805e2f22037c1b30189017e025805f8002017e5e1805f834e017e1e8863a80b3001c6d6404b800e2f12012c2590b61008e5e3802397ee027a00fc0db003f0004096400b88020092003c00b000f2f44003c007003f2f0c00fcbdf003f0f4405740078016001e5e88007800e007e00f802383560bfa00fc00b003f2f4400fc23b178d001e005800797a2001e5e380078476001e5e380078016001e5e880078562001e5ef8007803e001e06a80078e86001e06e8007900e001e5f08007973a001e2528007800e008e5ec802392ce008e11681da800f2f2c003c00b000f2f44003c2ab000f2f3c003c001000f007c003c023000f1dec003c7bd000f3cb4003cef3000f3ac4003ce5d000f2f24003c921000f012c003cec1000f38b4003cbc7000f1d8c003c321000f3944003c2d9000f3af4003c6e1000f1be4003c287000f00a4003c6fb000f1624003cbdf000f0374003cbe1000f0354003c2b1000f1d0c003c807000f2e74003cb9f000f30ac003c097000f2db4003c817000f1f1c003cf7f000f1cbc003c06f000f2054003cecb000f1b64003c6f7000f0464003c063000f09a4003cbd7000f1294003d035000f421c003d0af000f4304003c369000f1edc003c093000f2734003c9e3000f09b4003c2e9000f1a74003c20b000f36bc003c8d5000f096c003c1df000f3dcc003c687000f0164003cf8b000f35e4003c0a9000f3e9c003c05f000f037c003ce1f000f0104003ce35000f0c54003c141000f00ac003c00700ef015c40640239796008e0378023902a008e76580238016008e5e3802397be008e5e8802381ba008e5f0802381aa008e00f80238562008e15580239792008e3a18023900e008e5ce8023973e008e6158023812e008e5b68023902e008e3e380239efe008e5eb8023894a008e81a8023a10e008e8578023a182008e1b480238f6e008e16380238ec6008e5e780239242008e77980239d62008e72e80239e5a008e0da802381c6008e3e8802385ce008e39d802381a6008e10880238a72008e2e080238cfe008e5ec802384b6008e36a802391b2008e39580238126008e02c80239b5e008e056802280df002c037cbc700df2f7c037cbd100df0374037cbe100df0354037c01f00df0ac4037c2ab00df2f24037c74300df201c037cb9d00df2e7c037cc2b00df025c037cb6d00df205c037c7c700df3dfc037cbd700df1294037d03500df421c037d0af00df4304037c36900df1edc037c2c700df1d8c037cbcf00df2484037cef300df) (ReplayFast.packedGroup 6 0x7e5e1801f81b6007e002801f803e0086010805b8262016e1e4805b80ca016e02d814e80bf03e402fc1a700bf2f1c02fc23b08f10176344805d964a01762f3805d979e0176001805d84ae017611c805d80ba017e07c805f834e017e23c805f84762f1a02ecbcb00bb001402ec00100bb2f0c02ec75700bb0f2402ec1b300bb03645e3405581d2015202cc00300b30adc02cc2ad060d015604b80f4800f000c003cbd1000f0164003c097000f0154003c007179501665e48059800601665e8805981e6016610180598432016607b80598126016607a8059815201565e1805583660156002805580a22f1a003c001000f080c003c219000f000c003cbc9000f001c02ac1a700ab2f4402acbcf00ab17c423c4051802a2f0a020ce35008338dc020ce2b00831d8c020404d834e013605682fe80970f0c4934047924a2db2021cb9d001900e601c8043926609d201cc089007301f42604035830e134a006cbc9001b011c006c043001b2494006c807001b003401ac003060100365ef800d808e00365e3800d80960036492800d900e0036021800d836600365e1800d97960036000800d837200360cf800d834e003601a800d96d6003640b800d96e6003608a800d97b2003601c800d801a01360da804d8d8201361bc804d894a0136029804d84160136131804d83be013600b804d81020136269804d80a201360c3804c801b2f3c006c1b3001b2f2c006cbc3001b0004006c817001b1c4c006c1b3001b2f0c006c001001b069c006cbc7001b1a24006c4a5001b003402ac05300ab098c1054053978e014e252805397b2014e1bc80538bf2014e2b78053879e014e351805380e2014e19380538276014e09a80538992014e0338080801b2f1c006c4a5001b2f64006c379001b06e4006c19f001b2f3c006c16f001b09cc006c1df001b005c006c081001b0144006c62f001b0134006c349001b08840064051817e134a026cbc7009b077c026c2eb009b2f64026c62f009b012418c4039a15e00e608a80399f5e00e60238039821200e60d98039978600e603b80399e5a00e601a80399dea00e602580399d9600e675880399c5a00e65e380398ec600e61908039979e00e64928039900e00e60218039860e00e672e8039864a00e676080398dbe00e637c8039850e00e65b5803981da00e60788039807201366bc804d8af6013608d804d9c3e013671a804d9ca60136073804d9d7a013636c804d8dee013608c804d80c6013602c804d8326013675c804d8d9a0136379804d80560136018804d9f4e0136144804d80520136372804d8b1201367bc804d8e0e01365e5804d800201360dc804d833e013640b804da06a01365ec804da182013606b804d809a01463bd80518e2601460dd80518c0a01461398051803a014617480518a8601460f2805183d601460ef805183de0146117805197c201461b48051869a01467b3805186f201463db80519f4201462528051802e01467b7805180aa014604080518e52014681d805180ea014681c8051880a014611180519f3a01467c380519f0201467bf805189a601460e68051817e01460c38051923e0146317805186660122026c047009b2494026cb6b009b03b4026c1b3009b2f0c026c0f1009b035c026c1b9009b067c026c04b009b201c026cbc7009b205c026c043009b0454026cbd9009b06d4026c379009b1294026c211009b077c026c017009b0204026c4d3009b02fc026c187009b18bc026c7c5009b0124026c12f010d012e01a804b979e012e023804b924a012e5b5804b978e012e5e5804b8086012e5ef804b8006012e23c804b834e012e0d9804b9786012e03f804b8002012e40a804b816202ca01ac047006b249401ac80b006b2f8401acbc7006b2dcc01ac689006b010c01acbdf006b179c01ac003006b18cc01ac43d006900b640a802c808f000c5e84043806e010e11d8bc6807309b4503403780062f42012d07d004b41ec012cb79004b2acc012403381d600ce08a803399422db2017c0ed005f025c07a402d8002022a00ec555003b1a745f0401580d6028a006c047053d000e001800d9792003654c800d97b2003600a800d801a0076016801d80ee00765e3801d80220076035801d816a2f7a006c003001b2f24006c00d003b0074017c0cf005f2494219402d979200b6006802d978e00b6008802d803a267200acbc9002b2f1c00ac011002b2e8400acbdf002b2f8400ac3d10069000e001801580ee2f0a001c003002b132c00acbc70075000e5e3800397be000e5e480038022000e0018015979200560068015803a00561e88015933a00e2001c003002b0f4400ac04b002b2dac01c40039792000e00a8003800600b6546802d88ee020a001c003005b132c016c077005b2f0c016c477129d000e5e48003802a000e0068003800600b6016802f8eee00be071805c8007000c017cbb5005f2f24017c01d005f0054017cbcb005f0004017cbc3005f038c017c0fd005f03fc017cbd9005f231c5e340039792000e00e8003802a000e006800380ee000e5e1800381c6000e3bb800386de000e06a8003815e000e5ba800380a6000e001802f91ce00be31c802f979e00be156806e802b2f2c00ac00d002b08c400ac0b7002b021400ac123002b028400ac015005f01dc017c433005f0e64017c2f5005f0bf4017cbc3005f)) (q (ReplayFast.packedGroup 6 0x36252800d84760036344800d80260036265800d8ea20036183800d860200362d0800d801a006e650801b97c2006e2f3801b887a0a4a00cc4c70033030c00ccbd900330de400cc035010100565e38015800600565e880158476005625280158d0e00560d980158602005612d80158bae01aa009cbc7002700ec009c0190027069c009cbc70027000c009cbd100272f24009cbcb00272f0c009c0010027044c009cbd900270054009c4a5002708ec009c08100272454009c44900271144009c0870027134c009c18700250066001801997a200665e38019847600661808019894a00662b7801984b6082a00acbcb002b2f1c00ac003002b2f4400ac23b002b005400cc1a700330c0400cc4a5003315bc00cc25b041500565e38015979200560138015978600560008015802a00660898bd8802b133c00ac4c900272f1c009c00300272f44009c4a5002708ec0ed4011842a00fa007cbc3001f0004007c005001f2054007c02d001f2434007c7fd001f2b740814007800e003e001800f978e003e5e8800f847618ca003cc23000f2f1c003c011000f2f44003c23b000f1144003c6ad000f2f7c003c007001f1294007c52f001f166c007c52d001f13740ed4007807a2f7a002cbc9000b0014003c00317a1001600c8005800a001e0d380079796001e003800f80020182003c005000f06cc5e14005800a001e5eb8007801e001e00f8007800e004e5ec801386e6004e00c801397be004e1e580138016004e22c8013902e004e597801381ca011a002c019000b2f7c002cb2f000b0014009cf7f0027003c009c01f0027001c009cbd90027002c009c0ed00270394023400f80062f42002c005001f000c5e84005803200165ef8005800a003e162800f818a003e0078013978e004e00180138c66004e5978013858a004e0768013951a004e01c8013808e004e2d080aa801f0064007c007001f2f64007c059001f03b4007cb2f001f003c0234005802a00165ef8005a15e00165e58005803e001675880058002001681a8005803200164908005812e0016003800597b2001600980058d96001608d8005843200160fc8005803a0016002801b97c2006e1b4801b966a006e011801b80aa006e843801b86f2006e025801b80b2006e860801b80c2006e076801b805e006e03c801b8f6e006e06e801b81be006e010801b808e006e07d801b9e5a006e265801b95b6006e368801b85c6006e00d8025808a009608f80258082009608880259ca60096068802586be009676180259d7a009672e8025804a00a601b8478804b00a4012cef3004b0324012c051004b3b2c012c6e5004b0c7c012c589004b0094015c72b00571b7c015c6d900571be4015c6f700570a1c015c315005700ac018c119006300c402bc72d00ad01661bc8059917a2f1a02ac01500ab008c02acb9d17c101463aa805190da1e7a011c01900472f84011cb3500472f7c011c01f0047001c011cbd9004707e4011c07700470144011cbc700470154011c02300b32a2402cc117009f1004027cbe1009f0de4027c23b009f1294027c4d1009f14b4027c0e1009f238c0654023924a008e003802397b2008e00c8023803e008e5e58023978e008e02a802397c2008e59a802383f2008e1018023822e008e20080238046013e027805986f2016611d805981c226f202ac8c900ab123c02ac4d1022d01465ef805180320146003805197b201460288055822e01562478055951a01564648bc680a3007c028c00700a31d045ec404f954a013e2ee804f8f760412011c2ad106d00565e18015800a005600a8bc6803f2f2c00fc019003f03bc00fc097003f007c011c005004701445e34021813e015200fc001003f034c07c401997be00665e780199796006600f80198042006602e8019856e006602c801981da00660238019899600660018019860e006623c8019834e00660d980199786006600080198122006605280198032008e02780238046016e48a8bc6809f2e7402d4023800e008e5ec802386f2008e224804e801f003c5e340198996006615b8019800a00665f080198a8600660f080198e8a00662278019887a00665e38019848e00661f78019889a00661eb8019893e006601180198502006202ec00317a1016e5468b6e806f00dc02dc23b178d00e65e58039899600e61188039800e00e65ec8039800a00e62a1803983c200e63a28039889e00e65e38039840200e61028039840e00e60808038804300dc010c23b178d007e00f802180062f4200fcb25003f2f8400fc543003f1a2400fcbcf003f179c00fc01f0043016c010c573004310f4010c003004300845e3405b978e029a010c23b08f1007e592801f8d12007e2f3801f97c2007e2a1801f84ae007e11c801f9796007e003801f97b2007e00f8021823a0086097802182420086010805b86f2016e02d805d886e17e202dc09b00b7187c02dcbc300b7029402dc00101e900863448021964a00865f080218a8600862f38021887e16ca00fc689003f2c9400fcbe1003f2f3c00fc2d3003f150c00fc01f004309140bc401f9796007e344801f964a007e5f0801f8bce007e5e7801f87a6007e060801f85a6007e2a1801f84ae007e11c801f8006007e277801f80ba007e13a801f82ca007e14f801f811e007e02f801f8002007e5e1801f8366007e5e5801f8002) (q (ReplayFast.packedGroup 4 0x265e5800980220026054800983b60026005800997ae00263a08009879e002622e800989a200265f08009979200260048019830e0066269801981e600665478019821e006604c801993f6006602780198f360066563801995e20066238836e802f132c00bc043002f027400bc22d002f0ad400bc2ed0545000600a80019786000600b800180022f2a00bcbc7002f129400bc00f002f000c00bcbd1002f08ec00bc013002f132c00bc007002f2f8400bc0170033010c00cc967003308b40ed40179792005e08980178026005e2978017978e005e001801797a2005e5e48017894a005e11d80178032076a007cbc7001f000c007c013001f2f44007cbc9001f132c007c007001f2f84007cbd9001f003c00bc015002f2f0c00bc0c7002f08ec00bc5a1002f0134089400f924a00ca003c00d000f0054003cbc3000f004c003c4cb000f2f1c003c003000f2f44003cbc9000f1294003c23b000f0014003c07b000f18cc003c543000f0a4c003c2c5000f067c003c1b9000f0a2c003c3cf000f001c007c451001f1124007cbd7001f011c007c0f1001f03ac007cbcb001f2f64007c001001f003c00bc053002f082c00bc0d7002f077c00bc0170037181400dc08100371c3c00dc4ed0037153400dc0b900370c64024400d978e0036001800d97a2) (ReplayFast.packedGroup 2 0x17be0006001800197a200060078001978e00062528001847600060098001800e00065f08001802a00065e18001800200160268005834e001623c800581a600161bc8005809600161808005802e00162688005810200162008005916e00162978005979e00162658005800a00260068009858e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000100001000000000100020002000000000190100000000020 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000100001000000000100020002000000000190100000000020 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000100001000000000100020002000000000190100000000020 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [5, 44, 52, 55, 56, 97, 113, 128, 168, 188, 248, 253] 0x2100000000000000100001000000000100020002000000000190100000000020 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 2 ≠ false
    have hv : Q7.OrbitH7.ext p d 2 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 1) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
