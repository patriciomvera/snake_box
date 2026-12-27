import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12681c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10e615266)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x12e25449883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf7de825a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12964b276)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15623c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1298a2)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb1d5c2b6)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1378be)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x103e00260)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xd1d9c244)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1376674cc)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63dc79873)) (.fork (leaf 0x2022043c861) (leaf 0x148689288))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x6604c)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xfedf625e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xc9d8c240)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x10616d) (leaf 0x13e84c)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12b8a6)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb9d6c236)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x121e3c272)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2844e895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10960b414)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xd7da8248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x141852)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1021f43a86d) (leaf 0x145683286))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe05b9370)) (leaf 0x1e62ec59833))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2b9))) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a432)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x85)) (.fork (leaf 0x1aa2744a893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xfbdf025c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc658523e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12d653278)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xecdd2254)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb5d64234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11de34270)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xea1541a815)) (.fork (leaf 0x17627c4d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x106605408)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2342)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13a66d280)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [93, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 24 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e638c59873)) (.fork (leaf 0x15224444809) (leaf 0x14585a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe65c5388)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1368bc)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2402803004003004)) (.fork (leaf 0x13225c4a889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1308b0)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xcdd94242)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1346614c0)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1a224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf3de0258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x11d88a)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x125643484)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0xde19c27847)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1338b6)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xdbdb024a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13f6774ec)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43a859) (leaf 0x143856))) (.fork (.fork (leaf 0x107145) (leaf 0xdf5b736c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10fe18268)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x2023e460881)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12e82c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc4581300)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13c8c8)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2744688b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xeadce252)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x11a804)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11be3026e)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xba1340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x105603262)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x123816)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1386694d0)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 5 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd214424809) (leaf 0x128820)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba354668c5)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x114e22442)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x73066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xffdf825e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcbd9031e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x11018f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf1ddc256)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xbcd722e2)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13a844)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x20230440841)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10a60d418)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd9dac248)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13de744e6)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685286))) (.fork (.fork (leaf 0x107147) (leaf 0xe25bd24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822844f89d) (leaf 0x63e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x111e1c436)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfcdf225c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc7d8830e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12fe5827a)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xeddd43a6)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb7d68236)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11fe38270)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744d895) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10760740c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xd5da4346)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13b66f280)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 17 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 24 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe75c738c)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc728e3)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x117e2826c)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x11620c05803)) (.fork (leaf 0x1422644a889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x102dfe260)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x122814)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13666527e)) (leaf 0x1d239c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x10ea1b)) (.fork (leaf 0x16228448889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf5de4258)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc0d7a2f2)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13b846)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4b88f) (leaf 0x15687c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10d613266)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xdcdb224a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14167b284)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3bc738af)) (.fork (leaf 0x106a0b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x102145) (leaf 0xdedb624c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3345688d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x134838)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a625c49883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc357f2fc)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12a64d276)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19626c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe9dcc252)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11ae2e26e)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x15222414809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x131832)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x137e684ce)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe3dc037e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x114621440)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xff5f725e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x132e5e27c)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf0dda256)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbbd702de)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x122e3e272)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2844e81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x109e0c416)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xd8daa248)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13d673282)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe0dba372)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x14227c4e899) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11161b434)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x87)) (.fork (leaf 0x16a2744c895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x101153) (leaf 0xfc5f125c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc758723e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13d84a)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2744680d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xed5d33a4)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb6d66234)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11ee36270)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x106e0640a)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd55a3344)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13ae6e280)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 17 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 24 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe6dc638a)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x11762726c)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1025fd260)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xced96242)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x134e624c2)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf4de2258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbfd782ee)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x126645274)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x20238440861)) (.fork (leaf 0x14227c4d88f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10ce12266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xdc5b124a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1428d4)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023c4688b1)) (.fork (leaf 0x102a03) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdfdb836e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619430)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x20238460881)) (.fork (leaf 0x1aa2644a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfb5ef25c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x11f80e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12c651278)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744888d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12a824)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb4d62234)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x138840)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762744d893) (leaf 0x151872))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x105e04406)) (leaf 0x3943a86d0ce1963084504a))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd45a1246)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1408d0)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 24 4 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f63cc69873)) (.fork (leaf 0x18628c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe5dc4250)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3946a8c5)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x115623444)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1005f93f0)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x133e604be)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14224447889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12c828)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xbdd742e6)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x124e42274)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xda19426845)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ae0e41a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x12589a)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13ee76282)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2022043e879) (leaf 0x144858))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1622bc568ab)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5b036)) (.fork (leaf 0x1aa2744a815) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12f8ae)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x120810)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x130e5a27a)) (leaf 0x1ea3b4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeedd63aa)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb8d6a236)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1398c2)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xee19c1b827)) (.fork (leaf 0x1422744a88d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x108e0a264)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x124818)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13be70280)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13623445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe7dc838e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb0d5a2b2)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x118e2a26c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1035ff260)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd0d9a244)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x136e664ca)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11e80c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x104169) (leaf 0x128649276)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2844f88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x10de14266)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xdd5b324a)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x141e7c284)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12689c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615428)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1a625449883) (leaf 0x14b866))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf85e925a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc357f23c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x129e4c276)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19623c45883) (leaf 0x14685c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe95cb252)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb255d2b8)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11a62d26e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x103e003fe)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xd1d9c336)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x137e6827e)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x12622c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe3dc024e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x17e2ec5b8b3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x10a163) (leaf 0x11462126a)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xfedf63ea)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x10c16d) (leaf 0x13e8cc)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e27c4780f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf05d9256)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba56d236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12263d272)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x720dc1a833)) (.fork (leaf 0x1422744681d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x109e0c264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xd85a9248)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1418d2)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1021f43685d) (leaf 0x145683504))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe0dba24c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11161b268)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c868))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xfbdf03de)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc6d8623e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12de54278)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xed5d3254)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb6565234)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11e635270)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xba16c0e81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x106e06262)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xd55a3246)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x13a66d4d8)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 21 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e634c59873)) (.fork (leaf 0x19224444809) (leaf 0x1458da))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe6dc6250)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x116e2626c)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x101dfc260)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xce595242)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x134e6227c)) (leaf 0x1ee3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14224446889) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf45e1258)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xbf57723a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x125e44274)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4d897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10c611266)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xdbdb035e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ea1d42a835) (leaf 0x142854)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023c4748b1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144681286))) (.fork (.fork (leaf 0x10c145) (leaf 0xdfdb824c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0xce19431823) (leaf 0x110619268)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023c460881)) (.fork (leaf 0x16a2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfadee25c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xc4d82302)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12be50278)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xeb5cf252)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb4561234)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x11c63126e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2744d81b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x105e04262)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x123896)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x140850)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 24 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f63cc71873)) (.fork (leaf 0x18624c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1288a0)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1da394668c5)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11562326a)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x7506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xffdf83ee)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x12223c46889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf25dd256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xbd5732e4)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13a8c4)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10ae0e264)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x12581a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13e675282)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2022043f879) (leaf 0x146685508))) (.fork (.fork (leaf 0x109147) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de39c578a7)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13583a)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x5702e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12f82e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xc8589310)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13065927a)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f18d) (leaf 0x148860))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee5d53a8)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb8569236)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x139842)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744d895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1328b4)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd65a5348)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f4dc)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11e23445883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe7dc8250)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc738e3)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11862926c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x102dfe3fa)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x122894)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x136e6627e)) (leaf 0x1de39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x110a1f)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12d82a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc157b2f4)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13b8c6)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023e440879)) (.fork (leaf 0x17e2844f897) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10d613424)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xdcdb2362)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14167b4f4)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x105145) (leaf 0xdf5b724c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1348b8)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023fc60881)) (.fork (leaf 0x1a626c49883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf95eb25a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc3d802fe)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13c848)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2444688b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea5cd252)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb355f2bc)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11b62f26e)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19222424809)) (.fork (leaf 0x13e2744d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1318b2)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd2d9e33a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x13866927e)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 20 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe45c124e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1f63cc5d8b3)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x114e2226a)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x6d05a)) (.fork (leaf 0x16e27c4b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xff5f73ec)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13365f27c)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x10d18f) (leaf 0x149862))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf15db256)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xbc5712e0)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12363f272)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10a60d264)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd95ab248)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13de74282)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f63d479873)) (.fork (leaf 0x1021fc3b85f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x12781e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394568a5)) (.fork (leaf 0x14227c4e891) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744c895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb215429845) (leaf 0xfc5f13e0)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc758730c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12f65727a)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xeddd4254)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11b806)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11f637270)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d895) (leaf 0x152874))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x107607262)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xd5da4246)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13ae6e4da)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe75c7250)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1d239c728e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22644b889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xcf597242)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x13f8ce)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf55e3258)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xc05792f0)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x126e46274)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xda1ac32863)) (.fork (leaf 0x1be2844f89b) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10ce12422)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xdc5b1360)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x108175) (leaf 0x140e7a284)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x104a07) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe05b924c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x14227c4e89b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b7))) (.fork (.fork (leaf 0xd619431843) (leaf 0x110e1a268)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x5)) (.fork (leaf 0x16a2744a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xfb5ef3dc)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11f88e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12ce52278)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2744888d) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12a8a4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xb5563234)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1388c0)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x106605262)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd4da2246)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 24 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63cc59873)) (.fork (leaf 0x13224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe65c5250)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x13683c)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x130830)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13466127c)) (leaf 0x1de3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16224447889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12c8a8)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x11d80a)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x125643274)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xea1942a845)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x133836)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xdb5af24a)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13f677282)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2022043c871) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x17a2ec568ab)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x113e2026a)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x5d03a)) (.fork (leaf 0x13e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xfe5f525e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x120890)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x10216d) (leaf 0x13165b27a)) (leaf 0x1ca31452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e27c4888f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12b826)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb956b236)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12163b272)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2844e895) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10960b264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x124898)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x13be704de)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x129822)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb155b2b4)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x13783e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1035ff3fc)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd159b244)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x13766727e)) (leaf 0x1de39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x340580a012223846010) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf75e725a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11e88c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x128e4a276)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10de14426)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xdd5b3364)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x141e7c4f6)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a844f24eed9d42278a775cea113c13ba675789d89dcf3ab44e14ee59d5a2702753cea713613b8e75389ae9d533aa44d14e9d9d522682759c9931d663a744c24ee19d66260276fc8950d613b7644a84649db7224422c4ed99126085a76bc88f04053b5644782009da7223c0764ed191260222767c89300953b36447803c9d970bac4534ec985c60b4a763c89b07520ecc4548ec58ac6172a761c5cf0aa616aa760c5250a4e22da75fc69f0fae1b2a75ecb790d5e2dea75dcb5b1cfa2d7275cc6e70dd622da74cc13911353a4e45082431a8e092a74ac5ab120216a2751c9b913763a7e24e808511493a6e51f8e7b14813a5e52f8a611d4b3a942b78571113a042c4544ea59136041c084889d0ae622a2755ca6d1d0629ba758ca2b1452280446b8a029d6f3adc50b8a269d6f3adc7588ea113d23abc4ed8eab138e3a9c4db8ea51d2e3a6c74f8ea31d2a3a4c68b8d15128d3a4e74989549d2b3a544b14ea39d4625b274fce9f12f53a6e74d898a9d2f3a5c4cd4ea59d4a26a2758cea11d5e3ab47538ea913fa27fc4f689e713ae27644e589c31362268c7588e9d1d32260c4c2897f12e6377c4b84eb193263ac44c74eb79d423abc7568a13142a28045018eb513f2279c4ec89c11372233c4dd4eb5940628044f588d513d93ace759896f1cee25c2759ce9912e53ac628088989d43277474089de9d5f3ab475589c49d5b3ab47578ea11d3a3a644ca8997131e260c4c2897f12e637744b84eaf9d522692756cea713653aae7558ea91d4a269a755cea713693aa64ce8e7f133d3a9e4d58e7913593a9674b8ea113313a5e74d8e9713113a6e74f8e9b12f13a7e7518e9f12d53a8e7518ea51a2a344c4a24ea59d26254a751ce9512c13a8674b8e9d130d3a5e74d8e9712ed3a6e74f8e9b12d13a7e74f8ea11a2634444a14ea19d26254274fce9512bd3a7674b8e9912e93a5e74d8e9712cd3a6e74d8e9d1a22343c4a04e9d9d26253a74dce9512b93a6674b89651d323a6c6868d0b12793a6e749894a9d333a544ac4e979d2e3a646878d0d127d3a66749894c9d2f256c74ac89312ad3a4e44789489d23002447f800a9d1f002447e800a9d1b002447d800a9d17002447c800a9d13002447a800a9d0f0024474800a9d0b001446380069d07001446280069d03001446180069cff001446080069cfb000445f80029cf7000445e80029cf3000445d80029cef000445c80029ceb225444888b29ce7224c44788b09ce3224444a88ae9cdf223c44988ac9cdb002c44680089cd7002c44580089cd3002c44480089ccf002c44380089ccb220c0054e639102002a730c87d0015397e438800a9cbb21bc0054e5b901a002a72cc80b0015395e404800a9cab1dd40054e538ee6002a728c6c9000d393e36380069c9b1b140034e4b8d86001a724c6c1000d391e35f80069c8b1af40034e438d76001a720c6b9000d38fe35b80069c7b1a440014e3b8d1e000a71cc68d000538de34580029c6b1a240014e338b0e001a718c585000d38be2c180069c5b16040034e2b8afe001a714c57d000d389e2bd80069c4b15e40034e238aee001a710c575000d387e2a280029c3b150c0014e1b8a82000a70cc53f0005385e26180069c2b13040034e13897e001a708c4bd000d383e25d80069c1b12e40034e0b896e001a704c4b5000d381e25980069c0b12c40034e03890e000a700c485000537fe24180029bfb12040014dfb88fa001a6fcc47b000d37de23c80069beb11dc0034df388ea001a6f8c473000d37be23880069bdb11bc0034deb88da001a6f4c46b000d379e22280029bcb110c0014de38882000a6f0c43f0005377e21e80029bbb10ec0014ddb800e10e40024dd9800e10dc0024dd7800e10d40024dd5800e10cc0024dd3800e10c40024dd1800e10bc0024dcf800610b40004dcd800610ac0004dcb800610a40004dc98006109c0004dc7800610940004dc58006108c0004dc3801210840054dc18012107c0054dbf801210740054dbd8012106c0054dbb882e00226dcc413001136de20880089b6b10240044db3880e00226d8c3bf001136be1de80089b5b0eec0044dab860200226d4c22b0009369e11480049b4b089c0024da3844a00126d0c2230009367e11080049b3b087c0024d9b843a00126ccc1e50001365e0f180009b2b07840004d9383be00026c8c1dd0001363e0ec80089b1b075c0044d8b83aa00226c4c11d0009361e08d80049b0b04640024d83822e00126c0c115000935fe08980049afb04440024d7b821e00126bcc10d000935de07080009aeb037c0004d7381ba00026b8c0db000135be06c80009adb035c0004d6b813600126b4c0990009359e04b80049acb02540024d63812600126b0c0910009357e04780049abb02340024d5b80e200026acc06f0001355e03680009aab01ac0004d5380d200026a8c0670001353e03280009a9b01840024d4b80be00126a4c05d0009351e02d80049a8b01640024d4380ae00126a0c055000934fe02980049a7b01440024d3b809e001269cc02d000134de01580009a6b00a40004d33804e0002698c025000134be0028023000d34b60028021000d34ae002801f000d34a6002801d000d349e002801b000d34960028019000d348e00080150005348600080130005347e000801100053476000800f0005346e000800d0005) (ReplayFast.packedGroup 6 0x2864666875d0ec21dac3b487011e5e28b44528bf51886146428a8ef514aa3bfc7838a81151a2a9c55c8ad515da1fe47cc4ec787623b1a7e7c8610d563f3c3e285691f0d37f61c288aa9fb33814706850e9f733a3c43a887f102219627b6cff70b1a169c2e888a71f1a242c3ae876b0ed23db47dc8fd9114a2fd46218c33199a0a1c6fe8f989feb330c7458cc49f9f22a443086ab1ea21cdc2548f931e7a1f3a7cccf7b169e2f8c67d8679168213246808c0918a216345db88a3166233bc5e58b951c52169c73a85d51f3233147b784ad19c22bc45808fcf0b6e2a6c5508ab515a22ba457e8b191fea22a464283b71972096c10a8b7b0e6e3e4c3a4874b1c92325445b8c1d16d621dc32c88ab19460e142fd8611060a1e141a7834b15b631cc63481a51f9a2b8c0da8af9160e2c545878b2d16522cf459d8b4b16922d645ab8ebb1e262ddc5ba8b8517062e4c5c88b9f173a2ecc5d78bc717862f745ec8bef17da30146008c19182a30b46148c3f187631346258c5918ae31946318c7118de31fc63d8c8f1916327c64d8cab194e32dc65a8cc1197e332c6648cd3199e337466d8ce51fc53fd640286ab1fea22da7e7cf6f11463f3c7ea88b70e921cdc10a8fc511553f5643b88849f9f3dbc4548f3d1f9e1aac7ea88b69fef199444f4ff58e921cda7c9ce0b1ecd3e56451889b1a8a34d46988f9511b63e4a7f9cc93192a1f7c3f08e749eab12a47aa4f8b9fd63e2a7f8ce750d3a1c7a7f7c839124e20fa7f6c8a705aa23cc1684feb895e22627b0cbef18093f8e7d18ce319ea3f8c7b04f7b98b63a2462e4ed199c63f8a7c5cf8b1a8e34c46948d251a3e346c7688f7b01163fa61dc82189fcf228c1d882589fcb1c047bf4fa39f4633b27f1cfa319d53ebe7d788a49f1722643b88f8a9fbf1f543e988b69f1700cc45087f91f153f0e2c585691e993e2e01a8033006222647c58fc31cfe3f7a7e9c7cb11513f7e44b8fdf1fa619e444f4fd3895e3f4c2aa8f709fbf225c2578fd91ed63f7c7b44fd79fae143a7f0c8a11c96393c36b4fdf912e12bc7ec8fdb1cea383444f8fdd912e199426484ea9fb7228471f8e410dad3f6626d84e11f8e3f5e48385109fab1f743e74fd389b2137c2874fd1860a0e127e7c87710b619f44424e298b4e38a42d24fcd99ae0fcc66c4fcb91521f1c49d87ca9f873f0c4554f6b9c223daa7e4ce2f1c56168a7e3c4db09c2143a7e1c8991a3634942578ed10116005c10c8d471a8a34d46988d291f853dae7b58e749f871dc444d84af1cee347c4518fbb1f560ec476c8215027e3a940cc889d0d0621947a7872d0dfa3e3a7c5c8991f1600cc4508031006a34cc73f8fc29f8b228c1d4825a9f673ecc44b4fc38ee212bc44f88970cca13247c4858d1f6a3cbc3ae87690e02146428a8f990ff2169a7e0c4c709113e2e7c588aa9f7f38c471685a29f7b155473a4fbb91460ec412d4fb98ed63ede16988a69f6b225c7c488a70ed60b4a7c5c89f11321dc401988a10062225c6a280351a6a34c46998f89114e1d743b5876905a61c044518f8b1f553ece7b68f89113d3dae4508f6b1c9a1b5a7d8c5f70a8d3e6e4348f9a9f5f0ad447782b69ed738447b54fad8ba2172a7d5c89b07623cfa7d4c5d10baa22da7d3cc9306d232527d2c74d116d3e8e6738e8d19d13e867108e230b453e7e1d488a89f3b183c3068e709f3715b430c4f878dfe3e1a7c5c4af0066228401888971a8a00d473f8d351a621994264867f1e5e146428a8f8b1f2616347cd4f9391363e4c09f4f9b9f321fe42d34f998baa173c7b78f511ce93e5e32889270cad3e5644d8f3f1f270ec44554f919c2e39d27c7c60b0c1239c27c6ccaf100232c27becf7d112d3e2e75281991ead3e2644b8665099213a270cc58f1c3216927c3c6fd1ce13e160a1889a9f07384c7158e749f03170c48e85c49eff0b444534f7d89d2243c2734f7b9eba3d7c76cced91ef31abc4544f778ed63dd616a88a69ee7385473a4f718b4a24742d14f579eae22727b7c85910ba22da7b6c8a70ec21dac452828305a53dae7248e749ed31cd449a872e9ecf394473a4f65960a06dc5834f638d46212c3d14f219e4222927b0ccff19e6341c67e8d051e293d7e4518f5d11e209627aec25d11453d6e45a8f599d1a102a7abc6051e9d3d5637f84cd0c1e12227a9c89b020a0eac74c4f518e5a390c3994f4f913a219430c4f4d9cf617f42a685469e9704141a94f498bba178c7984f47913615a42e14f458d5a1cb27a1c735125e1cca7a0c8610de61cb279fc13d11353cf63c387891ce13cee14388610e593ce627688969e6f0ffc436889c9e631cec7984f35914e0ba41698f33851a0a3c7374f219e421c74798c73f1ce93cbe27888969e5b15a43c485469e57226c2e6891b0b8d3ca647286169e4f1bc437a8e709e4b22740d588dd034d3c8e17488969e43229438c8e490e393c7e4538f1b1e3b0a141408e6e9e373b244534f1985160a247374f1784c609a47394f159a12346275dcebb16cd3c4e75d8b649e233aec5b14f0f9d762d82786cebb16bd3aae7558a789e173aac53b4f099d5629d2783ceab14e53c167558a709d2f3a5c5354f039d2e29a2780ce9714cd3bfe74b8a649dfb3a5c5314e9b9d36292a77dce9b14913be674d8a469def3a6c5224ef59d36290a779ceb714753bc675089e69ddf)) (q (ReplayFast.packedGroup 6 0x22da844c897018a23240604ef3913a06b40d44eb5914e0b7417c82d89e9f22742568f4e9d43227c33f88989d5f0bf444c8ead895a142275bc55b20253bbe4508df11bf21b5a778c2c30e82229274dc4631d2f096c4514eab86ae22a2759cbcb04f62f32842d0851d663aac74b8efb14ba3a6c7788eef1d6e3ab47578ea1147628f475a8ef313da27ac5158a29137226ec05484d7112d3bce4e089d91de627b451589cb09e62262779c9e713a627944fd8a0f142e288a777ceef13ea3bcc7588a0a9de33bcc7588ef1141e289475b8a3c9d6741d4543508595122a62754d07515093bee77d8ea91d4e28948428ef114213aa651c8ea7142e287a753d085141a282c75a90879dda27c2842ceed1dde27da776ceed210a421c7538ea921063aca843cea3137d421683889cea107228c8418899131e118c4c650839136263c024898ca1032d347438b4ea0ff2e1c7428b88a0fb2264627877118a141ee65787fd196141e666c884f19ad3b9667c8e8f19f541de6808e911a053bc677789fb1de241c475789d69ddf3bbc83b8ea31dc941de83889d29d4726e47518897010626ea83aca7b113e164c53e4ebd91462dec5bc8ebd042a22a2839c1a3113941c64e48feb139541be5148a2b0a7214cc73a506d80f201ca6bdc89b027235ec09e506b8d421c7a834c5630b91419e7228e3f0f41419605e80c11a86031c73950638ebe1d6c45b50619cfa07c40f34f55912e0bac1718f551e71417e649836f192941766fd8e74a0b71e9c49687a8a0b322647058e150a15415e38b88a49c47226c8088e230b8d415641a89331079414e0d5889ca0a335ac6b2817ca09f22ac1d4838ca09b19e4284504b85d22282824c593113d411e14888a6a08b22642868e072087145c73a504182ae0564737503f90961de441f503d87260e6445a503b89de225a81cc3eb036605fa81bc15900e540d60d7815701ca060a819c36506ce39ca818c31f063a39ba817c8a304be1dc444c502d8dca1bbc73a4e07913214347038508a0573c5c12250298e322292813c3e3061a0f6a812c7371f261cb2811c1af035140860d88e72a03f1994334889705e2020405e501d839a193a80dc5350a6e22da80cc7d90faa1f4c3eb8e750a5e14c445b501799261f6c64a50158bb622da809c17d119a0602808c5c31135403e1c388aaa01b1e141c3500b8f0a37f2804cb05037e2c1a803c49109d140162f385e3116d400e2f285eb116d400644f858f0c1a193a7ffc86110ca22a47a9889c9f6b227c3328fb49fab227c33b86050ca53f3e332864e9fcb1d443a58e749f6b227c2c684c90cf23e5a7bbc3f105613f2e2aa87ac9a67236c09f4ff79f0e20d27aac497114934c612c88a29ff33fe46988f550062225c01988a11a6a00d46a38ff711463d747af82591152201c3578d330ac63f2c7df880111560e1c3c288610f8934ce7aa8d471a623fe47ae8f5f11521abc4518259100e00c401a8d331132225c01988a11eee34d47fb8f7d1cfe39dc7da880111560e1c3c288a91fca21843e78fcf1c2238147ea4fcf9cea3f3c728890d1fa93ed67aa8d471a623d7c4548031006a34cc44c8897006622847bb8ff71efa39fc7da4ffd956a2b2a7fdcb05036a2c1a7fcc89b1eaa351c6988fe711553ed67b588611fca3f544868e051f6a1cda7eac8610e621abc7ae4fe390c21bf43568fcd8e6e24343984f99913e163432b4fb59fb639d27d9c8ab06260ea46fe4fb98e3e22927abc8071dd13e5645583131c330eac6fe4f559eaa38647ca889d11321a04256889d0ac23d5c44f4f559f2a227444c84ad1c321a0443287711cee3d5473f8f511cea00c444b85150a1e132444f4f55913a219437e8f871f1e159c30c4e198066228469a889b1c32200445583890762228a70cc89f1f2a22743028031112e199401a8e7f1cee219444c8771099219dc2568f6d0c32143c28a8e751ea238647c34f6d913a3e847e4861e9f1b163c7c5c54f0a8d3f3e7e788a89dd33ba44554f959f2a227a774c38511ee0e227e8c8ab07523f42773c749116d3e564518d331a6a00c444b8ff71f2a35145578a8914f6350c5148ef31d3627ac698898d1d663aa47538ee71dd23bc44fc8a01141e3a8c4df89d51dde27d45058a25146e3bec52e8e971d562a1c54c803512fe3b844c88e9d1dc626f44e88eed13e2281c5108a331df2296c7818f0b150a2a545568ac11f1627244e68eeb13de281450e8a2f1dee29647808f0915062a445558abd15b200cc4508d29170e351c73f8e770b1a3e3444c87710cf2229c17d8a17143228b477a8a551dfe3c1c5408a8d154e2ae456a8aed1eda173c714880111563b1c1c44f6d91421fe433c889709923f6473a858d1fee2e844508aaf1ee2169c2e885d51eda3f747b58fdb0a363d547dc8f6e9eab1cdc2a78f869f1b228c6998d350062225c7fb8f951a8a2abc5448a7b1a8628a47798e9b13d634c44c68eb31d523a9c7738ee91de227e45008a0f1d4626fc4ea8eef13ea282c5128a371df6297474b8eab150e2a6401a897f1dc2264474e8ee3137a274477689f1140e28845198ef914b63c0c7858a85152a2ab45608f8b1392273477589ef140a28745178ef714b23c047848a8315222aac55e8ad9006622847c68ba11a522e1c6a38e7f1cee346c4538c3305fa0bec44c8a171eaa3ecc7be8fb50992) (ReplayFast.packedGroup 6 0x31c463f51e3987e3a728f0cc1b185d477e60c8c2ea3bb306c61651db983230b28eccbef180d475e5f88c04a3ab2f1c5ee51d397922f728e8cbc917bd473e77b8bb29d772cac75d51cd965a3aea8e5cb03162d47265808b16a38f2c0c58c51c595ae2baa842d08515853bb650d8f049df73bec77689f29df727bc5044f1599e23c5277cccef1e293c0e6788cf49e1733bc67a51c3a3862aaa754d1c3155142168e1908515593c1e7838a90a387470c7548f0b1e063be477d8a5aa3873c1c54b51c19e0e2a4a78accf31e293e8e6728fa2a0f3335483c51bf99a641e2860ccd1218146f666790c09feb32b47fa51bb99563fd2841cca9210541f665390829dc332947704e9d989a3a72771cc4b1dc53dee6248f7b20fa31527bdcf7b18c146e660591b797ee46d65f291b3979e46c65dc8ebda1522e9277bcb771ded3bfe5ba8efe9e032dcc780507f96de3c22854cf0d215241fc5b68ebd16f941fe83f8b8aa1532e545cb4ebb967a3aea789cb3b1e253c4659c8f10a1032cd47874f0da35e3c348408b3321522d0a840d08116a146be58e91ad961246ae57991a995ba469e56491a595663bd654f8efda0ea2a2a782ca2f20e141d683d90751e0a3bf45288a2d1de941d683a8a7ea0f72864772c9ef14093bae4bf8eeaa0ef25f47754f159e2a41dc7728cfea0ef41dc6834f159e2a41ec7728cfca0f741dc6824ff59fea330483d8cb69feb3fd46655083a10632fc83d8cb4a1073fd46644ee19dc232f483d8cb29dc33fd46634e9d9d3a41f462c4e9d9ef63192771cee320fa315a771cf7b18c53a8e751907d18a53a8e7bd8c5e9def3bdc7518ebd17093a8e83f8b929def2e545cf4eff9dfe3bdc75e8b829def41fc5c84eff972a2e72780cf011dfe3af45c04effa0fe2e3a780cb9517353c267848f011d7a2dfa780d07f17193c265ca8b989d773aec78490a916953c268408b589e273c4c78490a916913c268408b569e233c4478490a9168d3c268408b549e1f3c3c78490a916893c268408b529e0f3c1c7848ef914ae3c02783d075150541c68388f071dfe3bdc5295071a0ea2a02775ceeb20e23a8c7718e9d1dc2420a8d1c4551d4e225a8d0c3190efe22a28cfccb9213a32ea8cec7830aa217f4886519b988a3b2c62151998ee2226280ac73d0e72405479851979cf6048407f80e2a1730b9485c519585ca229442590b8a32739e42468488a32322943a9906aa0d3226c2e79068a03339e403a80729f1739ec7c550379cf240da811c89d01f2408a80dc7d30faa406c80c5007912e1334803518f9cf23f028c6c861115221944338f4b11393f1e7e388989d7f3a1475f4f2d9cf63cb28c5c38511553a461d68e9105f610628c4c89709d6242c7974e8f85ce3a3c1cc84149fb33f6444c4fc38f123f0a7cbcf97113d461e740809ca30b171c44d51838b9a226a8c0c353115145fe30f889ca2fb187444e517b8c362272743ce870d0d45e62e5889aa2ef0ac445251759cfa1a4a8b9c7cf115145c63e488a8a2df3a34439516d9d0a1b2a8b5c7c5115145a63e688a8a2cf3a3c20a51658182225a8b1c2d9114d458616b88a6a2bf13a444b515d89ce225a8adc4eb112d4566329889ea2af193c44f51559d0213128a9c71b1149454673e81e6a29f1c74452514d9cfe11fa744ce890eed452e37088a0a2931b7c45051479cf6038a8a2c2af1149450e15988a4a2830ad4452513f8572229289ece89060544ee15b88a4a2733a0c2c451379cf201ca89ac0bb112d44ce0628896a26302f444b512f817e225a896c0c3112d44ae12188a0a25339dc0175127827e226a892ce850459448e1aa88a8a2430d74454511f86b622a288ec3591151446e741811ea2333a2c1e051178276226a88ace7f00c5444e1c388aaa2230e2c455510f871222aa886ce7b0a8d442e0d2889ca213069c44e51079d0e076a882c1a91139440e12588a0a203092445050ff848a228287ec38d115543ee36b88a0a1f31b6445050f79d1e21fa87ac6dd114143ce12f88a2a1e3095c45150ef9d222212876c655113d43ae2878898a1d339e424450e78a262262872c5091131438e2888898a1c3142c44c50df8cae227a86ec50d1131436e328889ea1b3193444f50d786d60dc445a50878ff2213c3d14ea78076115c4504ef99df23a9c5198a351d62421c7538a33145228ac28e8898a10f225c50b8a1b140e421c86ac9eb13da028c4534ea7942e3a9a869cc1d1fca307a868c14d02a222d2867c2ef1ee943362d38e290bd23cc2865c89b024203fc74c50c9912e114c7ee50c7955e175c55850c5862239ba762c89b0b9e3b12711c89b1e56388c2e98e74a1871d543ac88b6a107420c4c84ea79d4e287a83cd07919b9430683c8cda9d473a8c4de5071a0e2273285fc8a50d461d8c38c50bd8db6228285dc17f11b2060a85cc8a505d20bbc45090b78d461c7a85acbcb04d62f32836ce79050a41b2859cb050c4e2c1a858cc1d0e82307a857c8a71e3a0b9416b50ad913619e422f85cca1573a1473950a996823a8459f50a796262c545828b0715f2239c57850a58c322272851c8a705a2234c16c50a1848e228284fc6790c9942761d988a2a13704141ad50999142092c4648246a12f3ccc1ed5095913a06a4839835b1abe40ca849c8ab062e42461d58384a11f050444d508d8cee2262845c73d0e72))) (q (q (ReplayFast.packedGroup 6 0x1e2c6498c950f1e4c6c6fb85a8a66f01ec0d88182a66b227c86d90ed09a63e72999cbb711462f645ed9331a16a2efc5d08baaa65f2f545eb90b5174246ba996d17b12424292995c7db06f222a2957c6650102225a842c84b0d361e8a992d07715124c9484252b39156319c8d08c68a0ef29342ad8a4ea33f467c4554eeb9dd6468c83b529da53a4acc450519b988a310c994919b255e2282994d2ff112d4c9e67b8f14a64b3c1c8e1532387524602990c2a3053a44c298fc0431ff244a298ecbb7177d4c6e3f787ed1ce94bee97d9168a6331a643d153179c9a390439753159bda37dc8705293a526229a6efcddf1bba4392989d0eb1bd6439293dc8970a2e113c93d890922b54c4628c851b116d49ee93d8896a61f242c7dc530d9c9a391c8a9530b9132145425090eaa6133fe40209128a60f0eac1c75305894e463a7b8c7f90ab23dc2981c1f3260308448a852ffa5fe1dac17988a0a5ff1d9c45252fd9b520b247394f819f02226a97dce4522d54be61ee83daa5ef148428f88b6a5eb226c2e7856123054bce3bc8838a29345248a552f190c24b42977c2711ce54bb61fe83da9d87173c2a98ec3120a16b2975c39111694ba67048e1321c14b9e2e78e74a5cb2194971c4ad0e594b867068e0521c14b7e5578153156141c6582862b160d3ac68638a9d23713bee77d8eb120e14b760a680cd220d4b6e5ea92d997562efa96bcaaf0bc22ac296acc930fde32526a1d1651a8644c2956d2ad11394b467988fcd1e861aac96852d39e623f32968c4a31ce94b3e0c38eaaa59b226c2b191691c6245e2755c8a91d5623c488f52cb8aa617842d552c98e7e128c39952c798ee3222962cfeb20314b0e03d81c321754b067858ef8a57f2b6c57152bd87ca0f6a95dcb050c5e2c1a712d17d1c4a4292708cfb91c2240a295ccbf517f94ade55785d915614ad64548c851f4e47a46458c9b250d4ace5b486a516d54ac6430840311514abe621921918894ab625287331c2e45f2941c3632505382e39b8e0b0e594aae35187aca553152488652a790ca12b47a78e2522f945264829148a54b28ac51492a38196034473952a1a21a39c294fcc1518514a765b4926516d54a6e1d490fca533084c8a852979be237a487052959e621cca949c2e51f6d37ce2d28df30b554a4648a85a6a51f31ec946cc8b19354a2e2568898a5133bc47395287a37e41f47d191bd1e163b4477c52858ab2168a941c36111694a066f78df921c149fe3128e74a1eb2b8c57c5231a46222aa85ed0bd125243d27b9c899095a1ccc7a88f7321d5389e3d18e2d0f5538ce7198e2722fd49f6873890d21b937d687c8df522953fc64528f211e6212647f8527b889e145c81d52799132145425190eaa4ef22943518857205149d625490e8a4e7225c3b0845324e53e0e28b8f82a4e7225c24d866b22bd49c622f91851bee4372937c3a5072243f2936c89d0ada12b443490a4a4c719949315247a472491a935c5590ffa1ea27aac8a510ae42fa791cf2305d214547aa52698cbe3e62933c09f014239ba932c6a703fa2292884c7a9247237c46fb85a2a217442c46d9108a4c7163432c526181aa034c45a525fa1b2247c8ac525d8b2e1654738501b912e406c91c844d2311496e45b8fdf0fe61e9a92cc6710cfa3f7a92bce0721ba37e491c52559f2a226a929c5910b1e39c2928c101228d493e87f88ed220149367048e1321d5492e2c78f8aa493225c24b85151e71491e3d587a90d3e155c73a4e4b8f52392c3d152458ef61df473852438d3245d2920c65f2092437a91fc397246148f60e588b4a47735146a4912ca4731f5c3ec8e74a327127c8c95237a0923f3a91ac1ad20793a7e74f88969e7f3a848ac4d33913634cc79f523381424872918d11311be43f2862c30f218948be0e781d1116948b6338865d1f2d48ae33b889ca45305940b18e6ea44f3a8486c52258ce2196c8ac5223810245da910c3e307b5487e03a9036a43b00dc0919128a4371344874521985ea1d8c45252178f021e0c7385215913e163432f90eca4270e5c4558305209d48461cb9110a41f31d46434ea398d6311c751520d984230d2905cbf9182548265fc8c0ca0eb2f445f351a7a1522eea8d7cba7177541fe5d38bc0a103420483f4f0f96162c7a786cb0b16493c268d28af4a35b2b7c57a51b195be2bea77acef5159546d65468aa69e0b3c1455051b9951a2a828dbd1b72372308a8dbd1b3236e303a8d9d1b3236a2fea8d9cebd23662fa275ecebd23622f4a75ed0a91d7a2ef2854d0a9235a3c247868b70a15342a45d451ada35a3c3c8d78b36a35b46ac8d68b20a35746a48d58b0ca35346948d48af6a34b46948d38ae0a34b3bd48d28acc9deb3bf477a8ab69dfb3c1477e8aa29e0b3c1483a8a8ea40f227c2cb867909a619327d8c5950efa39ec2b485511f613f0637f848f1cf217fc2548fc09f1b39ec3c1860d1f19481643d86b4a40721ec234520190f217ba8ffc8790a7947f60e980f4a3f70bfc10d51f985fe01328fbc3b9041147d61dc80f2a3e7101410351f1880a03c283cc40f06f93b96206839ea0f710341024eed881a03ba77dcefb1dd941c677d8a1b20e241ec5184f059df63c147728a1c9feb3fd483c51bba37641e28dfd1bb237d47be6488ca0a3db323c65051eb9922327a8f4cc8f193d479e6388c80a3cb) (ReplayFast.packedGroup 6 0x51b626a8898a8d7494c3348658a87b374ca1e5469863e0c5c9b988a8a59b4b34454530385024c0a9f0d3e11155488e45283f124453a8e44f86791d454e06432889d10c24ac49c0537582424dd2953d2a7113949562c6904924a949ae1cb926aa4d349a444f5225a44a227aa33c5f90926486a916d22d113d51964258779106d484690888aaa47f48fc455530da13a0e32987c8a907fa426a726c84f07e94fe618d93f89ef3324c64a905f1ef1494618b9250a29f453c452536da6da226a723ce47114a3934987930ca17b42f4450525fa4be227aa31c5f70a9a163c88654618bf2127c245921aa49f493c4505213a42622aa76ad2651da9517e932888f03fd46d68e091b4a65b4cb444e545da3fa0e8aa2dc84b1c955166432883aa8af0c54a2ac3171cdd514e2fd8836a8a340f4887544fa42e20e2a26c6a31141512e379886125e551261cb9112a88f0c54980544598763b8aa21c047225136ee6dd88b4a8831bcc4328732a87f114c8d1912aa87b48e42ab87a4a8771544886518f8922463aa1cc55d255150de0aa814f116950d68cd91e4a8672e8c5d55431a02e22a2a0fd41f216222929ced39d08c6226a6aecd5d1abe05faa17c89700f6422276bd2651dad50b6612942ba71630dc7bd54298fce3252801caaf20062ac2a13c51d1131442e885889c9acf35946b5817e9ac335846b3817ea5cf174c9735425875622a2a11c6030c0239c2a10ce311ce950167f584ad2809507e60e82c9183d4d2e6968d2b254a225c9ab8898a64f31cc63b8c8d23de46fc7d193271da246f49a5907ca83b19dc44c541b90aa43daa0cd0db1246455aa0bcbcb28262f32a0acbcd179609d4451541384f2228a906d20d2565504644f858d0cea43b2a07c89f21b22444876540d91520d9c07e8eaaa817369473952fd983a4bf460f5409913a2bbc859940795f22c3a9a2c45326893d961f8808103094a3e9c4928ea723322c9c85009a0123d9445a5021835e4082a02d18703622272a01c28307ce0f6aa00d1811b3a447a9ffc5550f454ff644d85cf0ac245e29fdc89d262638947b94f9b9f3622729fcc28927ef07bc98053f5909a4d3a9f9c03722554bae1ca92eaa14f2c548538aef15f13f5e7eb8898a7e3218481f5071a0e24aec73a4f7986ea22d29bccb0526f22c1a9cdd39b1ef14ebe79e93aea7df22841cb902a9a8f351c6a59134a7db30a464d8c3b19163b8c9f5d38918f54fa622485a4a7cf23ac8a053e582063aaa9f1c4971ce94f861d89210a7bf22a41d59180a7bb22a41d5911ea7b70ddc3ed88a8a4a3048492853d98ab61e829ebc60510ca2102932d2650d4a22829e8c5fb0c0a4f427e7c89f24a63f3a9e5cdc91b8a4f2c44f53d58cee42927d5c8a922e6246c8b84d4d9146226c02283b11a6235347d553d390961de49e353d1a782227274fc0831d3d4f3e98d93cd9cfe39ca9e5c65f24a6455a9e4c5fb10a221029e3c7a5122e1eaa9e2c60510c621029e1c039205740ac45053c181ca06bc80953bf820246028bac6ad22e94ef64268840a777225c01c82f122594ee68249110a76f07340bd53b5807239ca98cce71242e4c629d6d3ad113d4ece2c685aaa7631de49d7c86110814ea63bc93a8a75b19d490a53ab80fe45029d4c8611f0e21026fac8a705ca0a1c7db514ba29637d47268e74a74f218c41a512fa262358489753a58ff6443a821c515208536060bd8d8102fd4e8e45081f522054e862ac87fd0b494e7e3fe910ea73b0124451539b842a228a9ccca171df54e5e1f292eca72b229c78e9292a7270f9c8bb5391993641f48de538f8eba1da445b5287914a4c3c8a9519fa33e32348f7934b250d3a8e26490dea56b467c95a51e3a33e4a1a8ddd19f2375466e8cd91e2a5674acc8cd8ea29dc3467c7704f7ba3363dea8e0d0772381420694e9080a15341dc94e8eeb21522f02780d29d1e0146ae83b8eeb23562c9277fd29d1dfd473e94e91ce9d5341dc7544f07a0ee3c1a8e1d077238546ce775929d20ee46cc60651a79dd641dc94e91a69e1341dc7758f08a35341dc77591a89d7b3bac83b929d1d7a2f9a782ceeb20ee3c129c6ceeb20ee46ac58f4ef5a0ee3bac77a4efda0ee3bac77e4efba0ee3bac77d51a5a0ee3bac8d28afaa38b4c948e251bfa33e46fa7fad19f1fe9420e8cf9082a0fb467c83e51e7a566479a8f2d2b323c93b8e8cd8ee29d3b466c6208e9ca7174acc6365389a56631ba9c3c4cd099e39c29c2c76921ed4e0e0819146a13f427c44f538191524dfe0829104a6fb229473893770d2e40a29bdcffb16254de631986311ce9453e8a98929229d4dde37c86fb1ce14dd61d581011d314dce43192f390964bca9b8cda11ce54dbe2d689170b4d4db688b88df1f094dae45583b1024637f29b4c89705d200dc8985367960a071c5835365842a1cda9b1c8a104d200e48805361914a02041f89144a6bf18144328834a6bb1294398535b914a0b947d7535985a2229a9abca2b0a3a28a286ac9eb13da43542658896a6ab156c2ac8182a6a70324063903ca6a3227c302889f1faa19dc48f864ca69f1de491c87a8a69b485c8428e70a697326c64e9017190a32229a4c6a11ce94d1e22493458cd616929a1cc93263632529a0ceeb20ee3bf47fe8ef5218e2a7299fc26504ce22d299ec081010640a299dc897225e23348965339992a)) (q (ReplayFast.packedGroup 6 0x559c86a91c3215146ae86a956723554766ab991d89ec355cc7b051b3aae64354ab391c32365469e86a9567234d3c2686a95671e1146a686a956723513c1686a8f04a71b4354ab3938c9deb4354ab38ef49dfb435477e4efba1aa3bea7fed5671ff94696ab390d523494716ab391c4a64b559c9928ad715d93e8eaba8fa29da355d4768559daae62faaacdd56715a55666ab38aceab2f55cc5f64e93a2063a4c6d39020a4ef1d8493b55959152158c3ec8fd2a4ff188c93f559381ee451a75ed5672ae643545db8ebcab233fec577522b82b648ac86c558faa123a0498d5535aa6a49a2ac6cb1115b646b2ac5d50b2b13212c04088a4ab0f54248915585aace43545448ef49e1b3c347885583a73a4042ac0cea7226955fe4508e731e2e07a4880557d81d25432abdc84f06721a8c3d555799ad2352ca05557786720cf48bb5575aaea22a466f886b19c155d666f947119c155ce4538be12ae62f8437b8be2aae722941438be2aae32bfc853556f9d4a51c43e08eaa9e733ce44818f2eaadb132444c556b8c4e06f444e5569838e07147395567958a5594563537b913a2bc457e937aaacb227c303815d1139403e8d0900eaac746648515561a04242eaaafd219114155766448c25227d556e9f58c8aa257468c89553f385e24fcaaacc7d70f55555e7879080a7df2284739803927dd55568108e7300fe060aaa9c7d7278d39067208e4f1f55554658281bb160d553e56d8ffb15c6501a721ce431ca23eaaaa6c927113d552e45486ab1f5639447e65549945628a4296852b116d551ea7b910eaa8b22ac186923eaa87228c1d890f0aa8303a48cb553f91460ec4878553da5fe458aa9dd0d51132285c9ab8efcaa7340848295399a732435686a8898aa032b9457c9500aa6f4e2c5e15057914a1d8424d9056aa6b17dc2fc8e70aa673c5c0e1933eaa6322947ba8f7f0ec61c047dc528ba3324a2c7b4552f9d3e02048a9552d9e621c8c3939312aa57468c9b74fd39fa624bc8b455298242048c7995527914e0be41708f74aa4b48e4a91c55520b549b644e868124d9520e16f9482aa433c445878b22a93b18a489c4f139b0a39ca89fd42b18ed35968bb8d65227d3c468e18f109d77470c8e58aff1d762c4c8e78b2723aa3c4c7b0938b23b62f0ca1a8bd923d22fb4a4e91e2a103470c840551fa3863c4a8e6d1c3239954768e18ebaa34f470c8d34ebda3863af2a8dc84326215466427883ea33b159c8ce55179aa6355c8395515912e1d84229915eaa2721443798838a51f0ec477451d797562f14a8891d117da475c60091db182a50d461491e9288a4a3c8f15511978a4cca95fcb13214e42cc95f550f8c0a21dc42f883aaa1b0fc40bd550b909e21340bd5509a7b64cac73951a1a34222aaa83d4f7072e416aa82d4fb126e53e2a81caaf0bd22ac2a80cffb161d53fe6398c76a79f4cac9e754219be650842d554fd87c2459aa7dc7130e1e1e82a7cc7130e1e1e8aa7bc39b0ff62282a7ac73f1c0a1ccaa78d1c3190622a48d88b0f16463c445d58bbf17aa2fac5fe8c11184a50ac77b8c8b23de46b47879081235e41d4904920d18f23224a7854f38d0215b431054f1993a41f47fa8fa325823b448608ee1202e325a977cbcb179a3acc97754ef90964ec2a76cd231a3e3ccc4535183a30645e49ce909d21e153ae2d694e9920a16aaa73c65d0cce22daa72d4cd1d6d4f8e9f188a4a9c73a1473a54e1a6364f629e7d3db279d537e6be9120a9bb0ea41af54db9e62522c2528f42a01f412480754d9895243929f1d3e31e41535e97d92e6a91b229439d948ca9ab320c9098c72a6474c8c45454d39b8e372c2c5854f0ace52faa68c8a31e2e3eeaa67c8a9020a4f7aa66c1b3035a22d2a65c5fd0bfe39c2a64cbcb205a2f32886c56b22195316a6288a8a98f02bc0569100a98b0ed47a554c38e0220d281dc8972076240492451c3966251bc59751e7a3ce470ca608aa4a387470c55e54c1955e2ac454e88e1153552fe90b92a0a97b0a0c94954bb8ab21a8ca5cc7a1126e1e8aa5bc681113152d6427884b228152ce29185291ce936360bd8d8d02f952c62648898a95f055c18b9382a95b05eca55c8e302f152a625693129e9722a41fe8f4aa5370c4c94d54a78f4a24ac3d454a589a2134c73854a3892243a2a50c72d12621cbaa4fce73204201fc6aecd611ace35748c3549d9802326c60a8c8b185251149f54ecb9d962282a40d481114d526e33b84c921d552662648658a92f1bf47a25495a856524e8588c24a9131134a444fa58e8a3e92a48c5cf0aaa16aaa47d1991ee94e769ce8898a91b1a84943548b9e6239d43558736a91337b49b75487a47215948b85485a4ca440aa41c2e7116952061719162a077225c24b851520754d264259239269e4f4c2aa9348a8ff06044688182a8fb2c140e28b06a8f7229489d88d1227d471e33b90d8a397472c8e38b05160e2bf457888e715dd51e642687a2a8ef456c706915e9e0320dc492883ea7132f2c5e690b50dda228292cc89924b2495a84ad0951151466e8cd93889d3b3a749c451e59d3a4792788cf111e013aa67548abca3cf470c55f5389a712479a77bd38918f93dee7bd8c2118713bfe77f929d1dee2ed2a3aceff17614e2e77f8bae9ef73dec9c54ee3987a3b8aa39c4cb113151c64368403113951be0e6866d112d) (q (ReplayFast.packedGroup 6 0x459e1f691669f473e8c78a4f5590ae3d5485c86152a0959ee0ad9402ac2f3c34b0b91aaab7f1264adf5045913a129439f904522f959e6708914b1f7159de39f848d229d59d66128ee2ace71fc43e987aaa023226c33c9010ace351d45e14e159c2a3f5ab37cc271dc55866b0c94c8acdb38bc73a52a1a4ba4a82b35c4970e7e1c8277cc5f124fe185a785cf0b1df159a651594b31451599e72d908aaccb198475156639df646e2b30cbd92b35597e6049208acb35764b2c565d9d4241cab2dc7d92049594e63c8c89193a41f47fa8f0b2ca63be2b2ccbab2c032f0c5ec959723b65802b2bc3e7010205fab2ad55720fd49865159261145158065df959b2bea3054b005653a1823b8464b8c991f4e31cc907565197425932b02cadb15c646c4b02564fa0c63a2298ed31d2be9593683f959d176e46bab25cadb2352555cac8938cac933794a1155efa99a09fcaf75533aa66070499f54a3899a528aaaed55d192d476664993cf192958ce5fe9632a30b117c8c24eff851a4c0289fcbab17b22efcacd95f5182a44fa915d46d2aca48aa982cdcd1b8a4c12a69cdcf0c12534a8e6d1cd1dfd5476a8e8efea39f47348e74f03aa3a473a7d1cfa31e053c2e7d18f0aab2f565c8ec5647ab2e300aacdd59718013aa6754959aa3cf479cacd551f9652547aacccabb2b31590eb21889caa633fb4a9851c7a38e227aa92c7f917962f343779525205958f6b1e88a69e233c4445354bda97a229a814d029114956eeadd8896aba3574445253f3a7e62282abdc7fb2af55916a5e88a6a5374a6c4555081a51e22aaa4dd49b113150f66eb943ca7a355949e85409a3420c82afdd5fb113d4ad624792b4a4ef49dc4524f399e72225a7e9cfd3115150e62c59438a6070c249815375a6ea226a925c6010efa15ac9254ed38ab63b4a76ed39d1db93b7e9cd8edeab1b5634a045501aa02502289fcc2917fa511460893eb184a44fa787cf0f21013d561728f54a5a71ef4969564395e24deca8095e9964e2c8ca8f95e8ac83117c86e563f8ad64f52b0aca2b14525854952563d85060b947db563b80ea4eda9eac89d095a4f52b1ccc2918123052b1bc20d22a158d633b9312a8371d94a0d538da71a4202b19cc29182257dab18c4ff0cfa13ec8458f42ac5f2c3c786558dab1a5402af7d5ef204158b66048c10ac573e74a7756298ab605ea788c2831d9146ae8d58f10ac4f378c738562585ca3c747db50459c1e453a8c7c4a9231d4ace44c904325664112946cc83115231cc80b928cac474a64a5050ef8d0a43bab10cffd23613c3e7848ffb1e1d587e1419480a0231184808561d88be43828ebd07d1dc2475aacfc4a91fad56765eb959cabf7132433b95faab1b585c58752dba5b65632960cc7720fa32247fa8c971f464b02af9ca2b145257cc952513fa27e567a8e3d4a5238d519e2539466ac372fcca7856199d064bbab0bd0b315e1583eb079080ac2b3a14a595613960a2c1c0de81bb1e2d584677b8c8aac1f5794787560d974622844518bb7216a5712b05cbbf2be9582651580d514515076a0e9607a8da4362b02d4091ff62c3ab01ce831ce53bce44e81cf1de558066148bfd288a304474e942d233d57fe593951eabfb324ca848c94abf717c43309158abf32ae4acc53a384c64e8aafbd445184a4faca159326abeb2f54ace55f39d0652caaf8cec1247157be13e94ccabdb46e47fe55eb82be05847374ed1839e441a9c8cc151f4630a478194451e2a4fac9c88ed0abd34e2c7889572a24b098c89253ed97b2476cacb9435180247a460a93ecabcf3ff45725155892e4552af2cffd23594e265e58bcd27121ba445b52c1a5823b84860d0c11da1578e5d68bbeabc33044aefcbd52b1b56745fe532fa65e5672814c84b205141c694e8e8520e150265729408a7db4fb48f1540995de502457c958cabbb3044a1655dbaa422eaaaeccb231e21575e7fe8ae515f1575650088971132285c9ab8f089d9f4e7476755d3a5b65672946d1e927d64a348f155d18d46212c70855cf9926563c64a55cd8b9e15542d4519389a2464aa7ec1cb05ee53f2ae5ce712b9312a4a3351a7a34e3af483a95c7a16a2e828b3c2ed22cd57168d79074a2eb1a5c8ba55c388961692ae0c45f25a156fe39f914ea8a72144a29556b960a55ac58353059f1e4c12aded0050bbe39d28a3c0e9228d56ee226851723113a4e0d981ad1142520c74955b9a6224622adbd199214556d6762889b1cea117c71155b39d424412ad8c6ab1f9956be8219188a6bb1cfc9ae54a38c06528aad6c5d3089a169a96dcbb7114622845d190b525b556ae97f8fb6a94712aca5155a9a45e533482955a789922262ad2d2ff1ee949de24d9276ab471244254921aa3af3fd486091d6ab4335a473954ef8de653ba997cbb711462eb45df932ea1df1dbc87751b7835a414a814c6a3205141de6e98dd70aae4d3aaacc6a12ab13bae95883fd107d4a765829569160d4ace48690e6a38737ac6fb9184aacf3a0473a54ff81fa446a97cc3f925f14ad62f99304a3af3e8c76892c0aaeb12b443494a0a37b46f47685573aae655d48eb519faaea3bdc8cf92b529fd53c6aba957329e14356ab990d52ace470c959929d1dd641dc8db8c349d7755ccaba8ebaa64f55d4993559faaea467a9a0d56721aa4d028f1d57523c541d6ab99074a153) (ReplayFast.packedGroup 6 0xa347999267008e44a48d188a71eea433c17690fb073a504c698531d849e2f2c98e50bd914211449409313217a38d4a5256bfa50243ea816c6f1114212b433b8f27294a112cb5196b3249a379474b902d217939163d193c70a9e3914a529313249a39d2a91c869249612b433b8f45294a548ab5acde521f1548e256931310d24b24a9156bd863e46843fc88a710d2492c256867707a60f1482395291e665af4a5d93ff2d6a3dd48cc8f4529b652949894d9f9b36367c74b56bd9cee21a425688572d6a3dd48cc8f431e8a1c4c73894a5284649d292bc6f111421fe43d193c70a9e3c9ca52844b21f243ec6f29256ad6b011c89480b701725ad26aec07b1ab95ae665195732d725762a91d2392a463dcab5dc3b121fa500c1178d9121e55ae6aa78a891d6157a67588ae726f6553caf455f18fa61f54af856b791421fe41ce81cb2d6b3604769817aad674e7487256b1a8de199489856af8e7a4e2475d56ada7363a5ab55c89d07fa041483956a98e163cc4b53c5550f414dfe44e83fd26fd501e57194072bb153f61cc94fc9d6346d4afc8eb12b315a960a39106ad4719dc75656a1ad42229ab4ac7fd21f9537645480fb06ce3aaab49c1af2d254aa62af92a8a763048c737569ba09237f2a01c3b126d648d46fe5249913a04148828f53008a4082b50d6a1112e1994932924906260c341ea88a92b4e4f4c3ec88992b7648e481d92ff22c6466437992f0a4932264b5088970cca0ec46fe90492a52569c7cb90fd29ee4994add8677113a492442594032d33375c6ed855528421e82924c677113a056c44b86652b7653dcaa292bd065a2284958930f0ec2114c37990c9249238a427f948aa7934a1c9ff8f30a46b0484737540382b649943798f31250e0aac154940325da458c95888a923324b42abfc55b113a056c45082e911320e641c9968d0de60bec17c94cd25a23adc73f83df078640f491781c91de6408c99b9355026204bcabf8075113a226c7379041219603fc1d7923522095a4e0759012ad435a84450968d05d21bcc93283b111325a4c42593c91b2a0f5418f968ea79337f487e81212a5241241c9839929ee3cd4851946d24ce466417d82f9245a36448c693c91056249c43b8875278e1e8c2ac96990ab6056ca6694c51d6e1f4c1ef908b116a54bcb4d53c9a31a212c44c86f324ca4d4444e94c527a61de43ec87a32792156c9d85699913a12b433b93faad3707240c1568fa4ce3edab46c04724654ec644e815b1096226417486f321463edc8cc946d24ce39f46c881e9298a46349d8962b25a2117473f84472042404c1e1910b1fd64c4c87186351bee169ab49c30d11da0e3c091812103e25a4ab50c3b12d420f54a948dfcad431bcc93290a323322264b5090a311324664379926502b65a34415882110ee21d440b92c92d1e3654189830d063e0f1c93388a9278e3edcb3992390faa1fe411c876321723d542288ec11ec64cf487d908b0ab63adc9db8dfb2d395a3eb46881710ea21dc410882b02b6428c44c82f905f646643799265076237f487e936b024208f43fd968f02b649941f292f9072a0e4419d92eb299a48bc0e4818500ea01ec99e8e6f0ec607b4b4d8fb6ad1f4f1cb4783fd020a4bb4a0183e12d32041496492650fb63f2c3db94dd1cfe3d049728d9b1fd65a52b47cb1b076243f411e8ba1142e3bec8e091e7264a1fec7b1855915b62b9c8e58f030de622648cc92c924ca4ffca6493c7151246d44548c83202e59cc7e587d52a063b04afc8a2b15c62bfc85395ff2716474cb4795d92c0a553c9a08af1140612b4a4d56a1913a219430284ad0cee38949648f5127f639d4a36845125023edc11c87630ff243eab4fc30d21f95a7633881b51d0d5a5e916908aad3702a48838147029a39cab46c15b2146466437983b12d1a5a6c1fe810525da500c95e884f07c21fe494d823d2d2e5a62b4dd0a32d1a285c77d8a89236a1bcc44c9199115221849648c8316363fec8e091e7264a49944258779202e1fe49eb93c915e22b6c8e48ae715fa2c4caff91cd1f96374ca8194c92bf2553caec947523a65a3ab4cd30f264650046d68d911daa0e748f983a0ad2f0414932886127a64ec43ed87b70fb21814a6e8f41204a366c7f58e7f2d2b4084885564f8bce40146fb8dfb2116593ab49d2671e695a462fd865f2d115a3e73f87f92162302461983b1194637f487e8121067a08f46398f6317425a3c5d58bf32a223d84acd91db182a50d461491e9288a4fac6458c9b20fa3fd478590c11dc2325c6448c77285630946088bfd2bea2edc5df4fcba91648e47e5568f82b60aacb1e8eb724ce07ac810568d82b6428c44c91990de649948d08d9506260c3418f83c71152499c42593d310c24ec43fc8fb727924b247b1934904721d8c85c855b08a24cf439c90fb276e37bc6fd90f724b2191c9b7568b907624ec41b5689a2ae244c8765687961e547aab4c62b29c655a2b1fc89d10d258fab42c897089e145c8ad5683895a45f284ed09d1155415e4989056ad032f64acb52fbaaae42ccb254e099f1e38747a7517fac963c248599556ac9338ecb24544da89a43e2852d0a522fe382497d567fa73a3d7ab3ed2ef1d025322b19cc732b3630548ef94352c65582e4518bb7216a582aa82c60510714bee8b492fb1c6639d2b3cd0cf2cf13c5643a866321d9))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8433284530de649941d896e321f638a42d38e5b1bf63cc487b96ff11315c163b086f31ec6212c2aa966b1ce95c1e8d088a1112e114c3b086650de6432426496850a32146c727830511522184b3c867d09fe13ec9688f431c521cf43ff87f5116d393e45084530ec2212c3fc93c727fe43ec7279042adff228444b84532192146428d90431ede3f6c7e650f790ea211c87b54f99132387cb5086f329f25bfc8d0935f065236548d08a171df6229c45086f324ca5afc42587f92aca20fc9ff92b110c222a4082831724ce5c1cb82945f2146433ca98907b0e4e1c8c798829508a20a4c87d8d552cba4a02b80c84b106d5bfeb7f83b12e01519645382f92a4e428c6c99266adff5bfc57883b12dc653e450b8efb2382479c9928ba11c3e37f487e8b1b02422a247588ae926f6472c8e795ff27165194ab285fb207e463495888611b22366c45494031dae041403a820b23e63aac8fe83a11b5a5adc1ce503f96360ec46fe8a891d62553caec812126d643f465196a1109631ccb718c33114e2e8437990b118123334932903f11522edc759966717e60aac14f8eb5272a428c933919905f636440f592c9299e42f41fd8dad20ba072c6c0949f02f639fca705465876237f4090936b21fa5a8442588a70de620dca32883b2d121e043c188a9231a4ac4a378665294a04146c88d9b244e3aaca01904124ce4e047488dad00ea549c81096592999417645a94cd039205fab33cc8511522e8458d8a891d62553caec8bab178a474465188a12d7258046498c9525aa0de4b3e565985da350ab7fd4f92d421bcc3028865109620eaa7cce1f2d425534a7c96ff23421bcc432884b10715bfe19496bea9f35a8470f8a171df647048f388a717420ec4b718dfd21fa2c6c0908a891d622ba4a7c8b1b1742285c77d91c123ce0ec45448eb115d243f470f91992dfe5a841d890fd2dc65534932833d26e55bfe578937b2bfe4e2c19e91992d422c6c5d08efb2382479c99283b11bfa2a247588ae923963c0c090936b2dc6328c70f954d1866229c8588c09199a4994a25884b2dfe463440f8d91049e1e8c9338bcb176e15649ca91d52a9e5962b7fd54d289632144258c7316362e8477d91c123ce4c946fe8a891d622ba48e58f0302422284b718ca310ee21d461988a70de642c46048ccd24ca4b2441c87810f06529491696a72b862b6caa796b91ff657645f98bab05560ab49ca9511178a499c8e88d9103d6565c85e91db286a47a48f18c9b19164faca228c29182a591cb269557235a5bfc9a08a030cca1d842299667114219943b084532d324dbc87d8fdb20b9599e9b790fb2cce3f32a7cd0a31b260a7c9338f7529f25a8443b88752a9a229c432833d2d2d53e6578937b2bfe4e2c19e90fd1b722fcc58d8ba12382479c9928a891d622ba48e58f0311425b8c43b88752a9a30cc45386f3216230246668c7328be5a5ca25884b217242fc8f9881f11523214a7c83a10ab20e7482f96b8ad7f36548d08a171df6229c45086f324ca512c42587f9115220e49ff8105062e4ac4933970728be5c1483d90a3219e54c414a82931aaa1c9c3918f311ab641cc2288ea12d7d5c1e14f9292ae0b229c17d8ba12342499445087f910961e8c2ac8b1b1ff62bc48e091e715b62b9c57e8b132bfe4e2c99291c91e063654454831724ce549c2ad8105190a31cc6518c330de642c46048ccd07622fcca2f820b20f647cc8fe829507425c145f98ba116363fec57891c123ce2b6c5738afd162657fc9c5932523923c0c4548317190a31cc6198c09199a5c1c453926711421fe46d6839d05da3edc1498d5b00ea5adab83cc932ae65764aa78a891d615c168878123246a410454480751de63ac4aa795d92ae63de40e582ed266e57f473f93c91a855ade6db96b6ae0710040e88e90ad2f36e4379945f109642e48f9883907421e043c1839d294a3a2cb4b5701867a43f2b2ccbf32cb15bfe51492a5015606bcb7ecd8302f1570e32f85592b86572ab53cc93192a4d0c3f5878f08a2593c2d450bd9152041488e53738de64b949cd8865259212b433b9373109622a441c81051c721e0c88e94a5217a4c6cb538f729c3f387c44c56fba3325bd4b7ccf45294959e633284c91f2d536e44e860510ca4f5475286f323324b94a6d939b2239387e44e84ad2d42181443293d50cee4a9c45386f324ca0ec4425950f107620e443a91a10f02387cb4a8dfd294a04847cb922d0cca225cb7a90a31b26499ca018f751cf20bbc17490b91ce22284b3c8f3121163784b7bc6eb21f55bd68cc93faacf3229c93290a31b260a7c9339678ade739cc78b804504c15bc6b4a88570ab252e2b77d6cd1e615bb62fd94eeadd74e6ca6256e99be616aca458e311c5e177c845916f116d5b9e8248ee8adcb412484056e3a9ee43f2b70c5f10cee4902ae5cf272b955b7e2f8867721bd48d60919234adbb53dc8885149a2922282b6dcea50b763a62b6cc65f276d5b5e2ef908aadab2c6cb2156a595123ac2a99d5332d4a4cfab69cca320f95b460a5936cad9f213c9e356cd889a46246fb936ead971fdc45b56c9a00a169aa14d42919253b368d18eccad8f39bc7f596c582c24062759cbab190a2f0c8e88c73010201ec5f995732c023accafe56c38aaa1f643d354db895a21a439686771c4a58fc85e94daad830bec7ba5413914e) (ReplayFast.packedGroup 6 0x20e443296bf113953e644b8e4f2311387e70f832929f1387eb508e1f23fa225c8b593e929f15ade44b84c90cca1d84a8a90c90e2640ae27f84fb0e65395e9cd94a0addf48d473780471ea54fa633286f3066a212c9f888a9020a4f74a388eeb10761e043c9879927d23e72a7cc8991c3e5a848b593f11152041442591fd112e53e437992650762229caa6915523424d7c41f88371dd6559483996ef2a2e35546d18fb5207d5bbe6ca9455246a011c7da8ffea70f212c41b87830f024e1c8ab56cb829639ca89ec2f9227940fe082910503663bccb819021008a4db47db81512905368e6d1903ea2ab225caa684c90cca56ec9f888a9020a212cb4495650c0a527c958882327023aac83993c7036a3fac98d873f0a2a4552a4fc6f3112e1994b44860f099256ec425883f242e59e491684490cfa4dbc8c485150a3613fc27d87331ea21cf4798949f0bbe5b2a8b5d1fd29f2387c8b58329247d45aeb508927112e1bcc425944b115245ac8d0831710725bbc44c8d1b2d42212c3798927107221649588865289622a4082887710ea225c3329265099256ecaa695171e3e4a1c9e487390fe648b445b56ef9b2a249c3329455246a011c44c8ea32cf23a847ff516bad42229c493944b11525c0c082889710960ec433286f324ca4dac87e969507320e4cb4c916b112e199493281ef2b4e5bbc943516ba806410444c88970cca1bcc93284c92b7659e47988ea10cee4a1c14f8eb51e3653346a99052aa9b3a84b3c51fdad4247f4aa693f0a9174b5ca81948aa2e33f348b8916b1cae422a76bd0bb20a651bc7509334a8cb0114698554daa9a512a8fed1fd114d4d4e9a980cf2a1147f644c8e1f115253e4b4682e923fa0414b509265076251948d08d95060a0c5c737926710964f1c76b85fb2a26156443292b128f23edca7b8d551ab640ac8854ed7ad421bcca3291a1181242c470f94f9190a22a408291fd05d25a34b818317060a31cc6ca8e6f24ce212c8208b1b21fe4d7c7758ef324ca4f1c1d88ed71aaa442c0d9902b2a4e40f276bd46529f222a417483171b2a499c7db54559b2a5152815c1b1035e40ac01c8ed7204143fe56d91c51ff62e8c666954d1e3e30cc7db9527194620e45f98a171aaa2a2443292b11df646dc8858f0715e23ac40d881af0366479c8e48ae926f6553c78b903d1e0657fcaec90ff271655cc01c95fca8cb53e4a3288ed076243f2a32d4652d225ada726ce4d03060fdc6c191f51da546de0e791b6ad6f5adc76a809f2d7653e276ad4f92d6e0ba47ba56b787625a843798e1f29f25a34a32884b2d6e0ba4454810524ca466417c82fb1daa51b404f93512d2a30cc9ef939b1b2256a491a8eab1de636cc98353df9c3e3fecb50884b23fa2e8c4548105190a53e437990b10762463485e93df107e4b241fd90fd280608ec81e81ef17e65c2276ace1f1636285c77d82fb05f20ec4b5086f329f25a34a32884b2d6e0ba48fe8ba315b647148e091e715ce472c78191992d42212c1d88e1f11520414a7c90b50de64994b4a8a891d622b8c57f90a72bfe4e2c8e98ed52d2a212c63988a9020a321437990b1181233346c881ef231a42f49ef8bf3107620fc96483fb1ec2328c87e8605207a476c11d8af10392553c82f95d917565444acd8c15185247948f491e31936322c9f58ee3184a3044b058bfc9dab3b549cd92e52b523aac779904f1b670e641c9903d248653346d98eb70f4156a608283fb28e2528487e8feb07320e4cad44ed587625a54b50884b11520414379918d27be20ec41f83fb21fa500c307903d047601d490b81ad03925ac4898935527d15196b50884b29f20ba48fe8ba31c3e22a40828c850de642c493283b12a9a462cb4a8c3321fa04841cc823b0726519476a92671b22364c0f7918d217a4f7c8518bf310720fec2009199116a402496497090cbe15643d08df326353b56b5083b129f2462c090946521fa0e4c11d83992d2a212c70f96ff2d1a0ba437992651e3e3edc7ba8d9323320beca018ed51ab635546a891f72d620fdcb4c96970ab21e84a3c8df3103e4b248339024ad2f22a4a668e4d07f6533cb4b910aae132c6c1d88a891e0e479c9928a171df63ac457490fd19465a5463990b51812333456d81c915c6417c5db8ebaa0bf32549a1878f279e37cc03d93530cca44d2833d06728415a5e9cd92e49c9b393482e51fda3fa226287bc75f21ed53864548eab1de64a0aa4fd6991cea169c22e8df721c53ace4548105278e3bac7558ef324870dd41b788b4ad6f5594820883b1b2246328fed4f92d42229cb46823f047208c411e8e1f115204143799265076247f48d08d95060a0c5c737926728ca3c7c7db8f7510961fe46aa8d5b1aa20bec9e393ff0f465ac42a796b70ff2212c379954d10ea21dc887883910ca4ac442c90732d923a840998fb921be1b44a5291f324855ade9af8eeb221641cc77981b31d4259e489881cb116a0dbc89191191b3648ec81051fda9f208f482788a8a3e74e6c7dd56c98e723cc422896c89daf542481fcd9b224559760a4907b828e22d2af0d42b2bc230929c8d6472721517e1b1836106ce4a0ca66922f02f201ec96ed2dd1ce552aea5593b6a7e31bcc9f850dd91423bbc37590dd0ede422ab83c5550f4238c42d756ff9b46366c85e54f9a9f24994b7f970711315bfe45094f9112e)) (q (ReplayFast.packedGroup 6 0x466445082ef21724b243fc94bb0d463d8cafb873d0e723e249e396731dde3adc8028fdf29ce5a72816d02d102e20b4410882b10ee21d49f083b12d3643f46fe922d2a52428c8cc96e9076237f4a9490a3233240b4b4d922d102e20b4410882b124e21dc43a93e10cbe18dcb7583b11bfa54a485191992592522c5448f0723ce4e647588ae915b62b8c57f90a7264a472c58d95ff239a0bec17c90fd216230246518c332bd63bfc94c915125ca3d047e69171049e22745788feb0e723a945e58bb71ff6056caa78fdf236e4754aec8fab28ea2a745e191b917b23ff4acb91ad23b6555c5d6931d2c8e305461494451d3a4be49e986a30e222e8cb0d55eb876237f4a9490a32332048487e94f726d6500c93395eb20325af47f588a1262643e2b74cf971d4219dc33c96492a52428c8cc92c9024253dc99392671dfe4a648a88fcd22e2094c39e87391d4a4db4b7490cd0aaa15648d196c92afd38869648fcd22e21cf439c96c91c425ba2993d6bd1f6e5ad44505649913a22a4a628eff2736500c39681651fd65aaa97cd2f925d543e63518fcaadd70ec46fe952902424dac4548eff2806499caf590191fd65284b7593faa05b205c416882b10ee21d4a36864b0c7640b418f83d52d7a3edc85c88a10e7e1fe4b5a502da8da18ec3258817105a2084415887710ea0ec487e8dfd29ee0484a9496bd05a23edc450919925925ad685c86a30e7a1cecb64855528421eb27c4c84b2ab1504e79895b11ce93c9e44b8665099256ec79384492312145491c9413278e1c1c3818f88a8271c243828f889cc7225c33284c92b7622843fc86a30ec2114ca8a96c32076432487d95af1ed6556428c851b1fb61b8c4298e610e1222dc7318fcca3e3215ca5d56bdad1a3cd2af4caf1113a3c1c8f3865f15b64e64af45047aa52411c18688a10d461fe418e831f24ce0c4c45491a10762548cb5e919923e20e84a094ddf8de2228435187f90cee492c2568f27294a377cb5a96a2abef22843fc86a32d86227433b8869249612b4a9194a10de23c9c9cd95f71bbe40b4b5190f92c9245f29d2cf23259246648b15633912e13243328e292b5d3aa61078e72abef1924b1f94a49f7b37ccac75559a4721ea4aac8fbcacff4d1c73856ffa67e40f48815623a1463cd48cc962324cd56be44b86652b5d51563fc85591ec552ee3fc94baa6a7559441b4da3a46a4202727c8971142393c22991889abb40846ae8e72ae03218482a554182ae55028a6c52922994386871891321c15a8673790412a81387eb468e6ea70f19949c354998cca52626cdc7f90a9e1e0c7b153e1a7c22262a2cc60528b14f869f0832927c246846cd8e1f0b225a84b808605113a17ec31e860f0c8e249cab2858f0b1a412437983b110964fc441f88a9256204146d1924903a24d4c88788a7109646843799265076253dc1cc822f07264d349ff855b2a5a4a1c15582ad02fa4084a66804505f234c29a9c3b11c3e4124b508ccd0b22163c651858d153a5c04ab285fb124e183c3028b1b1f3a39f46cd93e127e21bcc8d0884b107e227445492b1020a368c92481d1221e2b6c50b8efb2382479c57396a526f62bc48e2889d1ff64724aff91cd216a553caec947523a64ac463990b1181253dc11e8399046e08ec1c9934d17462a242cd8bab23722ac4a888ffd2b2e46b48ed955720fe57d4b238c15185247949a988970762227445481051b460c5cb46926728aa4cecb7f910b1aaa3eda9a9cc31288a58348cf8bff2bb95bfe81080cf29994f866cd90b52d425c043028af10bf62b6c8e2889d1ff6472470f85911f3a39f458d863d0c1e191c49395650b1a2a74651858f20921bcc8588c09199a49941d893b927c253dc11e8399045e08dc11d8c7315124d345d1884b27e2485c783855b0aaa166c781883f278e22a4b7f91e7154a465c55892b1020a492457395f91de64f740e8937b2a9e0dd43f69243142e54b4aff95d91df64e2c5d591b923a654447fe9597235a476caab907f2bea591c60a8c2923ca4d4c45392b305f259fa9a9cc7307260e6444b8a032a5e49849a98ebd225a2ffc9338c11186257da6cdd6a12e0218142fd8e1f1636191c49395650b1a328c48f8c091866366c8d096e515e22b6c8e2889d1ff647245d08f0311422a748588ccd24ca31cc42587f90f46156c2cd8ab115123aa47838ae7154a2bf4afc8a171626553c77d95ff2bb246e49c58bab1ffa54445e291ad23a2555cacb964d23b6591cb199435182a2fcc61482ab288a4e949f581af03624c9c977942b184a30445ff9075176e46ba6cdce1f07625a6a9d2d01302fa3a7ca8a57019c3e163c2c685912092247cb5086f32e024e9470f9049123e5a8437990b1181249941d8864b10ea21dcb4d96e7221e2c6c8d08c7329ee08f411b884b28964f1c9ff88390f4622a4642886510b216742ac9093113a366c4539703020a36548d0968d24ce515482090fe9b37225c8c491fd20855c06b808d9aa3fb1f8c98853a5ad421bcc9d29701274a5a8470f858d0b1e1644824891f1b355c068d09700ad7f22a408293dca9f3065c0c890129b371bcc1d8884b27e220ec41b88a910ca4634a388781242e22746c88d9b294a39e479f924902ae5bba9d2c8a11c3e412448f92650762192cb4d96e7274a46847b1859d29f20ec470f96e72d365a848d086f31096) (q (ReplayFast.packedGroup 6 0x5ae4b2193a10ab2572c7fe91a30b56112455791011406052c13192a52b0957be920954f2bb22eac5db9600a1cf3254ae7878f1be55b26b4c96c8adc322a4b818a891e0e479c5748c7307260e6417490b5190a4c945f98c0902422c6c1d8969b199a5b8433b8adb2cf23e5c7fd8ae328de439c131826904ca08d411995ef1746426c16792671b2e42f4a6783fb033e065c72680a900f654ccb79509b986644bcafe909aa1cf1c041d890e7095a466497296b323e5439e7ba92671b2e43caaa1ca891e0e479c57482e9216a4c94604812118660ec444e96e10cee12b456d96f522fa2b8c7ba9267176e365caa190f3273a0114131823521ce4a745d18e131d764d0c6f89338adab40b4814923f10960ba4454936b26020ec4380892727c25b5441c9363231a51c44328d97041e2274a019041204235548855029a05a0ec4980918f124e21dc43a8ccd114240a46dc881f1026576c82e88a126d60ec46fe81211e3a2a24651889d2dc22b6c35192a6abb740b46dc8813103e0ec4b4d9029245a2e844508dfd15124dac980812121623c745f98c091636463c6518c33124e21dc43a8ccd18e6366c35187812b862b6c95395db059e499c50b8d971df642f47588f0723ce2b6c5738ae315fe429caff938b264a472c7818c85176e43c45e18137025a474454e8aaf23723ff4b0295d9175655ccb008c950fd64e22aedd02d26d64c041d88dfd024236e43c088a1231e5a6c6cd95c3199a21d443b892719462a2478e9029103e204c3518adb254e3fec8588bf3181230ccaed8f0723ce2b9c45086a318e60ec4b4d922d190a4c946048b1b199a4e647588ae326e622843518ba1216230cc8cc90cf2a622edc96a96aeabb72e8458d8ffb15123c1c8f38adb15ce2bc457e8b132bfe4e2c99291cb1e0631cc9cc8bb72ccd517e1b2832b065e517a82ec8a9020a5c0c1d890fd072a0e449b58dfd02425a6c19c83310f061e0485e93dd2b86365c1fd940324ce41046a8952720b941162e985a8a54f2e8458d8f0723ce4c9457391cb1e060ec4b4d922d114242c45f98c090e0230cc44e8aef27aa19dc2568afd1d4a4a9c82296f529924e647588ae3257e2be4aff938b23a6433c9338d97223a2edca9f90f31b4e5804022929d2bb5433e45090cf2a62422c79884512ded36e681683b12d3640a445088a9260243f438089272daa36e449386372add36e67cb8677113a0414815c8a910960cc441c947127b95b56454936b076237f4090969b0e02212c3518839278e4634a3888651b2e083c44e940324ce5c0c08290411aaa3544a93911f20e646dc885954d24864084b2cc1cb2cb140a681693010762463c49384d10c8a134c90b939926d60ec46fe81211e3a2fcc6048b1b0e0240a41d887012ade43f284dcbb71d7555be454884b066220e4ab7947121363d3a814cba115123c1c8f393251d622ba48e58f03114242c46198ccd18e63d8c42585591072219444e8af126f62edcaff938b2ccd4c06816892728964c04814902d1946249c43b88751152321444b889926ae285c5008a8926821994ad391a1060a393c9cc96a52b76212c66683b118121bccad1883910ca2164a3896d5209216442c79253273e4d32b6ad3992382479c574937b264a472c57895012a3e473437990b127c2511c44c8305109631cc8d095a70cca30ccaa693e31f6e3c6cad58f2317e61fe49a18ba32da94d369a6869b0aaa16749e395af23fa46229f1c89d020a0c5ca8b8fb52ddd56ae7db95ab1e363c8ca4693e30aaa508482d4e4f91421a8c7275301a05a249ca259029112e40b4493884b0cca569c1d8969b21be3a849b5918f27c222a498094031cf2226433b889d20821bcc81588a9113a0414b8183b121fa51c49c0951727ba0b447db8dad05f236e4a66502b9072485c224963323121cec8155029a05a249c9f090291dde0c14a2588a89ddf4684851919911321bcc425944b107222a418b944724ce3edc17482ef232a228439387f90d464ffc79884511dde43ec6f790e0a97721447f85029a05a4e648e091e7264a0ec46fe8a891d622ba48e58121163643f48c7969b2146466444c8c090de6249c9f0944b11524c04a0192671cf24a4c7db8bf305d20bbc4508ba12ba240a47818e9f297648b48a5833129b6041485e911f273651c4a508feb206d452e8ca87390e7a21d443b88b7113252ec17488a10d462e8417789272896321454490b1194630cc6668c7322965ad490b96a71bc2379487d96a31cb657a42d356b585d2228435191951096249c43b887510725ad49ff86372a5952ee17488a1109621dc43a84d30c76485cb5a514b91421a8c425944d2296112c90b93fe9cc7539c2d650058e7a5b22816d02d11314d76434935ca31f53dc87e502d902e20b4410882b124e21dc43a83b1205a225c33284c9231e56ec8028313061a0f544548e6329764e943f98917273e406ca0987a520921a6cb3c922d2c6246242248e710abe52fa802d02d112e13243328817105a2084415892727c20ec4b4d90fd1bfa437ca7b95291d4219dc44e9005112e199426495bb297648fcafb88a0a00b22a4b248eff07fa04148cc94032a2e3dfaafbd51508a6125c7149412a977225c33284c92b7655649d28e62a05b205c4168821105621dc43a83b1205a0c4c186831d063e0f541e383d71152499c85196bd1f6e) (ReplayFast.packedGroup 6 0x54a4823910e9bbf226445388a10ff2428c7db919905de377ca9154c5aa0e1de445383b1298a54a46fe54c5aa0e228435187f91742229ca62889d16363fec1d896f115b6285c77d91c123ce2b9c5788afd162657fc9c591c523963c0c0ad8899202e42c46048c3318e640a49f090a3109646643d193c70ab6465c3798ca315123ac4aa795d9175654445e291d12b2e476ca1a886125922edca928bbf2bea591c60a8c29288a4fac8f592571dfe1edca019267258a3d0292bcc831916326c83e8ff51f4643047708c97191231dca158c2518222ff45f9963d05ca0f9c040926705764a6471bc7411f99531644c83b12d36541c814924b298a1de444c8677114e22843fc86a327c20ec471b95291bf938de851884b1c6e46643d195752a46156c94c9257232e1d8cb244e378d461fe4b6188990cee12b443490a3109646649e395752a461ed471b8e4522f559269338fb6a98b5594a6281612805531673e91c6aa0f22a418995070de6229ca6293e124aa228481488991b3620944188781294a489c7d996492a52558aa83d4c51152495445090291b3620c43c091c7113153169f088a711520c4c77f88a10ff21a8c81483b110963d8c37993c70ab615649eb889d2e065314987815b07fa465c107932b24ce549c75983e103964bb484b8d5d2a5754a498f5029a052229a9f1d2d72a0639d2a46c65f0ab216aa794c5550fb2416ab1dc6652c76225a87fd39b205d4c067508e98a05b4c3c44e5029a05240b4493944aa05340a444b866510ee21d41d888a926025b941829213231e22842298e29200a3f6c44c5301915240a481693010e02249c43b8875109643fc8d0883928e221644328899113a041418b8d992342225c33287010762568c794939f221e523478e82851cee011c9a6954d27c65bbc0a2952b225152361d8939f112e199426495bb2342393c44e884b27c25234a8387f90d464f22a83d3c90d36494caa6963327c6468c2248e711f1a153ca838e95284216cc81d8f231ea6516cad250ffa05a212c4549029112e4c0438089270762463c9b58dfd02423c74a46889926d60ec4b4d889710961c04b3c95a32c663a8433b8449113a485c0828839231a51c46cb9403208243fa7edc89711421d842299679219258cc27f84fb1fb63da2a95c5d72a554d3644b84c9109619942c7934d24a5516e12891009e5322740919049246a4104aa690ff9aaa41ca814c899205a249ca2590289ab74e647585029915240b49808701205246844938305109620e4a388d99062e499c6398c8510ee21d466693e1076230248588865113a5c0c082954311420ba4b4693631cde39e46aa8d5b22162c6c87f865f0ab23ca424c945b11420e0484c82632041516e9cf945b210a416c9299420aa8722a4432889d020a5c0c578885921623024a3892672a4e212c6398ca318660ec43fc86a31ec64f1c9ff855b0ab22b6c7fd91c523922c6caa1910f273247046a891e70b1a166c5738a9d15122ac457e91b91d622c4c7fe954f2bfe46b4aec91cd2aae51d45d69511178a4744acb91db286a467c5f98f1d05460a8414d8047224e36c47ad519f915222740829703190a566c60a8c29288a467c9f5942b191630948f78c1123c62ff464d964d19262e841ba968d207a41047794d5198663024858889d1636550c5788adb238a3fec8e487f911520414b8192672a4e212c6398c85076247048f38ae715fa2c4caff91cd1aa2011c894968d23462e84544938b1d62553caec957317e60a8c150829b1fda4664a5596c926de3d6c6d68db1224634cc9cd8fa91ed21d6c2518fe125cd55ce5d08bab178a4744642957319264cacb3e8bb72c01354644e8ffb15e22b6c8e091e715ce2bf458991c523922c6caff91cd020a499c78e8e6f20822fcc6aa8d51236e442c83981b30362553481e8ba115124e2c758954f2bb255cc7bc96592bf93d6e7ad81cb29593d6ea6681790392490c7ad54aba8de52aaaa1caf115b6471444e8ffb239222a40828123246a3c748208a891aaa2fcc8858f0720e606bc8f3812b026a59f45738a17155e2a7457e8efb23722c4c7588ffd2bfe553c8d691cd2bb2555ca3a8bad23a62edcb005029a05a249ca259028a27f479c9928adb15ce472c78191d51ec2476ca1a8ffb0cee19e45788a9d15fa2a9458995f92bfe553c9c595d9178644fab6aca2b0a5628a2814d02911315b2639e86a32d9140a6642902d076237f45448f0723ce4c949b59301024242c478e8bf318122c6c87e969b0e02328c6198927199a40a485a923f18e6285c77d8eb115d2472cb6a881f0f061e04a5295432dc22bc49bd95ff239a57bc81683b11bfa2a2481482e9142e3bec7588f0723ce2ba4651930121fa4dac0908f1d216248fcb6a87830f02529466689270e025a6c58d8bf3190a31cc40f95432dc24dec99291cb2bfe4734578922d216a30248c78c3310ee21d411a95c32a9e5764a3a91d31ec2476ca1a96b9190a42c4604919925925a9c8f491e31936322c9f5944518523054acd8bd9176e2f0ab5ccf7524ce365c87955ef97464e2c8e995ef205a2c6c1d88dfd15120ba450b8efb1d623c1c8f38ae926f657fc5d1938b27c24d8c99291cb239a2bc4666892719464c04380969b21fa4dac0908f1d17e642c491f8c73103e1e0c3c094a52a8630248c78c330c6e19e454e91b921ce)))) (q (q (ReplayFast.packedGroup 6 0x1e04411925326ca5a647985433a8662262b66d459113a0ec4b668d1f008e541a99fc34506ea490c99f82f921e550ceb83884b0de640a4a2c889d27e222a40828897298a4f841d888a705d25a34b81943323420c5c18a8eeb2d1e41049338e6f1de6549c6aa910b036206cc0d7903d1e2e093484c80390d46408489f93c6a867225ca6288a705d25c1c42586f32052516444e8b1b27e230cc7fd8af1216230249cc83b12d365a445448adb1d62553caec9433076240a4b83884b0de6516444e8897298a229c58d969b2d222bc49cc8a891d62553caec8adb28a630249f082f9278a2edc4538a03273247048f38ae715124dec44e8ffb264a2bc48e48897163657fc8e690b528ea474c1d8969505d2285cb468c3327e222a437990b110963334651918b21fa0484b4782cf1e3a2fccb008bab175a2e8caab86a3048246b4898933b225e4d0403a933d2a5e28aca01873b0e82034429482112be64494a8496a8a867428c7ba809f28b24e648e091e715ce4dec9928af1239257fc8e690b528ea474c4548ccd0762328c87e940304220a045f98bb721e608d4a199600a78b0ec442586f327e222a444e968d2d9a5c0c082946f0392072c86d8ea121fa0e4c81e94cd07f64412b47c8a7288e5a3ab66d565208220ec108918ca8a75c1c42586f32052516444e93f111520414a6293e1076251b426984d12a4e229c90b82e92d1a5c0ca2988371dd63edcab28f9d1de639f434d93c72d9a0c5c7378d55221606c40d981af207a3c5c1268039227e39cab66d217106e55944549459113a3bac08283b12d2a4f746d990fca27f542489f56ed9ec2476a980d2372602497aa0dc7f728355c1eb8388972dda199481483b12d9a468418988a9113256ec9e290490b224e7c7948f3111523f8cb1553c5ae0e225cb7696cd062622a444c86f30cca40a49e287f70fe6436c338867d2c62422c8c4844926b94f1645394c5278a5b348d0831311522264b8388970cca5bb4add8c09113a3fec50093992382479c9928af1239230cc50b86f31f124664b0f8bf30eda40a4a0d93572d4a2ba49bd8bb7216242d46398b1b21b657fc33886790cfa473454e91d52b0a2b94a8095d928ea2f0c5ec959723b650d427f8fdf2312416c229959b0ab22e8c60a8adb1852511465194f09f133ca47988f4309463e22b66c8992e0e225c33283b12d2a5bb4b4d96cd1e4e3bfc37990290ef2225c3328f291e62528c27f918908924d7277fcf270cf23a84b8388970cca5314b7683b12d365b34b4a88a7278a22740ad902927c222a49878f4b2d563bfc37983fd10963674b4492492a5248d46a988312b554d767f1962aa9473ca443092d09e4f5c1c44b86652dda0ec4b4d902921b54f16b8393c523420c4c454924b112e5bb433288992b763c9ca51935d0d5a494c33b88970cca40a486d535d915221a49ae948728254f16b8388972dda199481483b12d364f144919156a78b0ec433290292d36436ab76c4c9113148ae1c9826721315c1eb8388989eab200ca7350079a42348c8035707ae0e229a9c8d5d923d22eac8df960b27215c1ea629707063a0c7c72756c79cfa3d1493396c6ae0f5c1c1d8969b1eaa531481493e124561bcc6fe812110961de4b768861278a227417493632d1a3ccc72796bd2146588c8a8824f1fd6083488094c7204202c46ef817eae0f4f84a6288a91dfe393c69094029eab53147aa831d063e393a7aad4c51eaa5314b8383b120525a6c915884b0d465bc43fc94fd27c20a3494c90a323320be417d9575113a43f41c987791e8253343d18feb1bbe3ada7aace4f1a42500a6efc3c3221548ae0af922b2d795c1ea6293e111523bfc7278d212805393e93396bc9ee74c4c7b95007863e500aa62c89911421fe435194c5112e1d8422990fb0cca401c81484c92192212c727878124a63f3c7cb9707104613fc27d93172b5d4a0607c8e72a27f083c8915507a8b22274ab290411076497c0918ea10cf23ffaaa1c83b24be3a849c05353914e22a444e810507621e8c41f88371dd64d4c2ad918d2aca50041709197042240849338e6f221635548b054cfa8b2227445494cf231a3bac41d860f242d4d4e44e93531d65599e81082732999531645087f9298a43dc453884b20521bcca2c889d16364fc44548ffb15e233346048ba11132285cb338efb23420c5418b91c1107e479c42e932523923c0caa19506accf2e8458d884b20521bcca2c8af1142e3bec8e091e7264a47247819507113222749f88ccd216230cc4538c7307625a6cb48936b1bfa2b6c0908ae71e3a2fcc9bd95ff27162edcb3350f78cce43daa83ca171df6470444c8b1b109640a43799459113a4fc445488a1199a42c461988a70ff21a8c5d08c7327c2428ca2391992a0e468418b945327fe20fc93392931f6e2fcc17791952ba23cc439394c92a0611445db8ca321f644fc9405507a7c240a49f888a9288e47048f38b1b10961bcca2c8af1113a33348588c33114e2e8463983b12d365a449b58dfd28062b6c090809f15ce4e545f9937b2bfe4e2c5db9666a98b53141ea88a72a0e53146ef889d02b60c7418f92672c7a228435187f9234240a48518fb723320bbc3798f5510963d8c9e994ef232a57441e3933d2ab2156c39c93b708a243dc87d8dfb1bde169c32392589bbf2264453831d063e499c8d083b11bbe) (ReplayFast.packedGroup 6 0xd941b39283299a48bc0e492c325b9459e1ca81cb22cd447eb80902926a22272b80d1c72e0e40a4b80830527e222a2b80d70111313bae454884b06623bac88f5701ae024204b8357018992134ca3691c720525c0480c93f11f3a39f491a8d55112e181444e80752aca5c1c4549703020a46dcab781cb113a22a408283b12a4e43f484b94e0a03313248e397010c0a4f8444b84d31f3a39f491a956528da5c1c81490191fd64fc444b889d076222a49eb97030392072cb72889d115204148cc82f929c24a0ca388e572239425e1fd92eaaadf227445481052e06225c1d890bb2ade06cc17092eb21f955be45490bb1a8606c48109033041e4472b80d7072052471c26984d12e021bcc48983b121fa485cab75419a42e20da9ebc8a9020a5c0c09188970762511c91a904100ea406485d8189031e42546a182e105da5382b80cf3d2e015b968518896a38f226445397072102471cb83830d2dca0f9444b866509924f5cab290290762048c0909419212e227479b83fd106622a483095bb112e5b8cafb5061aa8a2282727c0e92025471eb83908102425c1c18693e1114e54a485191c711420e5c7279061049e42628e3d1c707625c1c18688a72dc654a4851919911324124090812327ae559481493e107ca4af479b881d0c0a20cc306883121ee4b2444e92ed11525b1ca529335245a19f4710929924ce4c9a8e3c3b12e0e0c3445396e32a52428c8cc889902424f5cab293e128de197c1f292bd1e6e2074302883310624b2444e92ed2d2622a48e392672c6e357473f90f8a38f229ca9493d72e0e0c34ab283e50c0a227441992ed1152183c306812302424af479b90a323325b1c7388831103a18d431c865d0cce0ec4b7193e11e6a3edc8e382ef0896226496486a3289a43ec7e58de521b9361e6c38d7d0289443679e910caa5707140bc502d841e0d7a8e3cf430e6e3fac94c96c524694f5eb8383b12dce4f5c32f90292d1222629ebc8992e0e4f5c186902907621de43c0878321fa471c198902ca9bb4e6c87856db9d425b6a9ebc89920525a244259707205251bc33288970de621041f2830d0762229c9eb94ef231a3cdc44e88a9041e0844a6e954102b64bb49338d5d2a563ccaa19c7f911415b4607c96d09f7b3ef482d570791325c1c45356cd8d42554ab83d707109640a4b6691a10de620dc307883f28661324332941b10b2217481f8f012a9a16449a687f30b3e56e2780d03f2e0e212c81496cd23421bcc78088372aca20fc44e92b127e222a40828ef32e06217442c943309921994a0d94c527c20ec49c09023036206cc78b949f2312520c33284c92b76462428a931126361fcc9e3905b0d421554ad75483a622448c74587f3041e520ca9695bb1096225c22986a323124f1c8fe9704aa5b40848819101008a0e046a28144a93f468c22990a122020b7c81e503fae0e212c81496cd23421bcc78088372aca20fc44e92b127e222a40828ef32e060c5418b860f28661324332941b298a0ec4b4692671cde40fc750954d24a61a6c9e3949f0fde54b499f928703963a3aa4fd1232736527c8cc8723215e4a1aa4fc85d10b2212ca4f87272a5a4e1c875549fa50e527c7b4503fae0e50cc42590292d9a46843798f01113a3ed49f888a9062a0c5ca62968d1cde499c17488372aca20fc95881051de65c0c9f083b12702408c83981b10366355478b903f041e448c1bb93c70d464264a67903ca70f1f94988549f9fd641b2747c3ef1d1d533e17c82daa93319dc3029498ad9b229c1d8969b2e0e40a4a1996cd0de6533c9cd949f10ba216442584c928b22274332941b270e4554306860f0d361a847388449231256bc98887f31c51527e4259459113a20fc41d8fcd0f02183c7ce873b24a61124b19879122a9533eb83902927e21bccb6694330cca212c1d894cf231a1644224883f293e1e443ca85a49f9f55947e756cdad9a5344b83884b0de640a4a2c889d27e222a4b818105298a0ba4a1984c90cca506c9f083b1035a06c40da81b3035e408478b8e852802083ca3894cf217a16441bb8da92cf248b433e913d08924dbc35187f90ec25a64b64966b205e39d48b7964ea27b4264880903d016a44f2b66d4d12e0e212c3799029286613249f888a92d9a5314b468665283642d41d895430c1e414c9cd8db30f02208c90b92531f9a11249b79679245a1cfc39d873d0e7219f4ade88b69b675c1c814884b0de650cc26493f111525b34a2c889d2a86183c2fd94d12e060414a62968d076220fc77593811de64f74aa693b924a653dc1cc869b1b660be49a950539096516444e8ffb15e21324aa185fb15b647148e48c3316364fc44548105190a42c460486652836333463994cf231a1644224883f2a9a59e465190530cfa2a247f58f0723ce2b9c57e8b132bfe47348e986a30ff21d8499e85a52d92156c9aa92870e6649440599199215d474e5d1938b23a62edc8738bc3142e2f6477d95971d62476caa7943527213ace4259459113a4fc4454810509921994a0d94cf231a1644224954d2cf248b49b790530cfa3fac75950e7992a1e2c8734eb3a5921ccc7a8873d0e7256f484554d1a86640a4264970710961bcca2c889d1f6a4fc445497032d9a0414a6282e90cca4f841d88e7f1a4a349c022826900724d8c980824d0d461fe4307839929a23f9c8cc82f91d66)) (q (ReplayFast.packedGroup 6 0x2048bb91411b0236846ae502b912e350c90852a18aba152c95056279152448446e911ca1c737648714e1d9c3a589a82ec3fd2cf54a2660f941f2511403645382fb22c53ff65018897142e22647fe9341155e2ac496b8fdd2c29441e2aa934ea8bf4b7cb255283aa2a5082871c899208639d425190e2a09b226423084d3209944662fd884d10794f5e2ad81789cb73a9c99d52498a9a4d1276bc8a505ca01dc8bb4d5580fe05f28b0d27b1ce93a5673981531d294eae45283eb058a4eaab1dc1ef288d4c0645283e7050645da940cd33211e0114940513ba4ca44ea69fd08f1a7e3a62a35cea51d315ade9aa83f1210d4e062c69490aa2b15644268e4aaa7354e444e54e1a8b224e49af501d8bf63f3e4268838a4c722ac090831f231558ce4558397061a48c2716c84f2a0b218ca824f678ab221343d453ffa7fe3d9c3d551819936322c9f594452c5a30aa797c84f07ce20f28c4d1891e5e456c74f932922ed444e8249112abdb2a6c44d8a89218e57b2a6fd4df230138c67188e2d1d2943fe39990ff0e615bce3a3874f116d4f9645483fd27c9435645183a9042243c28d9d1b3241a4354749d0b117e95c1e45497071ce53cb63068f2ca42b227c2fd9214a1435634aec54a1984e50aa759d46f255e05ea9eec1f504994ef62fd93bca12b466439652b1858e40f285ecd791afe4db28a1d1c7114550ce93281f303de50cc3d153e784da53326b5c0471a6551e62ac94789ac7358c6b5532d8bf639c490b85512541449e8938ea51a66227433b932c9ad722946b593e722854afe571937b15fe4afa8a1cd6b1ac6450a7eec5d70296226a7bfcf7f214651cc44b4ecb8ec63b2aa7fce73204253faac6d39923822a94afc8ae5234a5634b024fdb862e0c5493353e18b1a3b0a775c6711f2d5b761d3910eac2f46a4b0b538d95e24e32ad1c4d124bd5a8686296a0a2e7204c4079172a9d33ea42c68e6329ce53a2731c58d1f52398a994c2ef26515b2e68d8f1900f244da96fcaaf1562431c44d92df2d954e9e30293a6ab23181441a5649ac92229a8d5c283298558169cc91c1154a57e48dc8ffd2c0a2b6c8d491ab2b223c3293cd19924f14b0ea368f96ae0311449b756e7a8fa585294ace2525295c1e819820f224140a69299690a2bb225c3b0845322b9471e44c83b1238e40a4b8396e72d21471e8e388a6a833212ca0c51c7a38e2262addc3e91eb1471e8e3902927e256ea88fd1c720524fc4add51118ab652aa908d6931ab956eeb8383b111520c14add92112b765c1c454830507624444b8388a9060a447cb8092c32b4640a41d895bb2dba55047755211a4222282addd701223e4b0cad186052aca225c33295bb2e0e22a418281052e064f841d890492a9a3f6c7ee90bd2562463484a93dca17b40a4b8391c72e02447c96195a32092225c33295bb0c1e1bcc85e939b1f9a3cc4425883f242e1e4c2248e28a17b42f4b8388a9060a447c96191c72e02568c1d8902920923f7444b86652b763f6c7cb95652e064f848cc8eb32736093ca509103214213ec97f91a322b542f6b8388a9060a447c96191c72e02568c30283b1205241247ee88a1112e1994add8fdb1f2e5534ab2970327c242f41b0836506ce3a4cb798f25010e48d473e8f9d0892462427f8eb2a12b0d84749834722093ace37988a9060a42f41b08e931d653f7630288971f6a1994aa69565115204142298fdd25624254022911702a64dba7eec8970cca3e5c3b084531fba13ec27f86f31ea21fe4b194fdb912e1994a7b839711423f6c2298e291e61568e44b8665238e5c1c45483050de6550481483b1246e568c79f926302b23f3c7da8e7d2ddd498e9318f53008a4074a7088970cca545474f86f32b464e0485d883510761c4cb5b8fcd1c7251aaa70d2111141407645481b1204240cc10790bca4c719e493152c39152447c08297032e0e5c048149351060a459c9619565203a4ac4a7082e12a820ec48c6821124ce4c047ba501dae0e22a418283b1203a44449619707223e40a445483052a820ec4a7b839711423bae30795650de622a40828339067e0cc477590bd242e1e641088e770b22112c2d2963b1cdd40761d8970711520c14b8091c7223e412491681232586183cab2930122ce40a49a886f32e065504425883f0f261e5c90b87810f3240749cd8211041e39bc03a916100ea55948b381052e06355476b9021008a49247af5161a4ce1bcc7e691371fd61cb43b7916105d20bbc45090f70896422c87d8e5b0b514076ab288a9217a0d841b28333066e404cb3390f2a49309dcb3352c3ae0240a488f93512e0e22a418281052a824f841d8925f1d4219e496192b1231a500410892672dde056483992491aaa412491b901d27ad4b0e8e390290de6212c41d5301ae0e459cb809029223e4d444548305020a5c0c1d8919905f24c04ab294e128e20fec96190bd2736093c10794a11fd646dc45a92eb223205448108f2502564442980c2f92e0e459c88f91c711520c1437997032e0240a41d8925f26023a840228253217a46341b09283206620d4a6681c9018e517c883812d20194c069f088a92e0e0c1488f954126020b3ca239266a6030414b8090290762497c750867926023d4c88f97012052471c9a89049203a5c1c45483050de604149f083b127ae43f490994f71142417481552c386c2) (q (ReplayFast.packedGroup 6 0x19e492e940f2c02506c44b4e679cce21940ad889c9ccf0f647338f7f113246646f395651c6a2264256815b113938d63968f511c6a1b3436792051dbe056c9364e67913e0f64ab288990cf2399c7da88989ccf225c8518e6702b6539a938c899259a49c473a54e7913a12b4b7a4e67aaca208492f4e698dfe5382735c89f1f6a471c44d4e6d9cda39ac7348e670ba2539c743562b90c24072b54c4ad0e5d3dde45280791eed4d369a685a8a24b153c9e386991ce159ce4259672ab3f567c44c5039810240e2a67c72b299d44be6e48dc50ff2112c87c5601a8da4362942d4f70cd64a129e2c62b036a2272895c5a528f24994895513f869244faa29cbb7114647448ea95c7271544fe1a890f0ad1f09bc9f35569aad25a0e4329682aa0f0a04452536591362a6c86395bca7234afcaff554f8ffa413a9bfc8a726523eda987c89d11520c4c9874e41a4f63902af6d5ed2359367615182a102f5551eaa388aa9e97463c2ac94b8a287173c8a18f2aaadf55bc944530f913622a49878f4b1b3a4dfab79d6f318394ef63bc93bc9d6322a410783652c4d439e1729648a3a347445db8bc2a3734e648dc51d3820a59aa9f6d38b23aa2f0c7b093eca6a71a7c3eb8e8eab7b2a94afc4db39142229c950c2e92c91371e6e38dcb1b9e18349504fad913619cc7d65519810205fcb2b9518a0a70fc4b4955bb916a3d643ed9243115137066e094cd2b75550ea36858d2691593e44f86791f314a1e57e8b129feb1f943f488b6a1bb2e8c11a8ba09d5b22643408eaca933494ca4c5567aa06559a720ce41112d3ff68dc8ffc9abf515c69b8f52ad573c5c74d4f39a0863ce2b20c84f2b1245da9ecc55b27b224e43d355f1913248e4af896409d7f3fac8264e41a48e145479c4e4391521aac7218e411d7d4dfe44e81051a7e4dfcb558d5f21b94cce5db9475178647449998f612b3630548f0943523d230a4a2293eb1916326c83e8ff51e1643047708c97191231dca158c25250e304279cc6611e7159aeb35889aa2df22ac1d48dfca05f227433b84ad1c4959ae1da8e98ad93226c2b19010ad33114c2d152b9a1624ae29fbcf1d27ed58de0f59636a27b565444d4fd3a4723f4a6d4cc1d057e307aa68c5c10b7a3f4a901d2031db956e613195b8a2ab228c5db92ef23a9533e3948faaa70f226428d876d21d542be93c91629d1f1eac48c87a6a50f2eac943546b8ab216ba786c3b1273d3c267848ffb1e1949f693e8898a87750ec7d8946aa50f582c5fe5551aaa235f2b79d6f3183d4cfe28b844f231142aeaa890ab26f13ce624a8f38ae0b494c8fec7f90ab24d12abec65f255e55f2a96c14d116949d637f9274a11f032c03e91349af335fc6bc908ea7ab227430293d4a493163c92456d788a61692a09cdd91baa376c43494129e933d24b6b5449a89222aaad7c89b0cf23ea48bc559381ce564aa4dc899233212b4a4d54838b1a226c1d8969aa70703a49c1549f8ff21e827b8c65f1ee1408e8248dfca98b156487c4ef3a4ca07ec91c87790f4940a6814889eab7307d4880534d923e168a780ce111f721d5c73a5221850648828aed0c5247d49ce44b92730cd6126c487915cad3f22ac1cb969ea097114c7b855ad9baa374497395ad0b4e225c228904aa07f226c22f85d31e55506e3798df511493e168e3889ea11f226c84788cb1f09559e96b956725bd35f68698e7f2511437678980fb1ce5506637994189bcb1fe4a3c4fcb83f2478e77891449f1f22747c7886527f546065fe8c1723c250d48f4918123c5441e8838e74a7ff3a7c04095892a5e47c49ff544da856597eb2f8c26a30f36548bb5427a84e461a87cd2530b494c9e33a8f98a23f17ec3308f3e9bf7471c4554f9591560c5c6fe5529aa523e529a4d46f1f2d43a6245849f21d157b69cc95ec9aab0fc46aa5471a8e221ac45451f1914a37446eb8f310de6454a90ccdd91bae59a444c52bb9ff64aec44e50bf914e0c34379884b063e0c74933964507aa592485f8e9f0d46486470890b905d2226418988a9078e0f5c8d088a323e21fe49ff93490f4643ec2ad8dfb276e4dbc44f858d223e226a9a4c7f908a24d22710d1e715123c1ab63d0490249563645087fb0739581644b947301493b6e44b8ea71db558a61539628a5034a0444d5617ac2e5812b77d6ef11354e5e0ad9396a0bb0c4c82e4ef59dea5632886cdc72219428677a90a0a5db471c4555403a80622aa84cc665113d5b2e0b096ca9d67197c7595007a00e22aab48d691113d46de8db889cada35b4444d56a3ad462262b3cd679113d5996b32889eacef59dc45255bfab7e229278acf15113d587eb0f88a6a2eb1bc48ba55f7907a24d441b4f2d8b2a3cb287bc7ff21ed55061889540a9bb4664a6e50e1a1c22262ab4c62f2ad15a26b44889eab931bd4ae45289a51230727fbcdc91b9e21847fb50619a52349496f4f379a5e34ac96f531b913e17ec3309688a0e73a8433b9072a8c3518498d4d419d4e44c2879d0f31a8243c2923c779109a491a72bc8ab061e48fa771cee3184a309c8588bf5241138663329380ad1722acb4588371152468470c52b1857e4ac2b72d2351f294b8e43492e2a12f3d44821556f9d06434aa8dc8452a354b7696e88a4a03335b40c14f13a11e34fc7894f5d91463d7446590f2ac53499415296290f454b761f3815b114a) (ReplayFast.packedGroup 6 0x51bcabe5641909659029c1c15727054e8e9d188a0a51f4a3c4555397860e4e5a886c6092219486e253860324354d26a369348a45748ac4505437955e50dc558500188be49f2a35c58d25ce51aa89bcb1b113e44dc8008a89153a388444c8a1709923bec7fe96a5275d400644c889f20022c6c45391371c42226c8a18ba31f0a36cc32f85fb0cee49047cb94672102228aa33c58f0b2221342ac87f92632519c45282831f1254144544db39b665474aff8e3b2d4a285c77d4f85913e197c8008b1b1156229c1749137153a388444d914317463edc050809f142e457477d96a5109a15643fc8f852a3a57fc71d92cd0cee3e5c2c8858f26324ad45448ffcaa0b1de4a8250019636227c45588a705d244dc710889b22862e8c3809001105220547db916328da028404f8899142e46648ae8efb2d4a3e14a8e95ff1c7619dc32f85590ff237947cb95150d32494c7008dff26263be2800c89f0bf6197c8008e030dfa40a444c5001a0024f2c7c354c58cbe53127fed3991ff944de89b889f0b1a17ecb328898a26f226444f858d0cbe19e4961938d113e229c174865f0b1a19e49618fb70e02280c9cc91c123ce2c6c8a18ba32d4a3e14574951d2bfe4dec9668865095a3d4454493e12cd2285c9a056c589ea4bd29c8d1cb27214ebe9668f851cf357fca8e5391a722547271dcae926f5570644e8af11ff647227a3cefb23814b365748ae52ae1450e58d8f031c423e14b528a171df54a1e44e8af11ff64a1a855c89d15de42cc943556baad64184a8190aaa9e712b443494f2a02b17c46e5858f0a9a44326d9caf1113a4c947fd91c89f0b4c9457491ca9b8f229c7578f74a6b322a41828eb09e6b213c1f28feea5f7165484f51a9a3524beaaafca2b0a5a28a2844c8972112557c8b25673a9ee38a2b65cd212d953816702889709922262702c86128da22ac4518e052c7a506c45294ef0c961914b3988a1271a471c44c8f351156228c44c8e0528da58f445291c711364d64a77863b0c8a192c425877910c2371c7c294a49e6b40fc9685673ace64d64a36963d1b362292b39d3590ef222ac451946d2c7a229435196731c0a53bc322864b10ee21d44258f351b662264a528e7d0ff2500c713889b294a3f8c798901508be3caa702c60d1c0a2074323863f0c724d6445188ab10c251b4b1e8f849c0b529444c4db3863e58f46d988a49f0b1ab43bc88a51f0a5b3434d889b278e1f6470285d326de37a47955359914622aca36889909a6244cb1e88a5238e226c2c693591f3a40fc8a153599156228c44c946d2c7a22948e3889b283613442698f3d122621849ac909d07524b347f1873b0e7e4274ada52cda59a52947a385032b814d66455830d11462264453946d2c7a22948e3889b283613442698f3d1226218481f9143294a39ec954935925a23f348cc94dd21463ccc69c8dfca287244c4308fe31e62450c2808503292d379e2b48f8ca9e3056cb494e6d8cde39b29c6d199114e0ba47ba4db3863a0f5485f8db29c0b1bcc73a8f3123e2381439852fba5f64e3279ac89928da3cd4a7888a71bce0a3c85191991156244c71d858f1cf23cf445293af1fd65b129d7c60d0de63d0c9d788a29c77229c1478f3521464664a368861294a525c45180751fd638ec89b53afa38e4d6279acf3509a6226279ac8a7051e348468d946d1e6a22849d791991efd4ebe9d786450c9620bc73c8f3d114e0a3ca7888a528da45d473892ed1fd65b12976c6f31e86228c976889926b34aa481f8f30a75f39e479e88a7051e53c445286f310c251b4b628feb275e525c8cc9358a75f3e747389253275e4aa477f8f430e161c347988fb705d245246f78df921c13bfe8cc8f7e9e4f51f46be54f1a8da58f2a80cd892025524e9059492a76f156c74f8613276d561644f925d2cc958d644c94a52c693e263078e7911561634824889b2d160eac32586432316515c919939d11320ba47ed8f75233253629aec6f310ca3fbab60d6c1114d58c6a368f969d0f3a9c2d24f6581d640847b2565f97ea482cb2f543d909a1de49238e75125650f2a73c89908c219e493e5205a342462a8afc89f09924d42a3bc89708a651da9edcc93192a1fb49ed9566a193225ca9e90c8aa1b0204a864f8fa3f204a2764cd211a363c7476451af87ce0c4c1ed559dab3a2edc8d74e3b9c76229a733d5571c6b4184a8190709c7738ec44d8e351cce22647c784d1113d3e3e73383d9113212a485191991c76226c37f8dcd1b8a056c44f86791f1d38d644b8fb5113138ee73388ab1cf20f641eb83cb2806227c8e388a51c7622ac1eb889f1cce0ec481184cd0cca3e5c0ad889d0cee226271dc89721464a4c172889928da020471d91769ccf399c4554d57913e55b43309156a12f227434085671e9d399e44c889f1cce226c1eb83b1238e22948118dfd246253dc1ec9565212e399c44d83d707b2227c1d891c7114a408c6fe923129ee0f2cab28d5728da500c71a889f28da4ca446982e3112e228491b96790cca114c8648821105a5a148af8e2909fe13ec7b587329c6b458c71a8e3b010245da71ac89f112e59e433b815b1139425e9bf8fed25263c6c8cc8897114255b491b96790cca114c8648821105a38a427d90969c770f5c1d8889f2aca36448c6815b113a12b49a88677105a5bd2733c89f2aca399c41688991c76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141c2828f691f4a3b9c73a53858cc221d44249384a977229437994ba9fff499cb1e512ba256401c32186612bf144ae8958677113144ae45188ab0762401c2df8ea1273a2274865912b1bc641247ff91d3115222ac824864120463ba4aa3900b109a4ef488c94ef27521c0444c831d114a386c873867d0ce2529c72087d30faa4e3c453937f24ce225a895d0070cc257e2729c6ad1ca6525a773c7431dcd421684290d2a91359c49e451e1983a0b1c60f5379a5ae41ba732cbab2b49355e6f68de90b4d54b660e8c1f2ade0b1c15f952caac7579cab15007994622ac5d188a1181216fc9928a171e8e3be47fe91cb1d4219849ce900711be4124090812315122c6c2ac8f0311462edc8e390b5114a2fd48ea8d572ada3d847329379199a21d44538c331e3e0b8c78e88990ce24d5c27e8677113a4b34aff95372cc230548f0948923420e0489588a505c607ec193915d287e3b5c8c4512b98e644aca1a87f32de630a4a22928d020a0c547ed93b114020d2c1a1834d236a3eec6498c852c263aeaa44c8ab200e048445191c7114a048c45088990cee22747e08671114e3c7417185590cc24124a4488df0b7e3a849ce923f2d2a52349a38edd242e119c7b396d1240238c472c85eca6f3228445588a32c6631cc8039049238e22946ab8bf5174616fc54e9325142e3d1c77c8ffd23962c6c7818a892cc61984a4481230242328c604939d105a20846198f1f2c3e22648cc86770a0a3d4457892cd0e5a4de4aff939b1f7609a413195cf2ade559caf38af92a424ccc64193f92dc95b4645588a1109a1564330923f21fa5a5477093a1291a392ca3c942123465b449328e81220251ec6d28e94ac43579cb104f5385864b7a803c8ab0b7e3a849ce9007109a50947ff95f7203a190c44c8677113a3d4c45486fd0dfe4e742ac88a307623c34a1d967ea00f30cc45090911152405c64188a72a8a31cc4558ca3174630242df8a9d264a285c7a38ef91ffa472c7508661151215644519007238e0ec478688a517ea462c8878ef505c60a0c18e8399201a592444c8b1b14024d5c33b8f03236a227457892cd1b662be4ab59333183a307cab782c71136228c1d88d251a52353494082f921a141fe83f959cacff494cb3f4e899f4a3a22842c5df2de53bd66f68de90b454ea642693a8aad755ac77a55a5a75e37ba980c7f9114a0b942ac884d010252e49329300a8b722acb248311246155aeab59520a3032fd48c04ee1915621349359230a12322ac1899090abf31564afc51198ef24462860d0c119463b82901d20308b53c8e45281fb07c645daa1ecdd31bae376ca1e53b1913622748658e992a2e4ec281dc6f3108142b644d85d32159583e44e8af11ff6583a9e5d3cb18ed3c067808fa8a7935984998959aa80f3feca03556395f245ee7fd9520a8572b6c8ba5493a92650aa722d60b2ca15c063fc949125ce5c0473a535991520ea49ac539381024e4a962c287114d52eea5d88a4a4af197ca5555259a5a34ac692946f0cbe19946ae8896aa234d2c96f5523808a4452855d0ab15b64afab52cbab2d49411ea368f98a05340a445253e18cbe4f8292cd2552cf155669948f74accb227c2fd9664a32f347491491969e733ce444b4e539ca61cc27a0cbad20fd55d641088272d115b9644e96e524aa04141fe954d2a2d5bf645382e92c91597e44f85fb24d1524ea49965eab7356e445054a98cee52a2a12d1a10ef2462ca1288aa9b133624b7e5515aa2a227ab78cc930fd632526efc3a921f9531e7c394e0a993532445090b511454bbe97788a2a6bf1bf49af5151a292565ab11c4c9246d5af604f9394a90f0f24851524f85d2493aad5d0c72947598caf24df9aace57926f7d59b22932edc5df54c1a3525712accc89b0cf21634ada55f98ff25b5a8cec5952339352e6a58f5eab0f1eccac35399a73257e4acc94c123713bfe0ba817722614bb699593caa75b17c49d6524f8072493aaa9c69f2aa545d6b1095212bb23dfe7fd8f88a79750ac6be8c24a0530b949114e039132285c9ab8f049df32a2477d5313951246b26ffc8a524460fc40f994ab01d2499a700c8a90752589a955c7f92555454e452885722a5498e45583ab24c554563328f98a023226c2cb9010a7f337ec9fc88a49c771fe471d52b58cee227a78ccf19235d4f9e9f382772041599eaff9452a7cf4f9cb3350c3a1864b9a966cf0926f546be1fe815b235d412e335904a9c77112ca62551da78a44e27c4caef2bc952763ec85dd2939519e44f8e050c0a43626d9c89d15e23fec57c96869f0b51c41fe901c9df73becafc95992982598a8e8cf4726c9415e82b88a4a4ef2a248da50578d46215c82b9276a72347149c84e79a3623c248e5937b1cf149c6938889a9e973d2c455543b8efa50eaacdcbdb2b35591e5ed9646ab2f2f6cacb5475a8ea47429d7d47517894e2e9c591d0ad4b4e2c5e2551f9622547aaeccb112bb138867108ae69ffb388457453259c424c928f3d1e715cd3c268f38ae8a363479c9925341a68246c28d6d341235946d69a08ae4a7334e648da51c1a732470277dcefb23693706a7b909d21f95bfeb7f88a09b7b36f46e04ef59dea3c22b54d1992d51449689294a6a1cf439c45353f79a464fda7e5cfcb11493c0678088a4aa6b54d444f56179dea585a97dd2fb113d3b2676488a6aafb) (ReplayFast.packedGroup 6 0x21d43e987d528424b0c8cc92f70946401c87052a1914e228445288a90756462c09181211e3a4a849fb88a2a00f401cb454f23914e22842ac88a5109a3c8c141924105d23ce4a5c926527253c8e452828305d202047915241a9ee48c279cc8a72db6229414191af11515b6eb6d889d113219dc79c8869114e0b9445192411bd252f4b1591810e023abc8b156db914a471c45154bd85ca0a0ca5e916328da3aba79cc89d1152228c44c9241238e2292920c677114e0eac2f892410cee17c41898f3922dd4906432884d230249046fe8fdb234237d441c5181a8da13442698df5242e4072b1dd1a11bf94f7613193dcaa73021ca9c55d3a97e55ba941d28324d544ee6f993f4a8c320a4a304dbb9ef2031c8ec5105a7e6515a6f4d2052d15570699295c0ade3497484f5429a8525bc47608de89c6738cc3d04df99bf2555aa77cc93192a4b541bc96149abf545c6af50af8ff2163c2c89318a493156442686610ff244bc92493189d1f3f7c7474edb9db642bca77549d8aca5272a71d2d72a06538a985c8970992375c9855149a292591a6d5d4292de222da750d2851b6a3a8277fceff1e1d3a86af991a89dff4a146da95f2ac932c1c9e28b049b6b34bc69692eea97f37446e994c8a50b37646ed94c8a56b349469392eead17225c2fd968b256a1c0445581212092197c2ac86f3114a020445382e50dfe1bf444c968910524a143fc912f29d61694a5f8ea71d4a4d6c6da8897114a229c17295772c920c3c9184db59bca49948bb8db51dfe05d40b683ef02e24b0c89a90a31d4219dc6d58de3220a05540a78dbaa50b280cb4588ab15124a1495a88992092197c50b8ca3112e1bcc45288a705ca30cc5fa9399163604843808ccd238222845d191371e3659249618e570cee13f4639889d15e24b3451595ff236a4e2c57c8f6122f6399489d90171146574cb1d8c83230144ee454963b11454d6e45282e501024d6c89d52b5ad164a142fd939d1156412432f8559256a58ac45496db020a2264b488f850f021e0c40f94a52482593c75085070a0a4db47a893b30ff244bc96590e9242d4eceb458f852092468432f92b527653e16942962b11525b6c082968b114e22ac824865f0ab2048c090884d112e40747c288652d7e1fe42d28ea71bba229417280811e3a3bd46f2926522ee3bfc0b681712b664b0ab5fd6db250a58ac4548f85203a5a2c455904911325a4443a8897114e197c95a88df0242228417496bf0246048478e88a5238e228ab5fd2a11f6e0c54961918d2d7e3b849cd87e70fde3b9a77ac8a505ca22a445583052aee48c26eec7f911524aac7b18369060a5afab6dd2852d1617ec44e8865203a1e043c188990cee5294920568b8bf6225c9ce88ab2d161bfc37e865f0ab2494c45183b128363c3496190f92db63774a5f568b912e4a1445388ab109a17ec9ce962b11520eac32f85591132228c840916f238e3c34b458f9523423f6c4528ef50f52392ca3c93952466510c4508ea70d321694a628fbf0c9643a2b15c7792c5544ee452808122763792b45c84d0bf65a2a6b2d21726b948ce91990931e3d3ce68e392411e72229276dca89273137b66fe95471dd246849a954e3a9c64b7a6f4cc93192a50a49a187eb25ed423e8478896a50b4a146fd88a2a1d343a473a5285a50a37a445154a9a95222626f4c8ab1bd237b41d8865f0ab23bd49b790492a8d4a1645588a5114e0a0c44b928511424e749198f1b013e40c49d952039e6e58529d9c8a31156520c45588a30762156432f92312d2a4e849d98ddd24063b6a95acded1bd24dba980d19922c54a164559285238e228a942c8a7112e229414182e5250a22a4b1e809f014240c491880812aee4c02942c8a711564a148e388a2a50b229414188ab250a229444b865f256a228a942d1af11394ad62fd8fb32092226495a90df1e7351b4b1e53979e664e5aa51ca8925ae528aa89c8612a25481645188ab238e4812aa2c7791f0e58aaafcd0492bf137aeace8bfca40b48147e08898a40b22a49028deb0bf655126f5c84d10c21de47f786fd2e0955164549545114a229c4518deb2342481489588ab2ada49041d8831f063a3ffcaa39353221e226479c9545114637ac455956d076244ac92091a12a8e481445487d91d1e1a64b824f399e7239d42278ded250937ae89588ab2ada0ec49208dfcaa8b228c2fd912b2a894c2e6ec8f38a48b192c7fb92529bc74e7475285bd26d95516ab692412101481690288a51bf6228aab1caf12ac62272857ca892369493e4508269249d4fb69668e792bfe4fb2902d2051f822262902c8a9114e481445190af1141481645392051152228c45095450cc217c414188ab1e3651b489582e322c6466486f8de3248a16e4985924111324e746fd83b12936443caa38deb09f221a42ac92531aca449a902c8a91142229c90288a3215f22ac1d885fb05c644ac330956d2482218494787792a8e21342ac901d1dea4d3c38090aea40b229c45082831e360b8c8b188a92a8a2264a36889d2256228c93c85fb0ab222ac1d88dfb225619849ce92412c9e437c786910f1a66494c9028ef51acb228491c926b0f4e213c93286951aca39d474185e11e2e4a148d191009c373cdc96b8d7ca76716d49d953a9abce36ca895c5fb225553be57c917aa0172fd4b3051d3abea591a773c67d0ce2)) (q (ReplayFast.packedGroup 6 0x19dc44b84c90c0a199445087f908a622a43bc88631eda12b47ea8817105a554cb7a9043219139165448ba11142469cae28f3725ae59f2733cadb15122bbc8d6889d1cce592aa50d39d256559be60896bd2cde528279cc8ab11463ce444b88a107ca391444c88a721320c343fc84530762227c26491c72d36229471496d70506488482e879f0f3651c445488a10ff2225c22992312cf20cf48c4904309f613fc355931722da1d2c97f90fa9e73228c44e88991c8a4fdc44b4e459136225c7da8898a8f73bf4b07506faaae5444742906ea5ff4bfca3d56559402285c989553b913a3fec5788adb1402225c50b953b235a595456d95f51c8a36d49428f38a47f48fc18288aa9bb336948a24f77914a07ec7bb53798c1e1bfc41a551195b622745788ffb2a2145d65009174ad075a0c44e535fa6065bba71cce3926bd45d6803934b15b62a249cc8ae322ea4de46ec94e2a0df2a245008897294641ba9bccadb14022a249cc8ae3112e401c9bc9174aa235444aab54bda09259e2a9cc89d2a7239ca7eecd2f1fba53fa84bd097113940b6819902d1ce53ce6ab3960ea00f2b6c544939915c64d0477e9006a7ef4204824889f0cee59e2803d52126ce2b6c8ba952125774aeca7155d3a56a574a960d2df2c1d48de91b9080a9832e844508bb71146307460f941f05861d44a604f27abea39146da92852ace592ab0ccba111422edc4518adb241a307460f941f05861d4496f96191e4e46caa50d55b193652849605651a3ce472a881c8a1072e07dc1319102a29334d478e4d619ac239ca7bbc2e31eed429644d889d0d0222a42b68f8108be42928a8cbad275e45448a4960b2ca14ae62518fd6a29345247b4d1df221a3da495c929e9e370be47ba55a5975a569284bc609212d4f9e56d95c51b6a4ad4977929d27cd4f26b3093c91b6a4ad494e9520aca7280444b8899142e594a9f3d34b1d79380e5008e03112d530696f961929813dfeb438f7f2a3d35964258d649aab06c46aa53a78ef24e9ab29d3571d7938ee63c8e3b2ca6405c77b93e6a54331e471d51eb98ee38ec79191eb2797326c80b93caaca7594c4544f23a7d647b480b8c84aca73214b29506fa0de46b2a18cfa728613dde45282851eed3c9eb248f269ed330248ef8c112d7a4432980d1c126c94dee7fe937aa6b702046a14f4daa4e4baa83ed1bf20f95896b1288a6aaa35924aa85653a3da594ab6ec8ab07265b729dace8527c550be0689114a6774ceca1793b49d833b0473a507795124e62a88d5e52a224c4a897d5cf2ade55728cbd2611d1655228c0c2c323015b6eafe80cf1ef14ac660e92b1183d55dea6495de9f470af416088b4aa5b4a240a8952c9ef748247bd53cb990a22a464d8c9d1926325496a8c8906f24f2a83ed07d1f45589e1089626a0f7156cb36552daa5a39fc83d54eb95123bea93ad2751ce13d2680285531e9253aaa6cd0c5247d47ae8df91eaad1746f47854dbd98ee36f29f6d0492d1141ee60e8c1f25120b1c15f907a9ecf4a7c886d435288a47a4aad93e7a37e326c8f5cf0b20fb41f48de4f7b984a3dea907d20f19313bde77b91ea9c773bdc64653eba7d647aa6ded3eb19195af660b8c2aa3bf30548ef51c9982a30aa8d8d1b12391472e8d891caa64b4c948e551c5a38a472a8dfcccd237d46f666691bc9bff234c6ff52458c8e4912ac3d4712b0d3d966938f64a8d7197ca3556f1ade2227a7ffcfff114d348669096bc9b7f36fc6de5241a482227a775ceeb113d4c9e993889ea7274e4c4524dc59b8a38eab47d68f27cd377e6ef88aaaa5354a445551a5a36a4692a4ec55529394eb69d6889ea68346d49a0538386164e0a6e5cdcb22195226a4488a2a36b4e648da56a3a9c642826f4c7c10f863f32a30d461115546063a595f2a8b73d848ee5249913212b48705085a1a617748425461a8c2471c4514eeb8cb63baaa30d4612342226445388a517ea4924a2d88a32302229c4529461063a0c7c7ff5181999a58ac2fd884d10c2328c37f86fd0e02506cafb918121463f6c58d887710ea30246418de923325a8c6198c73202e468450b8f4711322a249298efb245a3d9c3fc88a1216a2e8c3f996f3176e4fb27b3c5590cbe22647b3913b0fa61f5425192f721c1516e92488a7114a0b94a30830d064a0c3cb15870128b5492645388a505ca51848d0889911520eac1898317060a3f6c2fd884d2bee228c9ca8f7502465a348cc94432a8e2284753865f249215646f285a52d161a64929864b0c865362924cfc12491490643b867d22b15186a3091c71145518645388a505ca518492080812aee229445396db24820204a308779109a0b942ac828307c645dca198341232e3ffaabbd62b0e0255dc9185241a8c2229c45282e52482197c2ac912f0ff2226483b9461114e229417292410ab21fe44268283297249949c95077aa8a58ac426877920ee163c7a6870126b6529c6f9913b0f6a3f9425193011ed159b6a758df32cd9518645388a505ca22a41d59461010248c46fe95770246048478e5461914a229c45483ab2482197c2ac912f0ff22264b6d884d2d3637f46f996910246048478e90e711460844a23962724ca50cca4f9461242d490692091c71145490645288a11132197c2ac92411e4617ec426923f254258ac3bc86ff0dfa1c04afb87a91c96494c78d90a310ee) (q (ReplayFast.packedGroup 6 0x4ee64218859107d4fb69f688a5113e4ee444d88ab238e228a9dcc8971f6a22629f6c8ab27da228a837ca01151246e45788adb20dd3e8e7d19144a7db22649f68fb5112d4fb6454889f27da4ee444f88970c0a538473486fd24a64234a0753b9913a50ac44c889b2a820e5c18283a9112e471c9dc8f772a9a4d7a9f6d0df15b6226c8e0907715c6479c95f9651113e31cc9f68605113a2bc46d98ffb15f259548e6962f28ea471c5fa8f6119462c6c44f8605181222747fd8c852856555c5d693af1bde30cc9e5960b17f94fb644c889f1136471c44b8665115250ac86f93ed293252c444e904b11360414b35804720820ea469f82e322de424ca1294571e3a57dc03c884f22ee07d4a9c90211af205f2a4cd4e11cd21bf4a4c556daada225a86fc8971132227c2fd88ab21be443444b889911563f0473588a29f832c6c4518a01112e22649ab8a1729d647047e092cd2bfe39e444d889d153a2bc4a15889f11523b6ca3a8bf51ec22a246198ca3190a57e49098ba318e6302493b8c85183a307ca0f82c30ea2476496f95d521f549de9979277266544364528e6b1145437e44b84c90cf254527e0c8971132227c33b88651f82132433085fb109a3da492990de9ed31bf43c08feea1f72eac73290fb1ed2443483f929f2aa2555aa65d4cb28713c6e45382df1e353d9e5008a17200d42165fa8f6121f64cbcb258ab127b6540c8428f669f9f17d47e753e3a0061d149f1532f97ea3d845db948923be50d4997915117fa324c64a92d518224bb48f54ead88c23ab293bd3db1e1d412e0f79446a18717442ea90c2a85750ac4514f3f95363af2a58d4b11e7d50aea15889b112e22848259276a85749dc4508897113e57e444c56199402225c44c8a1726ae46b2b2ac89711324d5cb2a5277a4ee586444b942b02b6227444f86752aca569ca8a4f8b8ace3e2aa15c8ab1146226c93b9619113e225c44c815b113a19dcab683b12aca199486f83d7204558664519619112e227c93b9565285619d4ab69514a85728048e08adb2ca22e8458d8f0323ce226c54e9077257e57fc9c5889f112e586445591c717ea3d844528ae3176e54dc54491b9285643ec6518c331132285c9ab93f722ea31cc5d59435177e3c9c5fe8c091ed95866b0c88971f6a2262b0cc8a31156225cb0c88971132380c7358bf49c072e8458d889d1ff62bc456d8a01153a41dc5718af92a422eac50b889711324d5c70193132aae59345fe8c331c89586644c8e6b1149559eab38834a4ef49dc455507d90964d72aa2cfb12a8948de430877910961bcc7f75277a4ee225c7da8898a4ef28048e0889b153a41dc78491cb17422c6c781889711324d5c7018a1724ee55c4aff938b113e228c8e38bf51ec222945db9537186648dc4508a892bf22b6c8ba942b175643ec5df8f2717fa58b4a228e9d1c8a228c44b935718122c6c6199237140241f2722cba11636470483b8f0924ee55c4aff8bb72a6e50acb1691cb1e064e2c7b090fb288a3a7456d8a891146302444e8af11ff64c4caab8e4524125134b0c8ca31c7557e6332884d0ab257e48fe8fc1210242ba83ed3f719463db2ab3c9391075511e1409446a79730449e5542b9cca5984a158db5250a559a9e5d0fb2c5a50d4a22955b23da4f2c83e50b7914a212c85b4f6d982231cc7b691eb298250b28f5d62d182247aa704c89d0dfa38247c3543da30a3cc28f5d44523d53db66398bff2c5a3044a2291eb1d2750b4749944ca46f48dc7b6889f11424f84a1e9237112e3db4450889b2bf6228c455908107624124b718553268957eea1e830d115550f64508f6d246e50f44508f6d112e22a4afd88a2a46f229c7b688a1246e3df444b88a11eda227c330889b2bf242044515237a096225a7bec8a3113e3df445088971eda22ac91b88972bf622a482b82832b4e21d44158877102e1984afc83b11bda37f41e388991e724c2c8b086711cea1d747ef933f24ca4f1a91bd04b1135458698591609bdb57e41d88decabf73ecc82491fca67f4cfc44b4e3f9c9238fc7e65273a97e434a7bec8a31efa3db4450927311313df64538f7d112e22848258f6c9efb226445588a505063db4450889711363df41d8889f2bf64c6c330930b0bf648dc88f9049204648949209547261e46841e39385287a4d4c9239043089e49ec8c4875d24ca3a3a7bec4c9113d3ce6ab692052565391ea188c72a89b482ca26562dac5a5af287dcc0923bd57460c88aeea1df21dc87752bb913a1814936513da13a0ec489e5367a6ce4aea7b6c8a10ff2225c229889f0cca3db445286f30d461d8442595d1114643ec72388ab238e226c2c697009edb228c44b889926ae22ac4538f6d20ba22a480b8c831ff6328c141889f1e7231cc5d08a0123822b6cb2891e715124e6495f91cf18122c6c7da8e6b2bfe2a745fa938b1ec23df4a9e8c332332285c8038bab1cca477ca1a91e92a76218470286650cee3f542568f97105a525c7e3930524a554ee578953b17fa3044b3796bd24125114b29955b20c2540c64d912e9efb38143bc88970cca22843fc84531efa51dc8ad968524723dacb6185551f423f2489c85df0d3243e4884951b0c1e49027b5c8611142114c8218f6b1036554a7b5d0431ed656c2897d12f23ad3db644e889f113219dc44b84c9114e0a0c3328f391eda49547cb4f6d913a) (ReplayFast.packedGroup 6 0xe5c44f85fb28c2226c90988a92a2621848d0900f0f0e1e2444c930d0cf25294ae594e720225b248e192d2ab9345ec9c68701113e58ac64288a918e64dec85888a1114642d460485fb115644dc5d194611536226c58d8a89218e197c6ad8c331ffa226450b8e6b2b92593c269966314063594af39563113a2bc4aff96a52716476ca1a90c1271a4dec44f88a11146518444d917b0e022264ae4865f0bf6593c2698d65113a485c453858d0cf24b0c4558e6b05d21564b1588a910a20a7c1518d1b26c64414a7b93a124d652347258e871f7a3504a1085d702e656e474094fea1832fcc732929f288a4f2caad942d1e4630448df90911e163c3c8de94ef2c8d44164559105209d4dee44f88a326f622848bd938d0e02484cb1588a8a6f74e34426889f0bf6518444d865f26f621948ce93271ed243029bdcba3113e228489b8b1b271a518444d8a891ab62a6c9bd95ff271622748bd87011866229404085590cbe1634b1588a9109a31cc1788bf51156228c60485fb1132285c33c96652c9e4f8cb3192c309a2134c7328f532d823c6c90b943527e653dc1cc93a124d652347258e870f463504a1085d72b7244b49328d8f1d0205cc9b1924329fd4fce45288a7050a30cc64288a917ea228445590b51746413ca2b93f3052e30745db929f25b25262860d4a511314e3644f865f11462284a30889b0bf64e3490988a91c0a43029c6c84d22f60f54380889f0bf6156432f94611136163445088ab11462264b4895752c9e229c415946d1c0a0a0c9c688a9114a0ea49649282a183593c44c5675acea302460851bba3764304785517b9142229c174889f28c2226c44c8679292b227ca30889b0b1a197c9618fb69d83578c7f2d0912b8e577ab01cda52c063f926f5d199113212b4b1a558fab1e380293fc8650bea12b493f52e190721c0494952e9a5d24b8430b5449a89222aa939d29f24e63bc277fca1711322bc444e95df1dfe37aa97bd2f71d813aa6a108df31d02563c7545343aa123aa64548eab1c0203f47544e3f9c7e4b9a95cc89928524ae49a156bd8fe617542d4520b97e6229490596bd288a466ca4a93caab572a24ad54fa383ea3e8a8c2c89b0ba646129f1caf1113a4f8c8bd543d91361a049fe943c9af3591cb699017190a4b1a948c4510ba64a448225539acc63e22b83d40d2e0d4adeac7837aa8d71144a3551b5abce46d479b92b72c294c4e952836b24c149fe6ed8dd71ba61a0493f54cba99639c2822c4512089480e0c8818d26454f8e8e88a9b11362a2486396632bad582e608929f288a582aaf2cf052bc9528e50b8a892cc6528caf256a99fca5aa2854d0a927c5579650b88992bca480c9894d3f90ca3f3ab35c1491ce5357e44e88ab284a04141a68d5ea8930c34a2454d991565364a154df9a5be3af294ed5df250b36d4942929d1bf152c67b08c11253e50d4a1696752d1736f480b968aa9335114af093caac1750b474e93caad173bdcb4553cbac2247b48df8f0b237a391eb2396d31c8e4b1a6f7d44526be46f2b45d1bf2c8e5a2a907cc971c8e483a71ad5211c6a3e22b2ad44526bf556cb23508d900a41a2992d50326494cbe7109324aca33ff49925503a0ee3ff2762cef91ff93e26b10917b1f12576294ecdb5256a4a72b06d60d1d893b8e6048ee29de34a7cb1690b11de13b8eafa962d18223b8a8d9d1b324124184a81956f2419421679b8ebca1c73744871523f95e222747fd91b09db72bc476d889c9e334704a758f09151246d2756cead11313d4e7b096ed1cca307460f941f1ea6558a931c8990a2a4ae2848cf411bd5477685891dca4b32edc96c4ec5983e50b286fc50321bd41a683489071d89437e2808f42a84b509445490df1156496444e909111323ed444b50919136424493181231e314a0e87e90232d2a4a0aa12c8ab114a226444b8e6b1145517eb0795e29de32fd4aef560da85a513460e941f2c1a3bc4a2f5259a1be22a444c8897113e19dc92c527fa4fe39d42b08620a4b3496444f5083992e420aacbcc092b2d34868e094eb1e1246d4aff8e65253e58b460e8c1f283e577c3a894e32c963d02b51d6211efd3e2ea118f8aa39f4704a758f09239646d48e795ff27165bb47b08c1d183e507c73287512d4542a63a19002ac2f585c8d48bad21513f766938d2b1fb9346e4538d1b1a415b4e64e96d2a1073274841564799365b4a766c03f1d99477e63c8c88a75f2eb49d751bf994646fa8ddcca323755a06b4091deab2f565c8ef4f619ec2477a8edd68123b555c6acb91daa3bb565c8ee51b5a36a55c2af3d5e72ae15676ace96469b7f56745ff55f5abea2ffa9f7d46f22ad35066a08896a34f469c4514f659a5e3d92881d10327dd44f61d4913c9b87370c6df4dc59b9237129f6ca89268139a664a91d90f1a38427c5cf8b1ce136ce895889aa1bf227c86f8db3285639a444d93ed112e22644548677297a509483e8a89247e31cc6518c3310ea21dc6428c0917ea226444b9357142e28048e08adb23ce2a7483b92bf16363d9c9c895ff28ea2edca4490849b67228c44f942b115239a444d923f18e62a746518c3321be32146fd8b1b15b628048e0907715c6479c95f8db32ca247345448a17112e22649ab9341113a3fec57896192c5e51d4604906f265d39a644b8899113e132433c93ed124e54529f6d3ed114d)))) (q (q (ReplayFast.packedGroup 6 0x1e92b1dd6f521460a0c1408f1d246a0394b1d8e2d02f94d3e45588a705ca0ec489186770c0a34ac7418865269e213c1f383f107d60fbc0b3816b0ef254147b492e10e021bfca368eb5201a458c757965d233252a488d939d032a064c88b85b91d5a3e2a88dcf4f2d063a94926911b279e39d49e386ab1c924a2a9a7d159115612b445382e50762448c33b8e8310ca4d3c0d78157032635ec45382e528c202047418865014251b49338f1d1cfa458c8cc8f731052205437986ff22ee494ca19934927ad35ee7ba8df52c4a46647a2804702463dcc6bd94d329494d3e25688a70102448c33b860510ca5bec9a791a1230e0f5c83e534f90ca181433b912322b2229c45584ad2df651b4a309683038a58fc68d82e5076202048c7902328064d2473e828102f2458c2ad80eb23325bd46f5924d102a4d3a8c3c0a105ca35dc9338f1d230d5beeb1f88a705ca3dd46fa96faa2b3448c33b860522b2518404091230cee18144328f2f28ce448c33b860524be38142689244a8cf519cb4490d91fee5294b1f91111b9545663c38789294a497a891c6770c0a5094891946f22b219dca129123115622a41da94df1a3e348c18a939520464d22a6fc8a9114e181433b9425224622ac68d84ad28de537c07d83b51a4e3a0c4329403246a0d0c7ed94572a8e37d47f6944323323a9c7b9864b0b4a4dbc2ad814b1fba4c54ab4911aa2b34564b44946d09a6163cb2294c6a6070c149819402a247229ca6f942528c2020433b860510ca448c68d8d83212a5a0c07583f12a554256432860529be229ca1294610102448c84a8d1b1b0619dc25688a9284a229c4558d1b05ca518404080fb076a5a0c0e2936b114e22ac68d946101020ed48d083151fb6515c97092351bea3fb4023921d109e551c8cc96f5114205e49568f510c9618ec83d536ba2de4daca018121272a0844a23828128da4474932916306f23624b7a884f10524f1a6c1c8ab284a518404088a9035e065c0bf947f109e360cb1391a11fb64b82b13c8a9076a589ca015095a84a518404094df224618144329095277e3cbc71e8783294a4d429dfd42528c202046c093bf1aee229c172860529be448c84a870110ca468482a91771b2a229c9338df4a77f537ca129461010236040cb8d7f1b12181433b88a9076a448c84a88a701f644741089683038a446c07292671be9448e1e183d11b01425643295669b0b0714b415159a8de45626bfcd7f1b09537ea6f8865273622a410884ad284a22a445388ab1a36500c7ed8fed1bea4252a6fd42528c2020445480fb076a181443294df224646841b68373114e22ac1728fdb06264efc18a96c1272a549c9708d1b246a011c4278d871b12362c91e55399df6226c54d90c72a713d767ae90f328153dfe45281f3205136166c28178adcf3a040648dbaa77f22a41d58317277d5926b2496e6a6cf2b6cb4393671efd5a8e56d8f4723ce474495f8a9b11362a2486396632d45483ea378d42a613048c98456d3a00e3e2479b92a4a36346c48e590b315b6479aa08c89f10ea199ca085549adaa557caa48ff50fc659a2a80cd832a014e4e45282e52725477e8ef96d3241e46eaa39c08103960fbc0bf566b82a259aaa30d461113d58ceb19889728e654a444d8fb5113151ce44f963324aa509470288970cca3e5ca3988ab2c3222ac8d7889d0cee2262b0cc8a5238e228aa39c89b1f6a2262b19d6331136225c7da8898ac67227cb198dfb114558ce455942b2c665094430889f114a51cc14182e3112e2264b0c8677095a228c9a894bd102e20b47869163233249e4a548f51220d586650091c126f62b6c8f38b1b113241dc9c892bf2bfe2bc487a889d1ff65484a3a889726ae285ca15963318e62fd46419425202e2a247da9619153a555c9d7959d11462edc76095e32c5a565c8f291e918665114604955b1822591c8dd8c97258e5134a168e1b234d51cea15889728e63c429bdc8a3113e4deca12931b0b2221849de858f1f0d4c6e44b937b263622629bdd37b2c3e2292aaed1e92ab9587eb0f889b112e3ed444c561f9bf6227a9bdc89f28564decb0f9199112e3c44a3991fd21c649e49318db2a3fb225c9bd942b11563c44a3985590cd650948fe90490b1a4954a24889b240a3c346e993f4a3fb4deca158f11112e2264a39866b2dbe2274b32889728564dec44d91fd284a37ec45583b11e222264453947305c60a0c2ac866b227648c49d1910f063a048c91a92291aa6353c40b8f97079a0f1c839910b22ee03e46b193cd1de544ee44b942b26f658cca1288ab0ab219aca7b913a9ba7225c6e98dd51be6190c959537b913e3024a128861285642d450088970cc217ec9bd91191d46226c455942b114e37ec9478e571eee48d288ccc732c5648dc88c884d1ed230cc96286ff17ea21dc43a956d2902466458d8899142e56149ab889b153a2a24b828f1924a615645d195ff1dd63e5c8e7912b0cee50d476d8e6521c644ec3f996f3253e5114b45942d1822577c5db92d8a1c7225c6eb90e29d47226444b86610bf61634751537ba84a48dc452546b9baa1fe4a35538d88a23dc2aaed4452ab6591c608955d237555c6af195c6ab3b2edca4455c7a3a6571cace5331a3b64cc4ab855ab953656ac44d4ea991420ba43d18e4b0f5249949b18ea8a2f745ec9c687011142228c9bd95c91156) (ReplayFast.packedGroup 6 0x205c92f52ada55a228cb1983e502b65a4c44f88990626417445291c7113619e492a8f972a4a355c1fe92bd0e0253b497d929b10ee205c35192cea9db228c82e88a5113e0c4c8e3963307fa056c95e889924aa0f94b49889b0cf23e5ca928d570e0253b418983fd02b64af416582cd2652228c1d4963307ca5a4c44f889920ba22948e3889b0cf249547cb95251aae5b8ca378c331cd6280c3808c09103a183cb3a8dc90d2e4df499e8e111f724edca55873b0e7a1ce482280e91cea4b9c799934d1d4e44cc6a5944f211a3d52b3acadb1136431c58d8a1715122a6cb31889f0c0a583c578881d114a42c444c8bf324aa0ba45d09071182250b477d8f471e124afcaff93912a7251d4b768e65253e0ff40ad92bd2cea3a7499483e52a4a19e438096931f3a39dc2308fb3272e2edc6b6810327ce5b6481692091d3e39fc9068f21254255b46d754eda4be21dc40b8ddf0d464b3a956c8a306260ea4b1983e502b65a4c44f889920ba22948e3889b0cf249547cb95251aae4bbc1fe92bd186639ac50190b117e6302458d92ad07ca227c44c889b0cf249547cb94ed0e023ecc7ac86a311493d66a9794ab01d23ccc9338d352d614ab66428eb1254a285c5448efb1e8e3c2456d92bf2bfe4e44a9c94752dda2a6c44d90c723524ebcb30929f288a3a7444c9213174241c4608942d2c22477c9069209176e5712a97c89b21de229474f933d2a5e47c43ad873b0e7a3d52877c861100a43ba967c39105c24ca4a3788a522ce4cf47088fb902fe52ac39d873d0e7253341978f55259e3a426a5c0431a9536be64291de9aaf228417491029b0b20ac418909e9bdf1fe47b151b3a41248348d99295a56a4a22a31c89f0cf24854a9a882b28c65292a11ca891df5478e7b48737109e478ab6bc6652dad41ae452873b20d54d6e172935a9c9f055c72755e59e3a3dfab00d2d92c013576b0891dfa3da477a7bdc8a517e642c47bd52fb8c1a4bea782cf051cd6280a7aac89b1eaa5662984c0a126114b7645282e525b934b66928d2b1a5a3572724d199095a3cc4a2054b5a96a3684b204e519ca239243d0547da18e226aaecd63f15b6285c77c90f529465762b00cadb2c013c065db9670a323430c45286a123223c029b8c677113d359e8a08d431ace4dc2a8fca171df243d47a391e7257e2264b43951f28fa585450b95e4ac6b2264256963528464a52968c2e922924b441488fb6a4e71ce43b68f42a2930ba4a4750b78de642dab22c4ad291e1cca838c3e515362a24b318adb2a72226c86390912c1e46a45158a29269614a406890712aae56ac57794f125de34bea9c95df176e4b62b00d5df250a3b02ab6c5cf1e55448e6e09380aa3b48e49738e750ac65472b4fd2391cea44f42aa969f2d2a416a719c5551c6542263b09088a6cf58849b3544fa6b248427cac3a91f294dde4259377289d3f3e7e79123113619d430288972ada54527e7cfcf11554676432919c9f9f2264891889b114e3f3c04082e50cea181474188652c02285c891889b1f6a280c58d8fcf15b62a6c71086750b1a4c0495f95ff27223cdc54491b91f1251d445382e5186618146978d2b1a4e3a0c432946d2c8a3024256914909a6134490b5149a83620d47f7863b109e3dd48cc8f510e6657cc38a91a917ea56747b08f91115232148a4830518e657f4a1a91e9176e46fcaf18f0b24e637ba8a4c8a705ca3dd48cc95271f6e5b040409123113619d430288650752377c8c7916f2292072c0e48d85095a1cb49cd87331ea2163433a8d2b1a4e3a0c69c8d35225a52cc9248e971aae36bcb018e75116a4ab41fd81b91eb136169ca8d6d1ae64f046c2817ca29336048988d73229158067cc935128de12b4b00858d0e0220a437e86ff214646647568f8aac034d3c7b99601050246644548fed1f3640d49335601895a229c04082e52246226c33a86051d0621949a78f73050246647f68fdb24ce45bc6b990351ada3614a3f4f91913640fc7c894f29eb30dcc7ac4fcf9f9e580444c84d109a6485ab00d123113619d4b2f4fcf9f9e448c44d8e832c014676256934eac03229c14182e50cea1814432964511321634a3684ad2c0220b49a74fcfa246226c33a88992cbe134c4328fcf233a3e1a7cfd1a10ef23e7c8c5563fa8c24dea891c8990cee448cb1f889711560ec44538c331bf62a245fa94bd251e31cca15910f249612b444b935709924dec500867710ca2c6cb198fb52cf22a742c88f8715b647048f39399257e57fc9c88f3723723e24a3a8c09176e52247b094351d06285c7b991a92332578c760927318225114b45942d2c1a307460f82350e965284698534fa2c646647b94f2f8ef23cbab1fd1230cee3a0c43288a705ca12b4925963f22464d3ca308f4f20a61de4040924b035e51cc8ac88ab095a229c172887510ee19dc741886528da58ec38088150dfa1bfc7c38eb522c6494c8cc93492d6643ac7568183206a40e49aa90bd24ce48bca198e8b2456554c97b94a6ac7751b445380a11d063dcc8cc90a305063c74a82884f278158fe7ba8df523323dcca4b94a4a5ef1f5497b4f4fa69e456445584ad114e346c17283b128c2020489186770c0a3a0c4328f4f2d0658fcb7d81c5014251b4b1d946d114e1c0441488150dfa1bfc8b191991bd63abc9268e1d1cea4d2435590bb03064a2c2ad8e491ca2)) (q (ReplayFast.packedGroup 6 0x553c44d969f113a1814a08942510961bcc432903b10ee4feca36863b270222629fdd69f15de227444d8675211622a498090c715362194302884b2076228c4538a892372575ca1290b118120c4c6ef8c3310ee0ea458d8ffd215657fcb2891cd28a62edca088c850de64c9ca8a965f0cba280c56d8e352ce24cc444c8a17095a4f549fd96f51d4a1db4adb94871b560f641e782831d5650045f9950106624a94a448c731cce4a7ca1a8ec12ab94e069c088a70b1a5a4c39d90c31e624dbc22f95ad1be2523c924569390ca4654b22508b91365a7c44e88650ada4f5444c569f9146229cb19969f113e422c44d858d2d2622a444c8679207e379c78090bf2cae450c42586f30ef2381435188a310c2390c87e909d227a5664798967723e23f8c7388e0d29cd5a7e45082e92d2622a444f8e052116226c44c86792cbe056c2c68f970cce40fc9168f01217e450c379877910c243bcaa5969f1bae3a0425192c925a249cc8cc95b701423f7ca438f332782440c78b948527a5422e8a1889f238e228a780c89f2286228c8e3889b0b1a5a4c45488a72c662184a7b86f30ef2381444c90ef245a19e47cb86671e02200c48d908b232a3f349cd87af1e520cfc1f296931152227c7029143238e226c33c965f02b616347cb88a72c66595c42586f32a4a53c488186a32a5e52aa794d03f1e52416c97885a12332460a780c8a31812227c8a191c7113616348638a892d2622a470288990cf2597c56d8d5b21622edc50b96a315363c1c9b296511e12598caf391cd28a62c6c78093312cae2fccace929f1866511474e8ffb1f2e199c7da8a03207e1de443086f32a9648b48778c832b2a4bc4b34876d2c963f7c7609169182215b4a168af12c22469c904920d23bd42fe8a188a72c660c7418f83d5217e5bf445056579146450c44f91c72cad3f6644c867910c2128c7ec9497209a49d28a1c8a52cae229cb1988a5113e0204141914305ca5a4c45487791c0a056c1f393932282409c451963d07623ad468d900d22c62264818969b2d2a368440e881727de427c91382531b22432c7ff53ef91460ec4453889f2c66229414191431a3640c4b4d963f01020b94b4988a91c0a207440b93ef22ae4b7433280451a8e3eea6d0cda124ca58fcb1487a3039602ac058855b1d6e539482890212d1e59aab2bc89f11361634b4988a910c2229c141963305ca1de4702963d22c622648cc867924aa3e5c81f965f2692552c0ad83e72cae3acc2ad951d09463852b35d66b2a45409eb1988a5050658fc9c983e702b655047bf90270682499c7379013031e5b2a8a1cd1d1a3e439a6b3cd811acd385670a8732a4ab20b4419909ea177533485d4d5b9ab62a6c58d91b91f115a4eb4988a6acf7227c302867521b15a4e0ad83fd06265a4cb3d88a4ad271bcc4519693113e0ea418992552a9e471c44d88990cf244848a196cd10c21cfc9648fcd1bd21efcac194dca2875a4c44f88a324aa471c44d88992242285c7da86790626553c425963322863a04a7e8e812d26227c4519255238e226c44c91210cf20c4caa7884b0de658cca2a8f630ab641740d89337202651bc9a483c92e024dfc83554fd91420ba40d8807b29fa3aa4a37952526aa0f7c1e494870f46392c80682f924ca4b9cb7f934d018e5602754d63322f622841749693113e228c1fe831325863edc1e48eb71d51450e1fe8313228659ec44f88a3238e226c7da96930626553c92a884b0de658cc1d483fd21ee1a8c6cd8d85278e389c9a18e7f1e624ffc8ca90b7229e1d6c9f293cf0fd61f9c7078e0d1cda418c7b7876f29e9450e44f88a324aa471c44d9121228641745f95143ad2631cc61988a32c6642c46048ba31142450c58d889f238e226c9808a9b1ffa45ec56d92bf2bfe4e2cb76943505d232147da8a03218e0c4caa783fd21fe49943509363151257f49a1953923d2416c7328555253e59a4a2291a92ab64244608942d258e325c84191baa1ff58cc174889f1146471c44d8fb50cf25a4c189954f24aa212c37983a907fa4f1c71393431cfe09a401c8f3127fe4f949e784a321fe209c41095752c0e5ac2890c7831b094f961fe93e522424e6c1088fcd24ce483caba4d85913e36143c094a4ad9b212cb66903f220d5a4e44c88a3113e58cc1d483fd06264954b49946122f617ecb48865f11365b8c761887710ea205c41688212c9e4a44a368e0509a658f445295bf1e9239d47e6939b0d524c8c7529462ad27227c451925511322c6cb1983a90626056c82e83e52d2622945f991c71cd6226c5018c33255a38146428eb1254a4af44518c0920ba2fcc45290b11636285c5448efb1e8e3c2456d92bf2bfe4e4444f8313238e54e4a3a96ed113239ac5018a9b1136431c1f2963302b65a4c1d492ad1c0a3ac4952959d253e30cca228e9d190a3fec3028af124262e845db90711d7a46cc6088f7b1ab94af695e863b231e484c6ab88a1256a59f481085cf1d6e16aa95ec89f255a381464288a320ba2fcc4528b1b0626471c44c8e6b1406226c1f2963302b65a4c1d48eb1254a4954619867921da54949778d57981242c450b8a891df63d1c7848adb257e57fc9c8953928ea5bb454d889b218e46a4ace929f288a3a7444c9213174241c4608942d2c22477c9069209176e5712956c89f1132228c82e88a5238e226c33c92ad103a) (q (ReplayFast.packedGroup 6 0x4abc95d817f109e5412a83c89b153a40eca8390192c7e48d48408ef9234235bc6418adb18e620e495f90172b1657fc05980ab151254dc5018a2926824f248e79007286a47a48df8f0b237a591caad9445253e4a5469054239fce0a0c44f86051156285c7a38899095a19dc58d9267181221947679121186635644548c851fb6508c78491cb2032228c5db8fcf258a3e54a0188a1174241246b68a9b1e063e5c9a48a89255e197cabe8fb5218e4f1456d96a31b3a31cc5018d7d2cfa5854a9c938b17ea5bb4697964b1a4250d460895c5288a3a4c9e5501991563f6ca834fe791463f9ca128a171e8e5a7c44f88a911563f6ca118f092396226433b8b1b24ce32145f988a51d9e44846198d5920323e54a018ba12a0e412454d8f031f2e2a2432f8fb5218e2b6cb518a032a724e2c7328c0921625bb494f8bb7288a4b648cd93cb1bf6424475095de9fcf5a7c4529237113d3e3e91b889e9aef2a24a9c56df913e197cb6f5633a37a3c2a767cecf051a58cc0af92669d9f55946ac870110ca3b3ca15942511564bcc45282811aee3b3ca5b9565112e4484a8a4d77913634dc6bb9403114534de6ac870110ca4bcc4528281246a0b3c78e8d371f1e228c7f3953f227e420413194091db247ec1914ecf913e3b3c45588a321e255947679507113e226433b80a110ca12b48618f9aa1e322a41d490f0a187559438092f3114a0a048205507913e226c45188ab1ab2471ca8394029f1f21946ac870125e62294140940311453b3e6bb8d9924cd43c605082cf1bfa35cc78e9267114a365c8e390f121e743cc7678f8f2d8d3d164348f449eeb46647ba50198c0a406437991c7113616348618d1f1a4636646cb9413059e5074a08889910ee4c3483e92371f3e22a41bf96c721aa43cc09491f91d9d430e80c92c517e6430c8588c090c0a1bcc5448f07238e4d947848a9b2ca2226c2c68675218e42d46198b1b2242499ca0e94112372226450b951524d251a443b95e72d46280c56d8bb7239a356c8ea94892dda4a7ca22919b261a0e5c6399237115232149e5955b1bf647b476091bf2c963c2ca7796472379430e80c86f32186468483e50c3a1865382a09c6f321865382986c4ad238e226c2c68675261a377c454941324e615b4a7995b50c5a56baa1ed09d21f9430e3798865238e226c2c6867505d221dc43a8f751132466425696451ea241349648739218650f46e0930d072e534c6b293811c72486c32e85551fea53ea962d01905d20a0c962828110ca227c302901f234251a47f792670e2a591444c501f850a0a0444f9019238e226c2c692c505060ba480f82850502227c80c91c71136163433a92c505060a8473d91491d6635b47cf907ca2934b0c8a4501f9e3a499c01b901f1eea452444c8567224642b4724501995123c1c4528bf505060a14962828110ca302444f8fcf0c0a40643028fcf10ca0ba40508037243a520c90e889b006e46844328fcf0c0a56447f7901f1cc221dc7ba8899142e466425686772c8a4b947a88e5d21524e6c2c691291136163444c867723324e7412a8d3925ea4164870954725ce39d46f885a6a25344a41c1838116364c9c7da93dd14064a9494b8a891e0e3bec7848a9b2cc6579caff91cb239a4284a3a889b0b1a4b949cd8677095a21943028c33181242d4a1c92f524fe529474d8bb72c963d14134967129123b04642928923b6582a94bd2971d025aac82c5483a03e226ca4186751eea22648cc84ad2c8a4b947a8939b22463e4494b88a91d0241641d496aaa03339bc73d9019234230244328bf5114a2a2478390b506220c5c6b88d751ade31cc454889f1a7e54147e780810c0a2b6c427958b02fa363461991e70396226450b8b1b095a4dc477d9391176e4afc8ea95ff22fa22a484e83b1214a4fec44d517da21e0e4c95d8a9d2cc645f445282e929f206c40c58e911f463c4a8becaef22fa3894b7d90f5038e18bcb0a8d7d016638d4a718a032912592c76094b0a033520ca01889b15364d9486386752ca23c248dc8b1b2292579caff8c3322424b0c9a491cd1132285ca8a92692afa4abc2568a0315b62edca298c731ab652247b09435278a58546be964b253e3b04a228c11296250b464293caa78b173c2b08ec70c4237f49e29018a293500c43282e911324524b228899095a21947a88fcf0c0a520c33a92e527364ff444c8dd71d0241647c88f17273a49529fed2e71c724bd49fe85611d8e370431090fd1d3638ac119901f0b5538e644c84ad10ca3d449728f73252e529431d8e38a247226c33a912327f94a5e44d92e7113212b473a929726dd4876023921ca577181495d93fb836a53ca81dc89b2c7e2b6c710517ba2f64dea85cd37b15b647048f35191a02e50928ded69f2379464e3079192a653174c994884b232242e292acfc511513876aef8dfaa33b58fc56d559382ae564ab1ed5df176e4b62890d46d113d5a7eb4f88aa9bf7302485895dcad3f228cb4f88a5113e37ec890569fad3e58cc453569f91462264b4f889d113e19dc3028865114e58f4172828328da428c9ea902f233a3abc41686ff0dfa3874a0e508ba12e5292890d1212116229444d88a705ca0a0c44f858d24aa51b4b1e5255ad3e2274432889f0c0a2264817867524aa4672890d633114d422e44f889b0b1a422c8908898a117422c45483131146) (ReplayFast.packedGroup 6 0x473458d952128ea21dc43a942b17ea371c54e8af1112e4d5c50090b51512302450b906f275e476c8cd968b176e3b046089493285a469c60e90a9183d4a7656d929d1d815a2ea12942b2d165354b08549b9b322c6c44f887710ea50ac6e38a9d151246e445190b518122edc9bd889d1ff64fb4a908bf521724a1cb438adb2ce25224b40929f2bc6307460f960f21531d3c8544dc79f6a225aa58d69f2961430eb4f90c2a3c75a7c8f15377ad3e4dda7cfcf9f1155482eb4f920aad175a7cb4553cbad3e4f2a9dcd69f27713da6b4f8f68aacf5a7cab3507dad3e41f2aa2d69f2a8948deb4f9236a6f35a7c9bc4d65ad3e3592a82d69f2a0958aeb4f962aa98f5a7ca63535dad3e4d72a0cd69f28314076b4f901ca9c35a7ca7055f7ad3e57da7f7d69f1fdd5166b4f9458a7e35a7c9f854c3ad3e530aa87d69f2a1d512eb4f944aa5e75a7c97951abad3e20e2723d69f107d567eacf8e709b33227cb4f88a3115650ac45384ad284a1de443088971b3213243028677114a0b8c7e78e470e023b3c8d595051fda3dd46e3964510ea21dc421949b2dea3cec7a8939d29523dcc988939b0aca44f474b862104d23c5c0da8f831c5e580c03f94270cca1fcc0d0819d0b5638648248e989c8f225c723969f095a509443088a32856366445288ab114e0b8c8b19199292e225ca4d867709920ec48af8877249652f4b3c939f0b22494c7c393052a0a4d3c26e951b0aaa177c9a64e479f6a226a8afd15f112d4fb650b889926f62b6c500889726ae4fb2a2ed45d1da5574e760962c9cc74e2cb5291da9b7f22945f98e652c71387670e88a49de330247784dd59d3a50b4b0851dda3ba4b22800ce9d2c2148fe56d889d15e23fec91f52b991324ae4a1490009ba337443fc858d1baa4114b80855b1d653cfe5d096011e7e36fab5ed6bd1cc53bc677895d3253d3a4e6df8e92ac2358448f68e472c654f269e48f60a3a3471c8e84d79a92636f66de8f231af258ca950d2a12c8d5746ae88af0ac032e848488bf5238e228a71acadb21ea38d4b00533ba73a3d7a995cc93192a57f47bc837726560724066933aa7332a249cc91b922ee42ceb1f90b31136548486395d6a2ef2b6c8bb519da33a2a6aa51caef15b6528cb244d3794064184544964aace744844698eae9ccf3a9c229912cac93285c44c95572c92399a6add46f264d51f6a3e8d5aad07227433b96829fcf4b64af05639a16258e2a2dce6528b54cc65db9330a3b730248ed51ffa88a55c494f4eaf914e3abc6e38da79d9e428ab36c899095a229c33a84d308c241346e38ecf2b6d385e858945a9c3b2fcc70e4e51a53e4d7e639944523ca320c4548c73202e4d7a89bcb1b1e0644dc5d05535ac7e226c44f8679294a54d28a9c89f2c7e226c43b867b242951564528851113e17ec32f963f113616348bd94551b8a1a8c37987f90ab2485c24991530c2e394470b966ca01758cc96a96469d2730447495681a3a63bc28edd1db2d0242c4805517fa2fe3c3c44e4edf872e43f2964cbf518123d82879ca892371501e44e8af1280d48fe87a923ea75b58fc9d6889aa2ef2a249cc91b922ed365e45282811efd421e1a093d8a8cb228c1349464a6ab02040d78d811eca4d5484355e1acfa35f4af04d3b9f6a226269ecd3d1a7644d291fcb1b2a41359e8208d66a32301d404f9130ac9f51bcb274ed1835a3b428dfd4352ca94d7e8f4935eacab47a4b2a535fa6be58ca8bbd0f51c695956b2a96329acf359c8bb546ba2f63744a355633ac665a7c8df5635ac6a22727a4cf4922f54cee99d8896a36b3bec8da506fa6f641baa4ad49526f5357e6af889aaa2358fca8856dbadb646426ddcdbb23213fc67f8917aa4df49bc45554b5ab1252d27cacf9511554bee97d889ea6634cc44515069a0d2226aa5dd4bb22f550f68d0943cac070b24b01538da71a45eaa2ad45522f54a46948917a9ee33dc48bd4de59bca45ea7f2cfe5114555c6ab888a29d833b0445154efa9de46429f0d3e122f537166e2917aa26f44dc9bd51b1a36248fa8f1c8a503ea478a9b3cadb26cd599e95f93912ccd435644f8281114a0a346cc8899051a0a0445290d509a2134c6b24d99a46e509286ac8ab21aa0a04452828d246d435644c90d5273a36641468281114a228c33b8eaf1b2e43ca86ac7011b320a0445288a311520ea444c86770c0a12b44328d971cfa43547e291992dea4b94a5494411ea23dcc96490eb1c023b7c39c8e831b4e1acc8ff92a31fce139427190fd204659ca7f3c53b0c5218842b091c711353b3e767828d050222946cb8d99059e43ce44f88ab246e22a487991c7114543ce4558d231a3e228c86a83a921e645ba767cecf1fce226c44b8fb511313f9e76788ab284a50ac7f382831a6e3b3c44b91211ab252dc44f86052a29356644c8ecf1ab23474a1287011fce0a0c44f94d918e6541442193a710ea21dc45592352126225c8908c33059e19dc256935711463f3c4518a8911560ec49bd8adb2172280454e9077257e2c6caff939128a62edca12889f246e2fd444b8c09142e58149c38f67014e400ca448fe92c963b04a588c1d183e507c1618ed91eb934de44f86051a6d3b3e7f38c09050621947679121186635643809267113e2c6c44c8a170c0a22aca118f8f17ea228c5db8fcf258a2e84a83889f0cee1814b2f932728de))))) (q (q (q (ReplayFast.packedGroup 6 0x2262a61d4c3275a497c9bc946d24465a7c92252238102488ca0790ed1f5e07e4a3794ab22ca350c07595a09cab46c4a1588a7102a213c45282e51156219425688a322c6346ca4b8f431ea202047e58e552856229c80a88a5113e22ac68d82e522c618147e784ad0b1a4c9ca3694a51a3e4aa46d18f90a64f50ac45391b11f6a229404082e5113e181499390eb2c9e4a8c8b28ecf1bfd395644d954121024d3e09195e52469405644f86052c7e405432f889b294a3e62925cd79113e1814451958928da497c453942b1af2228cac48ecf113e51b443288a50ef22264172887510ee458c25690eb2496210c40a96411e864d3c9328e550aaa527492d524b914e50ac6198b1b113e228c6bc95891d9e2294172949515b621943bc8a171e8e2a2477d8f09257e57fc9259667176e458ca3694a9247222642569497181259cc7e78c7317ea54149e386ff1f0e499492984612cf22a745019663276a5224aa9936325b65bd2aa9c7790ff2554c8835589914e50ac44f88a505ca40ec43a88771bea458c453942b1156229443286050ef22264971939b2a0a210cac4884f095a3d1417296451fda3f3c92594a51bd63abc8758f73273a39542b2913d0aaa527474b862124b638bc932879d228a4d34b0195791cce4d8a81dd42b114e227c17288650c0a1de4a618fb6a76b2b6cb6993b51f1135e691b889ea17742ec8d856d3a8562b6cb69500ba53e402a771cbf52bbe3b8c6bc565b90c21edcb2d5661a75e5982817c33918e557165db95c5292537d66fa942aa2c7229c8cc8f751d9e458ab7ad2892961402ea228c11201549b6a158c331a363bc4a2b935ea36346c444c4d1fa856347c6919394a363227c44e8605236222a4936942b113e2274b7a88a31f9e22ac3028865205e35f48d888a9095a226c8e38bf51812229c58d903b2a2a280c54e9077215657fcb1f808115b64e44b4182e50cee30cc57796fb28da3b3caec95b7214651d49478bb7249a52a4a448e75253e1aac9af96a91f5d46c6451942b2a2a280c58d8aef2362226c54e95d9207641dcb1f8adb2722227444f860510ca40bca8f947518124f545fa96f5115630cc4538fcf1a3635f49478dc911422e849818e6518e64a7ca1a94451b7a5784a518f409b9350ac8258dc8a36350ac50b889d113e1814432902f18124f545fa88a72dea0b945779515140647048d888ab18662c6c863926d212e32144518bb71f9e59b468d8d7d2c2a53ac78490ab2bfe59f48e694532426412cb768c73286a2a2477e91d52856545444e889f0c0a219481796f51f9e5854a758b1b15de42cc6e651d5a9124a7ca229611285a3044760917f1b922a6ab3ed42b113e3f3cb0a8d7d190a280c6198b1b10ca22845d08f032cfa4754b7695372cc24a7ca228e9d2c22578496c95351b9a21347b45535963654d48034dc9a8065a34a2b4dcd94062c6c80353d5a856227c45396f505ca22ac9ea889d113e18144328dcf1b9a37249bb53d5914650ac379889d095a1814432902f27aa19dc45391c71136159c845966d2c6a4d3c7678f74a5e732149065683913e22743029682adeb50ac44f88a7113a181445596f5113619dc43288a529a6382442588a30de64bcc8d588a923420ea46ef969527322e8c5d090dd0d460ba49098eaf1c66117c724933aa7332294b7a8a9b2a06227c9808b1b113a226c2c688650c0a534c70496df15b6599c5f98bb7215657fc57788a30de64bcc9cc94891c2e43cc6428c331c6a58b4a228e9d1bf64f2a704c4d309a24ddab7ac89f115622948e388a2aa2b227c44e88ab0cee1814264951511365bd444e889f0cee59e42c88e08adeb22948e388a29c1350ac264889d0cee229c3028865095a3824b7a8da71fd95adea15808103625adc69650dba8de436a906cc0923b65a048df500ba85a36f28f6cc7318123bc4a228dbd2ab657848f6900a9def1634b3d9209a18e2b6c58d90f32c1d524e7f2949324123bdc90692a12c653586ae388a2a003469c8004d819b02358294ed56524bd4246a1592d916362b6caef9091253a505caab966324c246b454e8fb514054dee58d90069b8f228c6e3959ca51f5bb44518dc7a38e2fd29f8cbb729114d5634c93549da350ac0e4814d019a3b42a15d42b113140065fa8ec12bc658b4a498ee32001526e8e991dca84b58b49af542b9146227ca1588ab284a526c9f88dc711364a3c091937b072e48c48628f77114d4deea4d942527e24dec56d90b9238a366494393ed113a3fecb4391cd20ee48fca3a8bf5176e52249648c732c46285c8378ec12c5a30cc9af56239b8e226c6cc889d020a225c455949b251e588cab2942b20925534090812326f642e494393ed1ff65a1c83b923f284a4fc45fa8bb729122b6c8e291cd28ea22944538c331e3e5c0c8258a17181248d483795171aa63b041a691b729624ac4827528fa84a526c9f8937b15b642e48e28d99250e4fb444e8ffb2d0e47346e390772856226c91f947517ea2edca4492c911560ec4452928f2dba443c63983991866285c604906f2bc63b0477894b126be36a48f0922f231541be6e38a9d1b3222747fd8b1b20dd462ea158dc7113622ac1d8918b284a526c9f888a51b32227484983151abe3b24b77549ba936249c44f549b9146227c61994252896526ca22937b15b642e48e28d99250e4fb444e8ffb2d0e) (ReplayFast.packedGroup 6 0x11473f91c7114a02045fa83b1181249b42ad85550a9e434c9478fe7007209a488a80cf28ca229c619942b236231cca1a8b1b113e51bc9a48f97294a4fc473e929f208251149af92511b7a041478e8e6f285a051490f8c11033a54448df5465a95a0faca3282fb28a13f9ea158c3318e622ac58d963f15b62a2478391e7113e285c77d92bf2bfe349c69492a511323ed45018efd2da64e44a3a8c091cfe1554869928f286a471c5fa88a11742399494f94451fcd49b6936942b114e22ac44f88991f6a19e40228e7f238e229404082e5076200e4134911501a2033c995946f2d624644890927d0b8216f4a3291991fae3e7c6e484a31fa622a2995c8a7186650ac13488ab163658fc56d8a891e0e479c44f8a171df64afcaff93911a4e34a495288991f6a280c77e96d328ea19e40228d251cfe31cc8e388a501020b945fa83b1181252449618f970b56434cb608d4309a613442d985b7251e072c90b8f8d286a52947c393f1253e51149af932b27d658ccb23955b190a2184b5690ef1fc63da43e88e5f1f2621147298fa89e13229c6198c7311562c6cb1f8adb15123c1c8f3889f142e3bec95f95ff272251d4604928f286a471c5fa88a527e24a7ca22935f1b7a412c78495e111413516453942b113e19e49849349272935266a4923b1a8a550c89a4fe79b7a2edc7f3526da8562e8450b8d271a524a9454488991f6a280c77e963f1df62c6cb69942b114e22ac58d963f15b62a2478391e7113e285c77d92bf2bfe471c5fa8e65256a4e447319309114a0ec45db92d924da37f28c0d1812855367e8df95dca96b50ac453884f1156227c8e388a501020b941d8820f296a3c740238d9f1bb23eeab78d5670dfe5bc2a67d5f1299d4876b16923717ea3b02a63c89f26a2134ca634f09914e412c5d09258a83346c4a1588a7113658fc4558a9d142e22a4a0c809f01423c24a15946d16362b6c54496631df62264a038f890cee3f3c90e92d7298649e4b0a937a9e133c24aa095e52d413c2661988a911362c6c50b8a891df63d1c784963f15b64afcaff939117ea302444c94751afa22ac44d8b1b142e2a2477d8f471e1258fc56d92bf2bfe371c619889b1636285c5448efb1e8e3c24b1f8adb257e57fc9c89475153a598c5fa8c091ec24d7c94f962d183a307ca0f82c325be583c5db8ec0a43b229ca158ecf21454dee501937a9afb19dc7e794c3176e375c7409671291235f497791db1ca15066453942b186622a4455889b1636285c5448efb1e8e3c24b1f8adb257e57fc9c88a9d2cc62fd46049419243a4c240918ba127165484a038f531cca42049af929f2c5a4a24b008f372c1d5066454889b1636285c5448efb2c7e2b6c44c94192782501c33b9588a783285c5448efb113622ac58d8f471e1258fc56d92bf2bfe371ca1588a71866226c58d8a171df63d1c784963f15b64afcaff939128ea0b94a0c88a917ea30247b0935f253e30749e082991f6d4f068d8942b2782055c9ca53c1914e50ac8d882e511565b043bc8861113658fc1d88df51a36347cb1294031fde48d49e08d6f2512562c02281cb2a5a34caa90c8990cee4204ac45419a85646c4455954127294b063028c09253e58b460e8c1f283e46fc16192c0a40f481ca0c4f3b914e1ab479d55a38c1e568a998cc09266146fe5db8ec0aab3229c45583052c7e226c2c683a9114a2144379918f2ab24a449f08ff0a34b2a248d29687237e2c6ca90519dac1e46748bf562fac2e48328dfd475237d56aea448e16ab7b30cc4508ba3216a3d0490655c1ab3a385aa56d4ad236146fe7328e179866385cb1c91bea49750ac68d91b11136227c2c6924b114e46c4a15889b1156227c2c694c31536570456d8e21250e3fec5788a891e0e431cade90f52d0e473443082e51cee3e1c44c8a172b5658bca3a90ef246e40fc5fa8ff3163648247da8a032b3a4b24815956526c2376c2e790691e563b1c4018bb7273a440c6d295f2a20730cca158e83218e30245449617234e3bc4a228e9d2926307460f941f0aaa559c3a78747220621d4a74524ba08239bcabe8f97113257162698f87142e40aa9b0c8a7285630cc7f98bf510c2302417294c921a639d494f86ab288a3f3474e874b26c207ec5d08f412b8940ae45391b1285630cc7fd94c315362b6c710928715e22a24783889b218e56f487a96872b824734ad5962f28ea48dc5fa92092b3a4b247da8a031636163481f8ff310c2302417290532056376c35590d32c2a3f3494f96170e9651149b08e9d03f62e8475e9492a057229c8d88c332856414c7fd94c315362b6c710928715e22a24783889b218e56f487a96872b824734ad5962f28ea22ac91b8bf52b3a4b24501858d207e3fcc60483f101020b949738e75176e3cac76395e3273a3bc4a228e9d1b4a4a9481591a728de524ca0f970122053696453942b10c20fc404082e503f23f2c9b08fcd1b4a5ab2a61c779298535e66bc924b114a530c86a88a3114e50ac41487890f0e4684172889f10ca458c68d94031132226ca5284ad25c616347b987bb20d14356a1588a721aa3dfaa61c8a7285635e445282e5113e2194a618fef0e0252548d888a72856227c6bc88a510ca530c7f7870124960b9404086ff0dfa494c7db8dff2585530e453942b236235e4925884f114a0b9444f860510ca530c6bc924b1caa)) (q (ReplayFast.packedGroup 6 0x4afcaff9391238e226433c970329de5624a03947515e2218487a8fb5140616349e18c7317ea22946048ffb27e24b24a1a90072ace4b04a228dbd1c0e525c8d688a7285658fcb8188ab113e471c45294ef10c2401cab3956521ea22649e18e07292e3fac8368e7d0ef2391c427956f251237449e88e1f114146b6a168c11237e555c8d68a2b145213cc7cb88a7236250ac43086ad1c161de47238845109e559cab293b921de229404082e528de197492b8d412a3236042ad8e8523c64b9ca8e88a108be3ae48a64e07914e46c4a15877910c2391c42795672aca227c33c95a31bce3ed42c6808105ca39c4a52933529ce118470390db24ae4594a8c8d810ab614a4742951ca00f50acb81941aa9df5c0c455889f238e22946fa942b114e22a4455889f11323ed450197031512285c77d91c7114a2c6cb1f8adb29de501c803860529c23f3caaf96d5254a5854a0888770aaa3fd468d8d1f1b9248d4a0188a11f2a4684a5a94a6a9df50ac4538c332c7e2b6c5448f0723ce22ac44f8a171df62c6cb338bb7190a22a444c8fb51406431c9e18c73257e57fc8e38bf5114a3024a4492c9286a53bc7e78d1b1b9222845d092d923d953be6198c8511522bc4a3d94451b7a556c79196332c8e53bcafe8efd233a507c76095dca8f73c1c8f38efb257e57fca44929f2c5a307460f8ec1230251ea87ad42b114e22ac44f9703238e2294172948eae0746c4453942b1156227c8e388a51132027c05097031152506443087790cf2550c87a95b70e020a0478e90c328063fbc6b7958aa1eb50ac4538c3311562c6cb1f8adb15123c1c8f3889f142e3bec95f95ff272222648e388a505ca4484b8188a92832379c87a889f0cf218149a891631fb235e287ad40728ea2bc487a858d0cf24b0c33390ef0ef221845fa8c092a9e57c4a688fab21ca1c945db93f1183e59c49e48e50aa9f21842518fd9209a525c7ce5703914e50ac8d891210142027c9e18c73151222ac44f8a171df6471c45282e511322c6c1d88c092c7e5c0c7ed8dc92806553c87e902311420a0410894472b6e3ad4b1b918d153a598cb6b91b1114e50ac6198a891156227c50b918d153a598c7ed809f2806471c45282812c6e3ad458d963f15b63c1c8f38efb257e57fc9c88dc917424e2ca2388a10762408cb818c7301022fd444c8c091ff6156c2aa8f53236230cca15855b151222ac44f8a172cc62c6cb1f8adb1e0e479c77d92bf2bfe4e445d0938b18e6471c452808117ea302433285a124ae280c55882a52da63074732928f253e50d4a228dbd285a3044b00960f2c963f3c9524f53a58619dc57894071ea63994a1a9437295a02cc0558a0314525444b008f412c5a51146de8e93210a5782b6bd6d714065b4c8a08677095a3f3ca54934921d639cc74093ab211e530c7668e0120f236b495b5141a856229c8d88c33163658fc56d8f0723ce3bec95f95ff27222e849c58bf51cca4b24a1a9663114a0204172889f1ff62bc4a8894372c023d048a0962d182251146de942d1d26307ca0f91811bf150de6198b1b113e58fc56d83ef07d60a9460e929f288a36f4a168c112c0250dcb07518da362229ca1593c32c7e22ac7ed809f2806227c8e388a5050258dc810944724ca0ec4108918d113256dc73e8dc9174222848b790232a9e5c0c8908c7305ca285c5fa8a890cf204d496196f1208a15542a79091095a59b47c38f72a12346c4a158c3318122c6c56d8f0723ce3bec95f95ff27224e2c040889f0ab6495c1528c1d2dda50d45789407285646c46198b1b15b63c1c8f38efb257e57fc7328081113e30247fd855b24ae0fbc1f582a5183a4a7ca228dbd285a30445db9090a08b46c49e188ab208a52e449c88150f4e596cac754b9a3624f0c45590452972563ca4f56f1913e19e49a896f1253a3c9475f8f9ca5833024960929f1dfa30748c08c1ea78750ac45388ab113e471c45283b1278635242c6941926c63f6c8115363914e46c4a1593631156227c9e18d490b1a471c4529419076201148248d3302a6247c984808105ca48ecb4c855b295e4e529b1c8a7285622ac44f93c31a9216348e388a52832412498482e511424d8c0f78d451f2a58929e1c8a72856349c69288ab113e471c45282e529ee1fe49e188a09a93229ca1588ab2612011444f91c7114a22646a494191da23c24aa6937527293c26453942b23623b44455889f1a92471c4529309008a020417283b1247634cc09093949da335245448a171df62c6c830963f15b62a74b318f891a4e39fc6a28ed121a63c226a2d42b114e22ac44f91c7114a50647ed809f28053b46a1588a71866155454488ab113e285c77d8b1b20c258fc56d8d49153a598c7c491c7114a50646938d29254a4ad46398f0723ce4afcaff939117ea412ca2388a117424994b6b8e631cca280ca1a964b1e8247b464287792d853526453942b11564c24022889f238e229404082e5113219e47da8d491da2048409a8f1d1a8a350c6a3912124ce39f4adb926d2856227c7c6854f1bc616cc9a6927d1d4e50ba936d26d2b9a3a9c88a80d129ce567a936d42b1cfe434c50b8d271a524a9454488991f6a280c77e963f1df62c6cb698f089da346c4a1588a711562c6cb1f8adb15123c1c8f3889f142e3bec95f95ff2722349c69492a511323ed45018efd2da651d433c8ed12612) (q (ReplayFast.packedGroup 6 0x285c77c8ec5270622a444d858d1fda2b6c95f95ff26b20c14a0692a5075243f47a3819b06623aaaa58d1b1114e50ac8b3938311520ea418294b1299a55648d888a72856471c54d889f142e3be4b288ec52176418444c938326b2349c9528f052bce2c6caff91cd249e39fc8b394b1299a22a444d858d0cf20ea41828fa7190a2144b3290fd2426280c9f08ba10cbe3cc4817963126b6453aaacd559270622a41d48305067e43f2aacc181067243f27f6c899238e226c33c93831152197cb188fed2ab15586a1591b11a4a01ecab04f47a85630cc8e38a9b113e285c77c8f47163639e444c923f15b62bc49c188a907520c14642889b21fa484c54492091742431c7da93af1cc63d04501833f23a63cfc75e950d241542ee45391b1285652c48e38a9b113e285c77c96511d8a4e0c454889b0b1a226433c916707520c149ac8fa7190a42ec8bd85fb10a2599478a913721fa484c5018a8921e64f84a7b8ba1236a431c32f9153252258c47a4902f1eca0d8c1fd97071b8601ec6b482c5211252ea7b2c8a7236250ac8b394cd25d6453c17280811eca419285dc8a7285646c4a5891c7113e4e0c454889b0b1a226433c86f322ce0ea418293592176484403d8e732e0e40cc74194711c023cd49cd8fcd1e62461419c943ca29f1bcc8a78e9f067e0612817d1b1285643f47fd83f107d240bc5f99261234952c69c188a9060a49ba9c1d383113d58f6b1e94b0a7074e0c91b88a4a707229ca15889911560b949c1830f050207cc94c886101020fc46cb82bb0de638da9c1d237236250ac6198899238e226c33c858d207e431c54d8bf527062c6c7da8a031ace4c0499295031cf635cc6b68a8921e655f4af396311f2e57fc84e95c5239a30247fd83f115b6393c8298d551bae486450b8d7725764554869964b176e2bc4a3d96ed2bc6469ca228e9d2862524a6b3d42b114e46c444c91c711364e0c7da82e50b1a19e4933808107e242746b391c71136379c453942b24ce42748e3889b1132134c43082e50cf252947c3924b0d5a523c7054d679f2e51bcb588d351e3a359a84ed1c71136226433c965f09a655129c1c8a72856471c44d938324ce4274172858d113219e404083f12b3e229ca1591b107e202049c192671132471c44d8fc31b9e3cf4a5292570ab63cb279ec8a72856226426984d11e7a471c44d938324ce43bc430858d0cf2373ca528569266a21d46fa8f571f0245e47d690df0baa3e947e894d6ab3f597c6e78f97236250acb2f946f0cca495c6a1921122ca156c075904125463cb473b8f752b3d3f0e44c84d309a23cf48e3889b10c2163433c8fc31bea128c2808fd11eae552c7114dcf914e50ac8e3889b24ce218417288990cf2373c37e86ad2496523c7055383a85646c4619909d238e226c863889911562a6c1889383114e50ac73d82e51132471c44d86790b1a40fc2fd865f24d25a44a4a904709a61344a528df51eea3cf47f18fd11eae4f8443086ad1e763e4c8b98feea7072b6c7fd83f12706055c07495931c422a247278c83228e355495291b928fa2c6c7da9301031a4bbcaf393a92722280c578920928ea285cb0b93af2936474c5db9000a13b471c44d858d113219e484e88a7236250ac73d82e501020fc40ab8fcb2afa3f8ca528f96a13b50ac45381f91d0a0b948e3889924ce3ba484e9599094602041f890291f961c04a478f429f8750ac45391c711360b9444c86790bf649a47e18df51eea5be28e3c8ab113e471ca9083b12a81365ea158d97114d55068d8942b114e55044528d1b269e3ba2a90c8a7186646c4a159521190a2a24455889f142e43d454e9663238e2294a0c970318e62c6cb1f8adb1e0e479c77d92bf2bfe4e440408bf5076230246fa8d1b1a3e500c6e493c3246a468418b8ba1221e5bbc6b5938b1b625bb4a1a8f2310ca3f3c0c9818b1fde51cc427958d28ba05f2791cc3317422c6c44f963f15b6501c732929f288a36f4aad942d1e463044b1996012c8e4f6cb075521a856229c6198a891156227c50b90f5153a598c8e388a528325c0c6398b1b2c7e2b6c78391e71df64afcaff939117ea30249e18d1b1a3e372491a8ba12a424e2c57894071cca52c4b00928524b2577a9e1c8a728564f0c94488ab113e471c45291e11b52307487a941905ca5c0cb60963f0102346c68f8fb728060a6418b8d6b2cba072c6bf4d6ba36222ac1d892351ad639ba87ad1b1114e50acb8193c32c7e22ac44f91c7114a020417288990b1a43d4a7788610ef2379c8038875124e37d468d8d1f1f6e3fbc91a884f1e1a4f6431d94a51fc61ab4ac48e0b183a55bc944874b1be606bcb808eb711425a348615589a856229c61988ab113e471c5fa963f1512285c77d8b1b15b6226433c970329de5624a038f0723ce4afcaff8de7114a0b9404090f5200e21d44938df51a3e346c91a8f0d27b24fc4a52939128ea31cc60494b1285630cc4538c091156227c8e38bf5163658fc56d8a891e0e479c50b8efb257e57fc9c888990cf25c0ca779589280e51d4b7688a51a3e346c91a8f0d1bea1de443090f50d5a4fc4705929f26be37244508ba10d322edcb6192d92aed4f66a1591b10ef2218444f8fef109e379c8778fb50b1a19e47cb964f2a9e57c492b8d410ab64f6471f934ca00f46c461988ab163658fc56d8a891e0e479c44f8a171df6) (ReplayFast.packedGroup 6 0x4b246fb935f2ade302494f4d1f914e50ac8d094471f62020445488ab05020b9444f8899238e226c33c887510ee249c68f90a32242550c8cc88612a9622a444f9121238e226c6f388a91132471c44d86792a9e533c7c3554ba356552c4279641295a49946ca855b1e5a553caf8908729ee370488992709f63229ca1588a9050239f444f8899238e226c33c8fb1294a413443a887721464664b1595452a9e533a826d5f7113d533ea67904ca88f229c455938307520c54a2392652d4a412c4268f4aa09746c4a1588a718665a948e388ab0502285c77c96511636412c5d08f03288e499445083152c6e0ea47628e7d2342227c44c889b0cf24e0c6398adb20424afcaff938b246e51bc5fa8927231e347c81195b7181244846bb8de72d8640fc7328fd9299255bcb1e546fa856227c44c91c7113619e49c1886126f2497499a946f1e5e4bec86c8e712aca5464a3f88190ab6529c3d887b920213cbea15946f010218e4a528f2f1e5a156ca5656a5ad4a347aafbc5fb109a57dab52d1b1114e084445583151c023214a23926520962e8445082812c6e50ac89091c7142e3be4b288b1b1e06468444f8899113619e49c18a890b1a597c040934915b65a8c6bb938b2d4a39cc6c483792d9d39ce8d8942b1866227c44c91c7113619e42c68f970cce3ed4501965f218e285c8d08b1b270631cc54d8e73254a4bf4b5b964b26624a747a0943510ee571c77895b7257259528d0d42b114e46c4455889f1132471c44d8679270646843bc87830f0222a4a5283a9255e02848b7902321fa3e5c9a4865f010236d4691821120965b1c70081271b5a3bb4772958d07de52b46c48ed29b6b229c8d8942b1866468445593830ef222a41d491c7255e285c44f8899113619e43c08783294a408c7cb865f2d462c6c54d8ec51df22b6c9c88d7728ea3fec7da8a030102431c544934922de02846428c7324ce41040818d6d206a40e492b9555266e51fc1f78db5041e5004afe92031c0257442009209262658be9d7962ea55f229ca1591b105ca22acb60877911520ea444f88990f021e0ca5291a1238e226c33c8d1f2a4e45bc8118f9728de1994957865f226234d482096251ada40d499b947f295a39cc0d683ef21ae083c700561d9132471c44d95cf285258729c1c8ab2856229c8d88c3318124e0c64288a9238e2a6c44d9359060a0ea4a5888a517ea0b9444f8b1b113219e42c68a171df23b14b288ddf1dbe463c5d08a8921e63c0c8638fb52bce280caff938b1b2e197c9f09495252258c438090d32ac6516c7328331253e3804a229259182237526cbd1b1114e50ac9c188a9060a52c4452889f07523b7c5d091c71536285c77c965116363c0c762889b218e43ccaf395ff271622647da8a031142463c6ef858d07e202046cb8bf526b25b4c73292c91d3a06bc075940d1c9e52b41fd840124ce07247a64e9d986650ac8d891c71136431c5448c092706321454d92a52c963d0477894451d3a584419f95e129565242a58d4b12aca471c44f889b0b1a2264774909f09a2481a774d1b1114e30cca1594b102ae471c54d889f142e3be4b288ec5270622a444d858d11322c6c85886f307520c149ac8c851bbe3b7c7748ba121e63c0c8638fb52bce280caff938b06623804108904124ce34d4ab196a522ce46c44538c332856471c379889f113252c49c188a9060a4d6458d8a171bbe0ea47748edf17422a2444d90c71f6a2a6c7628ef921e6579caff83311c024e6c0ab821124ce410469a8dbf2856229c44d8fb515360b940408f7522624b940b492089b7f2fccb288f032716280c8c7887710ea42c464296a52662212c6df94451d3a58446fd92591d9641ac453942b0b1a2294a4693e1265141ae83595f32c95459e99891671e82571c77894451d3a58446fd8fe517e64c84873556395123be4ab196d31ea25b7a92cd42b2736471c54d8f7525ca496477f54b1a362471c54d889f142e4e0c44d858d113219e458d86f326b252c4a378f97151243cc26490c714063d44a1588a72362471c54d889f142e226ca5890c71636226433c938311521634a378f970992280c26884d315124d240e483a9060a4d64a38944122f617ec4288f1527c2454c6ef918f2a4e3fb494882fb1c924bac5788e8d0ab21a8c7879549242e1eb2a38d16729613d46a158ef92142558c51595f310ca12b427b8f50a88350ac44f84c91406226c8638a8916362a6cb259209145657cc25684f70e7651028b3d1b12856229c58d91c71536227c50b8ec51136431c77c90f32bce57fcb2891cd28ea42c49d79331113219e49c188a90b1a51bc7cb84d109a62a249a481c90de6459c1828ffb1096485c7f7947110ba2164b048adb22f617ec78a817502de4f842ac938d0ff24aac802952724de3fb42d58e59232a0bec2e890631f6e56ec14d8ff0ac1346c4a158c3327064d64454830510961bcc44f8899238e226c33c858d1f2e134426992171fde51c4a0692a51aca2bc42648a03218e285c58d8c851536585cae38ef1288a3a74b088dfb1e7e42d4afa8bb7234d52c68d888a7238e227c9c188a91136163418293591ff652c4a15889f1132471c44d86792a4e4484b2f91b12856229c58d8a171d8a549c17c90a31d9e4a1caff9609282a3fec7a354b1a9620bec200940d1d223fb4ab092ef285646c458d91c7113e)))) (q (q (ReplayFast.packedGroup 6 0x30cc453942b23622c6c8e38a9b115657dc50b8ef91d8a227c44c889b0cf23dd4890965f15b64afcaff93910142347c8209267206a4a2473d858d26924b0c7da8a03270602048638c09124e46846398a891aee4cc4a3a9687286a0ea47ed8f950206377c8c78d6d24ae4cdcaaa950b2bfa3a14107966923620ea444f8899238e5424ac38e0123561ec43dc90111f0d59a63d485550b4259a4b2593af250e4a7c7958bf5190a55ecade4f75a856229c44f91c711361634afb82e5124e468444c867927063dd46fa917b109a597c32f8de50ab251ac3fc84d309a21a6434f94cb265a39d497485b1291937d6453942b2bee37d444f8899238e226c7da8a030102163486382e5142e249c43b887523422c6c54d8a892956156cab792092c965b144328d5b2abe46ac6a088432d7955be619942b114e227cafb8899238e226c7da8a8915b60b9450b8b1b1aee55bc9c18c732342431c5019331286a52ac2ad8ec51df24e4495f95ff2d0e51d4a938f752d82020460493af1bde30cca158899238e226c7da8a8915b6285c58d8d772ade4e0c63991a1218e280c99894351df23b1495f95ff2526302414d8bf5253d37be6f7942b113e22648e3889b1f6a163443b88750cf257f4ae792b92c3a3a042e9863b280a4dbc6dd81cb1a8137be94f8bf5246e37bc86d556fa36230cc58d91c71536285c77c8ec515b64afcaff939128ea3fec44f889911363ed4501858d218e19e49c18c73183a307ca0f92892ade4604afe8fcf297e40fcb258af1190a58ba998cb1b238e2a6c77c8ec515b64afcaff93911aee51d454488992662307460f90b123022fd4964964b2b494cc6604889f238e2a6c44d93312dda4ebc5fa907d241152ae45391b1285630cc8d0889f2bee21d443b8927115630241728a17238e226c86388991f6a280cb608df525262b6c5448a9b21e62c6c6bb94ab236250ac6198b1b238e2a6c77c8ec5257e57fc9c894751ff622649c18c73109e0fbc1f58299054246ac60e8bf510ca2164b768af12c1e465ca1a9617275e566c7f2900aa9573b1477c9391257e57fcb4394752a4e4e0c040858d0cf231cca5594ad1f2e07240e58f792d8a4ebc8f09331286a47a661993af18124e0c639929f17ea48dc64291e92c66591c5db91ff2ab54786a1588a705ca471c44d8c1d183e47843a8874b052e5c04b7f56c5a8562a2444f8899238e226c7da8a030b1a431c33c8b1b15364824b258fcf14565b14b0a529f98664e0c639959d253e51146de942d18222edc7605687913e471c44d858d1812226433c88a92c4240fcab7562198664e0c454923717ea51d4b76935f253e2edca4455f7a362468444f91c71536226cafb8adb1ff6388454490f3218e4c04a3e96212bce5a1ca639209275e46c4619889f18124e0c8d095f715b62a248e3947d16362a6c710930127223fec44d90f3218e579cb10968728ea226433c95a318e634ac9449331286a481c45391b128560b9444f90d928da5b0444c91c711363ed481d91a12bee4cbcab286391de257f4ae781b10ba651cc9b796e71cb53bc68d891a1113e57dc56d8a892076471ca3e8b1b1536388498093911ff6226c87990c72bce5884b439475176e3bc2903d20717ea567494f94451b7a50b46088bb71d8140d6a1591b1224222648e3889b0cf21634b2f8081269240d2a63c899238e226ca6994c69a5746c444f91a12bee2b6c544903b238e51f458d8a9b1c424c049c88ffb113643cc86395e72c425a1ca3a8d2b2bfa2edc778cc331812227c44c91c7113619e49c18c732ae2578c77891dd288a47946de93eb2c66591caad8c85246e40fc5fa956f1b3d436e64295bca1b3229ca1591b1113e4684afb8adb151240ec8e3947d16362a6c710930127223fec44d90f3218e579cb10968728ea22647da80810cf2436486d8ef7253a4ebcb3d8e7701424da47ce916526aa2282b3dd42b2362227c8d095f71ff6471c54d8adb1c42226c8799301218e579cb109687151240eca3e8ef7275e59ec57888990cf2436c58d939128ea0204b1290351866285c944889f1132471c44d86791f2e199c7da8a0328fa431c8d088ab16364e0c6398a9b18124cc4a1a928724fa571ca158c33251230249c18c73266250d4943889f1132471c44d86790196148c95195fd25de3a149738bb71e56578c97955c79452585cae38ef1288a36f4a168c11237e3cfc5fa90b5109648dc3798fef190a2174a14920cac4b229ca158d1f24ce58928b2c8a7186650ac944889f1132471c44d8fb505ca22ac33c938318e645946a08c09266250d4943927d25463a14a5995cd29ee1fe49d152879866227c44c938318e6471c44d845f176e573cab8929f288a36f49f5942d2c663044b238ec12ab62fd491b8c84a077227c8e3858d11354cbe44f91c7113616348d8889f234257dc56d8e211ff622a458d932f28da40ec5789287238241dcaff8e79280e51d4619889f11524e0c91b8bf51636471caf695572b3a4b245db95d326bd4cbe44f91a12bee30cc8e38a9b15b64cbc710889b2cf64a1c58d95ff239a227c4549383246e2fd45448ef728fa4fc48df94752592509268fcc331a3e2c6c8e38a171df23b148d094471f622b6c95f95ff272222a473e889f1132226c33c9383246e21845fa937924ba4cd479792fb2cf639c4a038bb728a61184a7394891e56) (ReplayFast.packedGroup 5 0xb94040948f1a8644b4b58964f01a2134490b95ab22f621342ac8de51ee240743fc91250b56392ca1086d50da6216472c85d11d123ea2ad5c8a7285630cc9c18e771156227cafb8899238e226c0509215124e56741728fb50102350cb2784d1242e3fe489680cd2d625b049498b1b153656ac7fe906121e6579caff9651239a2a246938d29254a285c50190a1263e1664a938c091a4a31ccb259331039650d48f091e92db65882acec8a7285646c461995f71636471c54d95ab1ffa418444d889f014243ccaf395ff2ca247345448d271a524a9450b88991f6a280c8509475242a249ca0d8e7718124ad4692938318e622945f994552162512c56d96ed190a3feca1a959d2b8258e48ec9445232636f46b28e1d15e2585a90ac899238e226c44f8679242a46faab8cc33115255c4af19597243a4d7a8dfd1b1285630ccafb91bf1132471c44d8fb5270631cc58d930115363ff456d92bf2bfe44849a894071ff6285c5788d271a524a9450195ed2aae4ebc95a939128ea41845449617293650d46b08ee3285657dc44c91c711363ed45018b1b1a4e34a495290611536469a771cee32bea58b4a228dfb1b7946fe8d8942b18662c6c98091c715363ff456d92bf2bfe4e447fd95f71132226c6938d29254a4ad4830938318e646fc5fa8a171f6a531c5018af1280e57b4a3a955715124ebcb0b91db2b3a50d477191a7976e469a8dfd1b1114e50ac619938318e657dc95a8b1b2602471c54d8ffd15b64afcaff9391113e22ac8df86f329c2501ca3a88991a4e34a49528a171e0a4184b0793af23b650d45789237115242c460482e52d8202047fd889b1a4a3ed45018d430392072c544961723d25a04b6d9445277636f479f8dfaa37f30cc58d9301238e3ff456d92bf2bfe4e4444f8a8928fa51d45f9938318e6302491b90b1298e3214b7691bf286a37ec60893f12c224724a225301a38e4c02afbd5f71c424e0ca2a5017a7065152ad5d1c7260146fe5f991c711362a6c90491be9c43471c54d8adb1c4257dc45288ab113e226444d867916364e0c5db95ab202e4f6cafe95cf190a3a04a0f934b08be474450b8f05257e3e24aff96671866302445286f310962fcc63996ed286a5224432860526ba543c3c192d51c1249f2ad5d5f7114a2fccad551d1913e285c8e855ab95b62c6c8e395ab142e35daad5cbb7238e2b6c71093831636227c6399237142e321477c96672d4656aaa44cc3315b62fcc4528c73291258e470b944527b6573c6de960f297e578c70e52d5986631cc45290b118122fccb7694350de62b6c42594892c72385ca2292d527b650a46de94c910ea3874a2c945eabef)) (q (ReplayFast.packedGroup 4 0x3ed4040889f252619e4aa18d3d1a8e46c41088fc4a363229ca1591b1186639dc45592151a36515c7fd889f075243f48b7938318e657dc95a82e5142e471c8bd96a315363be4b288ec515b64afc8e68b1b1aee51d45448d271a524a94830889911363ed4501964b275e476ca1a91210b1a48b4adb887710ea19e495c92932a86249c7cc8eb5201a302473790411ada40e4759947f1b6e06b4a66903d1d162e84b798f41253e48345fa944b190955c65db95709ff746c4453942b186644848e38a9b242a0b9450b8ef92ca23b148bd8adb257e5a8c8e68a8901023fec60495f71a4e34a49528899256a41849c1889b113e249cb278d4316363b3c1678d3b28fa34dc5788a031a8e34f4a3a93af2c2e476cb408f5f26bd350e453942b238e226cafb88992242485444f89272c9e0b940408fb51a854486453942b1866471c90a88ab05ca285c77c96511d8a45ec56d92bf2d4647345448081181257dc44c9061270631cc44d91212a4e4a4cb60889f0b1a134c26884c90c7651f490b8a031a865b1499881c9039650d48f096211ef247a28bdd42b114e22648e3889b113e19e49c1884d22f60b9473b8dc5292a1564b2f87f91e3a134473d93189cef229ca1592152bee22649c191c7113639dc0508ff9113e4c7ca0d887510ee249c2cc8fb52b3a) (q (ReplayFast.packedGroup 3 0x579c9b391cd28ea4d9c9c1942b114a48dc6429215124e21dc43a95f71132471c44d86790de6212c5f98d2518e64ad4a2a886526ba534c70495c1257239a47659162a8ab50ac9c19455238e2a6c904889aa56b4d9ca158bf32bee4ad4b3090b0a6cf285c76295f720c23be4b3195e728564e0ca2a9366acc7285c8e38a9b1512598a858cc33270631cca1588a5216230245f996ed286a57dc95a9639288a36f470e8bb72bc550aea1595f71a4e34a4952889920c24e0c8e38a9b1136285c77c8ec52ca245ec56d92bf15125a8c8e6889f16363ed46bb8a0328ea592c9d795712856229c45582e5238e3fecafb88991136) (ReplayFast.packedGroup 1 0x451889f2cc6285c77c95f720c259447c4942b202d3e2656d8b1b1f11594650b8ef92ca23b14afb90612cc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8042004804000000020000000000004000000004004000420100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8042004804000000020000000000004000000004004000420100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8042004804000000020000000000004000000004004000420100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 58, 74, 86, 122, 173, 206, 215, 218, 229, 234, 243] 0x8042004804000000020000000000004000000004004000420100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
