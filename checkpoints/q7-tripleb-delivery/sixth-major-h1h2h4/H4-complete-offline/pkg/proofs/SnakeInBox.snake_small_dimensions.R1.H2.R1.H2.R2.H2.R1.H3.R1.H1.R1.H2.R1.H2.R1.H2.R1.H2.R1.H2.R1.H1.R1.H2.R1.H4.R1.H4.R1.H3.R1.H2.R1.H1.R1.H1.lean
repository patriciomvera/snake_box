import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635469893)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x140850))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd2d9e33a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b435865) (leaf 0x138840))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb355f2bc)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea5cd252)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110619430))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1662ac51883) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb824c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea39452865)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc3d802fe)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12e82c)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea35462855)) (.fork (leaf 0xd219431845) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x107131) (leaf 0x20238440861)) (.fork (leaf 0x1822844f821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12581a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xbc5712e0)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5b036)) (.fork (leaf 0x1b22e44c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf1ddc256)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d21a433865) (leaf 0x115623444))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe45c1380)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x108177) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xff5f73ec)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xce19431823) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1620c417811) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd65a5348)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1da1b43584d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x11b806)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee5d5254)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17a2ec568ab)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a22c448889) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe25bd24e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc758730c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xda1341680d)) (.fork (leaf 0x13a26c4681d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfcdf225c)) (leaf 0x1da334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c698c7)) (.fork (leaf 0xd219422825) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822844e821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13a2344580d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdcdb2362)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128649276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a432849) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe75c7250)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc2d83b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcf597242)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150870))) (.fork (.fork (leaf 0x10615d) (leaf 0x1025fd3f8)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021842c851) (leaf 0x106605262))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c54869)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd4da2246)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb5563234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x110a1f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12a8a4)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394568a5)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21d42a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19222424809)) (.fork (leaf 0x1422744d895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfb5ef3dc)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1d432863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023e440879)) (.fork (leaf 0x1422744c821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1962ac45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e639c728e3)) (.fork (leaf 0x108a0f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11d80a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x72064)) (.fork (leaf 0x13e2744d81b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3de0258)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21c434865) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe65c5250)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcd593242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1c61ac32863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1621041882d) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4c821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3945686d)) (.fork (leaf 0x19226444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb956b236)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x4e01c)) (.fork (leaf 0x1b22644b889) (leaf 0x149862))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12b8a6)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b23544c859)) (.fork (leaf 0xe21a433865) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc5b8b3)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a625449883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe35bf37c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x120890)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2844e81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfe5f525e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x134838))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15629451883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12689c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11e88c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf7de825a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61b43584b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb155b2b4)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x115195) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x129822)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d85d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd159b244)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e25c4781f) (leaf 0x151872))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff3fc)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0x1021842f859) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a473869)) (.fork (leaf 0x12622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x123896)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb4561234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeb5cf252)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f636c5d89b)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d432855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc4d82302)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfadee25c)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca1a432863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023c4778b1)) (.fork (leaf 0x19623c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdb5af24a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x125643484))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xbd5732e4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12c828)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21e434867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14585a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021e42c839) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x121812)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0xd619431843) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820c416829) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x19224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x107147) (leaf 0x124898)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1da1b42682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb615429813) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce19c23827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12f82e)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3646b897)) (.fork (leaf 0xda19422825) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdd5b3364)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc157b2f4)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d8aa)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61bc3686b) (leaf 0x1378be))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc738e3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2744a815) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe7dc8250)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x107607262))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd5da4246)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb6565234)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xed5d3254)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce19c31847) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c578a7)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12781e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc6d8623e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2744d895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfbdf03de)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca19431825) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdc5b1360)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434851) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x79072)) (.fork (leaf 0x1b62744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21a432829) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe6dc6250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xce595242)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1422741081d)) (.fork (leaf 0x1be2844f897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x101dfc260)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3646a855)) (.fork (leaf 0xd619c31843) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3345686d)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xba56d236)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5602c)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x103153) (leaf 0xf0dda256)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1151d9)) (.fork (leaf 0xd219c32849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16626c49883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de39c718c7)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xca58d240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfedf63ea)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c629451883) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744680d) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdf5b724c)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3b472865)) (.fork (leaf 0xea1cc32835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc357f23c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x12620c09803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac3184b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb255d2b8)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2644b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe95cb252)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd1d9c336)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xee19c1b827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x103e003fe)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0x10c15f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x20220438841) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x123816)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43584d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11a804)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeadce252)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c4f89b)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ea1d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc4581300)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12e8ac)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3544a855)) (.fork (leaf 0xd219431825) (leaf 0x133836))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844f821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de39c5786f)) (.fork (leaf 0x13623c45883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbcd722e2)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x6604c)) (.fork (leaf 0x13e2744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf25dd256)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d21c434867) (leaf 0x13683c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ba36c668cb)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x128820)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021e43b859) (leaf 0x133e604be))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcbd9031e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c69853)) (.fork (leaf 0xe61ac32863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x124818)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xda1942682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xb7d68236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x85)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x340580a012223846010) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe2dbe24e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ea1d432835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc7d8830e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf23e2)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ca1d436865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3345688d)) (.fork (leaf 0x1c22844e821) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc0d7a2f2)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d21a432829) (leaf 0x13783e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728e3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe75c738c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61ac2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca12422843) (leaf 0x122814)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x10815d) (leaf 0x102dfe260)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0x10218428821) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820c417811) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x105145) (leaf 0xd55a3246)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746689d)) (.fork (leaf 0x1da1b435865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5d64234)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xecdd2254)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce1dc33863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe0dba372)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc658523e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2844e89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfbdf025c)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xca18c22825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdc5b124a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c436851) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7506a)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf45e1258)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8d3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xcdd94242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4d897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1308b0)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xe619431823) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd8daa248)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xb9d6c236)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x4f01e)) (.fork (leaf 0x1422644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xf05d9256)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf21a433865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x13625c49883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe3dc024e)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc9d8c240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfedf625e)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 18 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1348b8))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be35c4f897)) (.fork (leaf 0x16629451883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744680d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdedb624c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3a472865)) (.fork (leaf 0xea1cc32855) (leaf 0x13c848))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc2d7e23c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11620c05803)) (.fork (leaf 0x17627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf85e925a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61bc35863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xb1d5c2b6)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1298a2)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f43d83d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd1d9c244)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde19c17827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x103e00260)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021842e851) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c64869)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd45a1246)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4d62234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e27c4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ce1a433827) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17a2d4568a5)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe05b9370)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d432835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11f80e)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfb5ef25c)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea19431845) (leaf 0x10c611266))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x15626c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdbdb024a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x116a2b)) (.fork (leaf 0xde19c2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xbdd742e6)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x6a054)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12c8a8)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a432849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x121892)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c69893)) (.fork (leaf 0xd619431823) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3946686d)) (.fork (leaf 0x15226444809) (leaf 0x141852))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd7da8248)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb8d6a236)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x87)) (.fork (leaf 0x1722644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x17e2ec5b8b3)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625449883) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe35bf24e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x120810)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12f8ae)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ca1b432825) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1101a1) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12681c)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e80c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf75e725a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61b435863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb0d5a2b2)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc838e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd0d9a244)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1941a825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1035ff260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xd619c32863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x20230440841)) (.fork (leaf 0x1822844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1161e9)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac2682d) (leaf 0x139842))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb6d66234)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeddd4254)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1c23646b899)) (.fork (leaf 0x1ce19c31827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622bc568ab)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12789e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3a4738e3)) (.fork (leaf 0xea1942a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc758723e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfc5f13e0)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1a432825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227448821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdcdb224a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce39471863)) (.fork (leaf 0x1021c428831) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbfd782ee)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2102202402803004)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc6d8d3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xced96242)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1025fd260)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3746a855)) (.fork (leaf 0xd619c31823) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c48821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e23bc738af)) (.fork (leaf 0x13623445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbbd702de)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x5702e)) (.fork (leaf 0x1b22844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x108153) (leaf 0xf15db256)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xd219c32829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394668c5)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c71867)) (.fork (leaf 0x106a0b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xcad8e240)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1541a815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xff5f725e)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x390360680ca18822024) (leaf 0x110619268))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x14227c4e89b)) (.fork (leaf 0x16629c51883) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44680d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea39462865)) (.fork (leaf 0x1ea1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc357f2fc)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb2d5e2ba)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ae2644b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe9dcc252)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd259d338)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x131832)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x266444285b30bbd1246207847e86570cbc195825488ef10ec22180b308ba0962233c99f031e127416f4465907208b441f446384c21b84325864688ab255449b44539342060c137445184460ab2226c84114c220fa225c1f1133d11264bd894d1236262a223c99901320acc082442f916a22dc12b441b92ca26b2205c5e31331102644b889b1371100e4248402880f21f443a89b8880b08dc41584039096096a200c5e713310f964cf86b3149a1ab21edc13b027a096211bc9a7104e08dc41543d1872a0e4c12a439787320e5c12a43cf87f60ffc43643c986ea0dec12c43c59c623902171c2e319350ec61718c98875f0b8c64b43a385c632521cfc2e319250a461488bb0873b0a445d7439b85222eb21c8c29117550e3e1488ba885270a4c5d1435385262e821a8c293173d0d2e1498b9c86930a4c5cd429b85362e121a3c29b17050d0e14d8b8086830a6c5bf432985362df2193c00b16e90c961708b1c86470b8458d432185c22c6218fc2e1162d0c760ca8afa85af0b5c575431b85ae2ba216ec2dd15b90b9616e8ada854b2b3417282a5157d0c661728aba862f264c3cd4313932a0c4a053c995014d01364c8804c8607259449a42f3933e1294178c65d0d610bbe30d861d13710bb63c888f70f790bae098899a85d332b43d38cae85c7323c0008c9085bf07b44cf42d583a61a6a163c9a306ae01ac1af42a9933a1a645178696853f2bcc57a809d8aea02744d3429b96f209845bd4293972e2e640c8c669133e06444d041c3970e27d45c441b797662ed40db81c3133a1a044cf4291974a09945d3411d96ca2d8c59b89ed1671044e5a68113169d002e0058b5f169a2d3c0cb800b058a0b845af811d161a2c74597800b05c206545af811d16c22d145a38b3716722cac58d82e91615065e59089eb164504765a78b4d1606278c582400b85d604741708b1f058a2c4416f8b0105ae2bc40cb829305360a7c1548291001638fc71e8a808017002c547429185222a72154c2c7154d0a7e1548ab485370a7c562429385262b520cbc2d515c5047617082c5032a0b5c16e8b33166a2c845918b1d161a2c3c5818b0515fa2bac56e811d054a0a6c55e8abf15722ab40cb8aaa823b2b345638ac9023a0b8a175c2e1058a06545a48b4b166e2ce41738b2f163a2c3c174cafb15e6277457a42e796722cdc59089e716450b961728aa904ba2aaa172c29b15590b8e2f8899a85c32c4c1318b14858b065416f8afe832b0b8417182c5054a0a6c5678ad115922af455f8ab9155a065455542e385ba2b7a170c2d715d90b7e16f82dd05aa2b8216fc2d715dd0b7656b800315b10b5e572825f15cd0b5614982c515a50a4e14f829315850a7e154829f15650aa616382a915490b1e16382d51c7a38ec53f42d580162a32163c29115350b1614982a515810a4e14f829315610a7e154829f15450aa615482c51c7638e453e42c580162a2a154c29115310a96149829b155d0a4e14f829315410a7e14f82a51c7238dc53d42a580162a2214fc291152d0a6e1498a9f05360a7c71a8e3314ed0a7e0058a8485370a44549429385260a6c71b8e3514f10a6e0058a8685272a54148c9951521002e4c88a8280130024516800a84f70024515800a84d70024514800a84d30024513800a84cf0024510800a800f0024507800a800b00144e4800684cb00144e3800684c700144e28006800700144e18006800300044e0800284c300044df800284bf00044de800284bb00044dd800284b7265c4c989b484b326544c889b284af264c4cb89b084ab26444ca89ae848725dc0054241924e002a11fc7bb000d08f63dc800684771edc00342378f66001a116c7ad000d08863d58006843f19c4003421d8cda001a10cc6450005082e32180028403190400141fd8c7e000a0f7c63b000507ae2cf800683d3167400341e78b36001a0f2c599000d073e2c98006839b157400141cb8aae000a0d2c5550005068e2a7800683431534003419f8a52000a0cec5270005066e29280028333148400141978a3e000a0cac51d0005064e003851b0009061e0038519000905f60038517000905ee0038515000905de00385130009058600385110009055e001850b0001054e0018509000105260018507000104ae0018505000104a600485010015049e27e8008824713ec004412189f2002208fc4af001104662058008822f10240044115880e0022088c3290009043e193800481ff0c9400240fd8646001207dc31f000903de18e800481db0c6c00240e986320012072c317000902fe1748000817b0b8c00040bb85be002205cc1a5000902de0d18004816b068400240b3833e0012058c19d000902be0cd8004815b066400240a9832a001204fc0bf0009022605e8004810f02ec002408581720012041c0b70009020605a800480fb02cc002407b8162001203cc0af000901de056800480eb020c000407381020002038c07d000901be03d800480db01e4002406b80ee0012034c0750009019e039800480a301c4002402d80de0012015c06b000900a60168000804f00ac000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8764cf83e5043a1ae412d45fb80de09622fcc9ab143e11fa2edc5db15950c861908b56804f009c70345f7804e38122f9c32116b10a7e14f8af68b9b173458341ed8fce268a070c0e1045607b22f5c24b13ee093a2f3c793105d17960b980b904990e56680837d1a0507b612f839503d917266a8884d1aa514ae051889d13351296442813110d21f0412b436d867e0cec434435b8d92086c12d800504b10c9e63a829118e50c8e6248c2d18490c761ad89a285cf220443d89a3065a0d5a170c4a513490b464d1835f139a0d6a162c301134d07d60fa899e853725544ac89a7060210ea149c301099e10ea084c99902122734082429185a226820e1c1790a9906561de884d134d044e1b689a4821b097429540e39a020e34681400b83861794148829305ae2e5414d8323063a002c0ca82c505c22dd45b18b7716420b9c0868b2316422d945b18af315ea038c2e48998821b2bec587811316462c845b28b6316062c1408685eb1335044e58e8b0b16362cc45a2811316b50c7618e8b2b064e04745a04323864e04741918b4516ba002c5bb45e5836e2efa0e1cbd317a217945e081c31785179616b8b9106a60e741a3c1b717790b5e1a385e506422d7416b8323168d17965b9832116ae2d345a78b7116ca27bc5b1432185ae2d0c5a082e705bb0a9459342d7854a0c7459642a5864217942f382d705ba176c15245e7853e2be22f2c5cd1611176e4d285e50bb6266c5648547158d17964cf8ac900ca2b1a2edcac700c62b22003cc81000e320a2ecccbb000a32f22ebccc9067e332a2eacd83113e360225fcde10916378a013c0271c0612fc7004027804e26b22e9ce2104f6388a192ce29001238aa191c31d16620c942e682c516190c7619185d3053e0c722e9c5cd16150a7e579829f1332026c57a45d184ea092c04b8093134e21fc4cc45cf881e11da147cc39051e30ea2e6cb03014a2c122e5cb6316ca07c6317862904b507b6048808a8153267c0f680a903e116ee13182588b47268c44289a30a721efc3f245a1935a164a2cfc5350d35167632e86ae88d3371c2348dc88b37269c416421d933e14a410e86ac8b3326b449a426f84de26822cbc69513391656306825a891b08941138254821f268c1af82c7088610ec087848c8b27253c454893e891b02cc12c4483890612344db45918bca26622c7c9df049916364ce81af0b1726740b781fb03bd161e139816f049d16161ed82590082042a264c4c904ee092a2c0c489082a10ea22ec45d08be09622bec0cd019e09522bcc9a506da0dc44ea88a5133515de3f587f304b515d64d3879310f6253c2ad433f93560cfc4d2455d87920d622adc827134d130e42184c3107109b6139826c8ab309d412c4557813204022aacdc711f637222a8c85710b2096a2a7c86f148a21c22a6c24913b20932245c48b1355152e0b884ca8a930cfc23f45298d52267a18bc9a3134e08dc4138305062d018e03189a48a4f18c431989b88a4b15a42ef44f1933e269427e84a309f20d9c0f680e9006b02a412c40318f7e095a011c9ab0062008c01a84f309ea22744d18999110a169c43641318f7e21a2014c5ad10d1009e7008e0309e2255c4d34023804a008c0338027026a266c09889e10051009e01a89a3006226644d58027114a139a287c6b1146a1aba013c02700ce008c012850f1341148e42a885104b5139e44284e686d70dac4d244dd91421372290cbef1809147e61c8279187514764b287a50a37210c51d883c826b04d44cd4519905e269a28bc1cb03de095a28ac99d0d6a19ec3248696889711bc4db41f7933e07dc4fd844a826f266c16981368a271a0c326864689bb1dbc26e42f389460bca288cdf104d237ca287c99b059a04da261c1e5098514366e38dc9120e242412d450b8e8e0b2c27045099336141e16c81368a0b04dc4cd450384b61e3c4174501913a1132053c99b13c204c2035c93914b624fa014c0a5004e01ac00d80170052008c008800d014d0296052858f133513ee6928d38895f36341338d8e8157383427d40a78156029a254c99b05a604c2055c4af01560c56254831489fb2694251836a84d709ac70b44fb84d63852273c4f309ea169c43644638cf6198c23144dd92fe263a10fc605146a181a092c99d0d2a087c34940279356009c01a89a30062139a01bc5a30abd00ce4d284a306d9009e01389ad09de26aa013c0690066009c0188999004600dc4cd80a5024a00d400184dd134a0fec1ff89a3110a267427e825d130a21c443687bf0b5a173412b867b09f6140226ec0690066009c01880251332008c01b899b014a04944ce80351346000c12e89a507f60ffc4d584f9110a12544c2886d10e216b43df8257134219ec27085dd09f61372280c965089a11940f4825a89ff16cc4c1886c89fb13e44d544fb933a1ad4324869a89f3267c251844a89ef1adc35d89b888c3371c2308dc889e338042688e0284d738441358e1289cf266427984f5110a169c451886c89cb1bc4377825689c716b42ef41f783ee267a257c36f095e0c4e3d3831289c31d4c22844dd92ca113423281eb04b5136e4ce8693149e1a42265c43f142a1102261c23f04b512e60c7849d03f112564cc8747092912ce48e8490880b10144d344af934a0dbc50b836a86df0dbc4d240a5814a2682256c2d3055912ae3c487e4892b)) (q (ReplayFast.packedGroup 6 0x34b46a046699a0e3472003c00719e1199e66e8cf0873f337467b4327864e0e7a332cc3f18a5198661f8c588a231444614465f982630a232dcc13185d0e3e1c78c04836f06dc5f04637978e2f822ecc1b717b5175e5e38bda86970d2c3378d5686970c6c3368d4286370c6c3358d2e86370ba43348d1e85d30ba42ec8d0885d3001c2eb8cf2800f0ba418d834b000e3292174c2e919bd0c6e2ed831b0cce31aa2edc5d30cca31522e9c5130cc23102289c5110cbe30aa288c5110cb63052288c38f0bb6301a1c7c349071e2fc21a4c1b706922f720dbc329036e2f22017c00f001a097402e832b005d12ce25989aa86b71b0c10b835a806f159c12f86e30b1200da26fc26111661bbc28944bf914e21721a9c9890c6d0c2e26f830a854b0a941a942e5854a2d4c17285d316d50ca615283290a222d52013c4bf004d19ce25f86728ce319c433946af9b8a3752356cdc31ba91aae6e28dd28d53370c6e946a79b4636d2350cda31b651a6e6b883b08d3335346b146979a9e358234acd4d1ac11a4e6928d3a8d2333f4689468f99fe3452346c39b19d10b8e62f82e28d1731841714681986a312a33ccc37189919de6068c1e8017002c5fe439d80162fea1a9cb5306510a961a982a516510d4e5928b3e864b386419243479c323872065c0cb17c90c660658be28017032c0058be685af0c645e540cb8cee0d1c1ce835301960b5c5c9467786322f3a33ac31917990c9670d832484d7383c13540279bfe009a339cdfd004d17de6fd85f6897f377c25f46719bba12fa2e6cddb0b9917566ec85cc876335fc1d843af9afa0eba257cd7b095e17546c344af895e364a337cd3f0cdb34ac335cd1b0cd334142ecccef0baf0ba466d439b99560e6a1c8cca907210d466538350873f328c1a542e9800e0e7c2eb8ca105d232c22ebc5d9197d0e7e2eb8ccc85c731c4171434198de0d0218fcc6d063d0c9e634831a800f199c1cf800718ce0c9c63b4007800e3212333cc510ccb30f4330cc270cbf304432dcc030bb72fb41c7cbd9069306dc5e2432996d20b920dbc5d3036e0e3c1a48b8b16ce0ca20dbc1b7176d174e5a88511964a2cea14fcab9053d0f1655b829e864b0f1419285d31c4d0c961928e2e878b0f1428885d31c4914461928e2c897f14446f784bf1bcd14462888df68b9b17346f684bf1bc917362888df487630ec42ea8d8a876312bc6cb43af875e17546c443af895e36521d1c3a30baa36121d1c4af1b210e6e1cd83a305d232e21d1c5d9198d0e6e2eb8cd487230e441cd82e9196d0e6e2ec8cc48723175c669435186a20e441748cb48723176466143518bae33421a5c34b06a20ba465943518bb233021a5c5d7199d0b8e171834b064e31fa1a5c00719190d061d88341064e31f21a0c00719150c7e1d7831f064e31ea18fc00719110c6e1d1831b064e31e218dc007190d0c6618c839b01962e3c1a84319836e2eea172c2e507220d2c1a08b8c85cb06dc5dc429f863e173414f831b05ca0c642ed453b8a76011c4cc45e39bd20b846f5459f9aee35d42cf8d7507c635da2cfc881134d0ffe452899b07fe26921acc067134604f4037814b13320d6444085e282c709840de818902c51596158817504990fae1f089a707d620aa2afc25f0aca157a2cec99f0d6a1672162c95112b2255416284428b27267435c859e8117097c06180a301150a6e4a8829a8b1f09cc0b7858f0b0d152e22f854a8a4b164c4d6426d9342060c136418b84c206ec0c5816289bb26642d585248013002426e44e18e8e138232cc32d1349195e159845085db001417645e19332178451b840083bb21a4521887083b726740ed89f103b9029e053813488c722dc23140c184c6030232ac6ad133d194e34d899c87570eac4d3465180021e1a134c2691255041608289988bbf177c4cc45dd8bba2662325c5e11331192641689a68c8f20a44d346459056269a2a9c0030aa5190e3f489a2881b09840b143a98752269a1d6c3ad134d0ece1d989a684cf099c206464184ca19e2080c1011331040e0818998820f041c4cc435786ae268a31fc25d005d07ce0f9899e86ab0d544d141a784ca069a258c269096107860f0899c8c7b076c4ce407f800601fa0ebc1d7133918ee0ee899c83bf077c4ce447f88fe26aa1b4c36913490d7e1af89a286bb0d744d1463986b2268a319c697133918c6348899c8c471a644ce46218fc6268a30ec6931339186e3f289a28c2f09ec4c5437186e226921b3c3671349185649c89ac8c2300244c74607926a26b2302c93f135917ce49d89ac8a7f24dc4d6412f825e266a096c12d13350d0e302899a8643097c2af42dd8c0e266a024c99d0d76244c34b40478092011c4d1853f1339032e1a180cb16da2dbc5b28b63023a0c840658b6d023a2d8c5b28b6f0c26266c5a78b53167a0b7459080df16450c864cc814313362d345a98b3d05ba065e59085c31645032e2f98321169e2d340cb8321169a18442f980cb05ba2cfc592831f0b9a0a7c18d82e50bb60c6455b89cf157118461908b4d0be6266459c8b3d01960b720cbcb37167a065c16e40cb9642032c59145239aa2148c6a941d983b22672307c339067a095206bc0db01ae0952304c99f037a062416f460390ce298c436460197d21af45f545ff882e095225cc07100a212e2099c13313350bc64cf86b505e1) (q (ReplayFast.packedGroup 6 0x4b44f2812e902b029441c4813865a269201ac1df037e00d21d6c9a70766276c1d6481185fe0962407c06109f920363608868901723c452688ea8ff7267c3fd84f9934a267c02c84a306d601c427c409d80ae029a04dc09b013920264ce848f008a07622aec9a3065a1572403c00304b520164d18301021d0c563d2865086270c54189480380c2266a400c2bb048d1ffe2d987fd910a21a23fdc06109e11fe64d180410fef0f843f341f3808e136a034c069005607ca3fac257085e1e943df86508fe70b6416f47eb934a044c1b8857913aa180c2df899a892b266429c84948c8722a44b2894084770bac03c812c8343190c0d0823b04b51c3e2dc870e8fd326b44b285f28cab040404081028437267c3ad8654842f2fa45f58217043609622cac60b0b291f9e4d18301090e0d5a057c1d9015e18f2058c2470162092a0c0c9a305f60d7a09fc13f028226da0b2c165030210323f2c11104b11db63b0870880cb01944d2469b810e020412245e3933a05d401e81b303b1176608e83290f022d321aec9a306aa286c1ae438f8b3e2f544cc876d167217644cf852100a60e3a1f3c3e70d350e8e2f183e7074512be1f384ae8ceb167c33a432788b20c9a1a8c45906a10e4622c83908d1b116434643198b3e0c6216bc59f05ad06de14f859f036d032e2cf80ca86370a7c22c859f06363502003c29f0b3e116400345118b3e0a7c28845138b3e0a7c28942e9853e167c22c82e91a391f8e14f859f0bb1176e2cf829f0bb5174e14f859f0ba6314a33bc59f053e0e3a1a4c59f053e0d22194c59f053e0ca208ec59f053e0472338c00b0ced0f161e28670804f0f140134673878a19ca2e6c3c50b9917561e285d48d4f178c35346a18bc61a821d7c3e7075d0ec61f38d73076116be2f18d9e8b57178c6d043078b5616bc12b4305860a0c1c4d3418d831a10323f0c2cd0cad1f7e2dc88668fa3096422e82ff087906fe0ec806903bd06ee0dd81bf04a91ef64d382570f12156a298c52f0a62267424487bc8f8b280c23f47b58a3e311a398c99d0b2614d435c87b48e5f1cc4397825a84cf1e8413389b68f87267415b87bd836a07623ddc107139604123dcc64714ba19123dbc99d0ca61ed652485968dcb267402282bb0dc91ece01d81008ef721fc3bd47b1934e026426783a88f5f2d943098b628f5b13cc27a886c8f570a7c2cf83490a420e3c3008bd68f530adc0da82ac8f430ddc1bc89b68f3b1f043cdc87b10d11e664d5848f035e11fa3cbc09304ea093a16dc999008a0f8416d42e5899e0b9211ac6df134208d43cac2cb05591e461ca8cf50f1b335c67046af9a1634341ca8cd70ccd0e761e28dc10e9e1abc33985d504d617dc05587908017167c1ce879517aa1ca43c6800a8f2b0c6400547298ebe2f022f1c9ab1b3210646cd459f970e05e45c443c58bc626aa14fc59f053e14ec1e2459f933a167c14f876d133214f41e2459f93460f14025829e88b311644d3872887cf35dc6ba87950b3e0f9c4d1479587c626623c8ce1f06491e3616b80ca8e271c4c4d34787818e06cc3be47858b7a151408640538c022f0a01cc99d007212240ba81d88047014c011863e8f071b041ea81dc8f032d940a18b628eff16e42de82568efb017401c863e8ef715cc2ad43e38ef622541f189a28ef7224c4d34779816e09623aec9650eb91dde1c182588eeb12044db47738d6a096a32ac6b70ca91d3e6e78dd108c236dc6dd42e581321d3a108cbe904222faa152c60117ae175a08ec2a5023a0b923b8c0470a7204023b6c3c5008e0a7a3b5cd0b0ed3338467a476797d21b345f54765820a019c080475f97d2080c5f5475d8806146c22687a30b06096a3accdab1b750c264d3830513220c223abcbe90d922faa3a7c175048d15466a885511aa514660ba844083d314640f4855a8e9708a411582548e5b0284060472b97d21b0c5f54729993a0c1c64f43e79aea0f9c6bb4459993a0c1464f41e588b611620adc84303ca20e20aacb6516c605540ad82588e4b1c944cd4727841e12c2392c2d302591c8e6a48d5c8e4335746b6471f948e165a38ecdaf1b7e373a38dc19504b1116622c89b68e3319ec33f82568e2f305c61647158ace0c820d0c61b0342190a281c9a7080a100c2b885028e27100c12d878f0c910d0e4cd860b0b060d0a388c9a30a72245430d470f8b120c82386c9990ae61d342ef47018e8e1c02268c95b09a2269a385c9a3091e01141ab47098e861c0633e873e866712ec19941e1933a18f44f981e082bf1bc437e810d09c905760af815d136d1a264ce848f02ea1a240dc81d88d132674247817505ee1bfc0ec46878d121a1c12b46ff8362095237ec6850d06095a086c53302191bee26884bb0be51bb612a848d02c51bae47b88f904b5027604e89988bff1304199c4d10a7d034619980d10da5155e20a85fe85b7266415d855685930b2416d89b68dd3268c01e86d68dcf062420646e5933a124c0ba81d713fe076236dc1fb03fe096236cc09907551b5e4d1830109260d5a36ac99d008607fc31d46d38076071431f43e787ce22444d346cf916222cc12b46c18d8222041f189a68d83221c4d14305860a1e544d14449934e21ec2ad427b910609ec3a784488d7f121c196847e8d67025408246b19b5236e21d1cd9d1af20e8a337cd551acd19b66968d468cd7) (ReplayFast.packedGroup 6 0x12c1ab46ff87c2093a0dcc1b90dfd08f62c7823c8f2f1994193453b934609640208836809714ec025899c8bb30c041af424f80820d8211ec55904b2025c1274221844208f4405427d987209f461d423f82ea1762116c22d047e202a2ecc2bb0f2d0ca606f899b169e1e041a4416382da058a137c55904dd065e06f83290bb1037e5908b23032e037c4cd498f983230b441f498d8b5e33e238ec8d70e3914662448518931705d4485428387920a0c3d0498989de26aa4bcc17304910ca6194811d0f5e2d3a4bbc5570f8925d627789aa8f0b1f043c248ef899e12240ba89570aae1102476c8ed14c223ba4b9c30506020eca4b7c06700de0c7223bc25905fe11da4b6c31f1886315a228c2b108a11dee4b6860687671dec4d343ab82d610ea042c3ab010a0eca18fc5c3063d0c9e2e183268683170c1a0468b8b861a2a171c5c305c5001e2e1800685d3170c174455b934e25542ad496d94aa18124b4c5a7110a21ca4b3c4d30c0904ce4cd80c7028604ca06dc0db00b618fa4b1c9ab081e2576244847e92b714e44ce49599332223c29c85de88ab26b422a472593360184392495782ea0ac43a58091048d254e4d689830c0d25060b9845f088124fe2678246927b134c4a88246883310644d546d197d21b445f5483f8a3e310a0e7c84b039e20fa49bc89d126d1ac66e58dcd0aaa369c358461f9b8e3724484861e9277340468180e30eed24e641386ef103d24de3bf82570f8221ba311c6531466188a389c17b030e1c4a499c7410e9226e2385c6c110f61c2a498c6b70d7610223b6c9830dbe1db2084c081021124be139824c925b093412482bd0136177a495c0b308851cb6049872c806726941e4803290a7260c429427184ee09c44db492984ca0f22493c0a11149157e2bf855e924b26941b889d50225248e37086e304ad247668085771a0524664d284a700c20d9a417c3e9105d18ae04185e504b1119e4cf82cb0382119a312c6250c5614322e1cc65057a318a065c5c30196245c5ef40cb81962fda48bcbe917d62f5c5038bd48c3f371c4038dc88c33186430f825a8177091c05d8248839b073410082569217026415d8247120f2824122490387aa2032480c9a3090e0bdc1ab477d83721df247ec9a500c20fec1b348fb84b2156404b87f18102021c03b80c08fcb2f0c31b899d17e62fd43af8bd50bad1e564d388810c8919463c4865080cb17246ac406380ca018c4cd471193461e2c3884753913a219a2c6c99d05621632353cc39051230ea350c4f3135519e633c8c31184916ae43d887289a3192c0f385de886307043ca418b82da062a162cd011a060e543f889a285372554268829b058a02cc21883a901121f921d8c3b10b550d461d886a0863f0c7c1a8431986322fda2e1c0cb17f116ae2d586a6895f16ac6d8439b895e35546b54391872211641cd8cea8b830e4467345af87223392257c4af0b5d0ebe6b783ae85ab14ec16a45a981be16a44cd42c181be170c4cd42bd857a26741608753133113e606f85c1133513c627c84f0904f296c413456b8ad61c3a410c82113551b664d384cf0db11fa626b87e88f0b19fc3c2477d818a1df247bc9ad129e22a449b46bf8d7e26aa369c3370da5201e23988068f731ee44d347c58f8a26aa31bc6750c6d23d643f85a710d91ace359899891e717cc478c4f5135523a64cd80a1026523960c8826f059a2682471c9650c0904d64cd813513d204ba444c99b05a6222246fc9830ffd107e4aa85f2883b107420f825491b71b7c29f48d79ada0eba466c05f0c7d232e15a82af136d037606e80c701be230c4cc48c98a7214ec1ab48c791ee1e8c47548c58566092a461c87f10d922e606a80d904a922ce3c987109163266c09989d302690f9e1f386a0915f0e1c1c589b68a8f0d2433b85210ebe2f521e1c3c30b92269a032c0650a8e267a456c89d10d9229e43f886c914b266c09989d50a0901de03b807b049504264cc80930211228e6ac88a18b5e35a4257489f865a217c1b6421397d2084c5f54899828e184c4cd44a9933601842544087810a027c12540818102021c12545919332102c51785908ee71ae43b9472d803e007400b85590e590f0e6a883c31aa5225600f801d16ca2d8c0aa814713321ebc4cd47218e420eba1c5cd010716340a1c3cd031a020e1c4d2438b87162692337c66f0745224e3ff80318f8200c2448cda71b552226030812e9053267c0e08828910f050c31489988f771eec4cc487d933a14e43a9861c90eb03fc12c4083848e020c126486b985a310a432c4cf013209422ecc9991672176238ec5d50b561c723fecdcf0ba916d62da87fc90bf21ec4d1403f807e07fe0ff81e290bb21c452088668ef725543bd472d87b61cb22acc2730ab1215e4cc80c7088d21060e4800d066e00ec42045cf899e0bfc2e748538b7e213a3bac4850ee9214643d879d0262095a427c89d0c05211611184c8843f087c4cd452592ca1492421c3ff0c05210612a857d0c7d20ee4cc88850a72192a225cdc71b9211a4225472f98721cbc61d463993460c745088638906f268c243855c9063030c0628254900f11c412c8907100d20be1ee89b6905b1b04436482b8b5636ba404c99d03622022414c4a305bd209e09888690f821392412c0990ae9208625186be903f171c2e28256875b269c17f83ac902f)))) (q (q (ReplayFast.packedGroup 6 0x2254235814c94af16bc52b4a7982960962536c19714d929de043825894e326b44c189ba85c30b844d5432993322ce41944a6f9a1e1a4a536c637145529ae49d826312391f0e4ce848902ea1f0a263c9a519da0e54263432580060a22135c26b064911263c4844894d322dc45a881e829b05345b24a6786820e42532cd59075d28fe2e08cf8847328fc48e408b8472022a206c1b1081915de1328576941715bc5054a6196ca149c5b14a5f8aee188252ecced134a338c1478cf519ae0e544f54a5b89f222b252cc11d0bad295e67c8a539a1e2652524cd3d0cd528a62608099049505765b2815d16c5276e66b828e93b315a444949d580ae01fa289cd4b1ab90a3e1cf89dd19da199a141cc0f0a261e5c4e381ac85030a0c14087a0850b30e461d828f0509255e5148be89083004c00689568ca31efc328418b882208a40c5468b8022003c42043918d160e42171c2e307211a36345868c868f0b8c346426b84d60d1a349c9d50d2526fe4ea8d36932b275469a43198632276a065c0cb13b50d0662e8340931f2fd44ec47bd8f7a26622fbca550bed1b4e36989a6908726544d14803934a0ffc44e880306d51db62df876c8ccb0fec42145cf803e006c2e7402f818a00ba146c28d13310b560bc82d4839b29244d0409f813e26fa0d9c98f134106760ce81cc807b06cc01e43278cca0c9a38ecd490e3902764cd813d01391c4e046808a83e326642ee871303e1170e2e18dc8949f015c0a582ea949b357469e8d488ba70f6c1754335814604b206dc33501b506b62e9832681b706b406d4a1b91320f22235c46d08d609624e8ca1b1b8d23fe47f8dc89133266c44c89d092d70ba4699407380e60922308c96b0c21292e62186608e43352c3904a49984a263a523cd3d1a89291611d83c8948716b42d88256948326941e48259061a0dba505c84b0c9127b6290865a939705f44f646658a22147c332463b83be272c31d47e58fca27624eecd0d13b91dae3b58a0a8c332d940a58b6282ab2d945b1861902a927ce1e482d08dcf110c4f9843c807b036401e414f83521b9a0a6cb63029a053a51fc265127528c651883268b77371c6e4850d08e611c42dd4a3d8b96001a51dc2d9025920fe41f89a0947311c42214a37895e36fa519c04b0bbd28c63f68664945f33644d189a519da0e544fa48079212201a263ccf513d51146166845088b7131c22d843c9387267402289c2945b316c1a04a1184e2284243ac07110e928ae5f989d883030dd40c04a2986b62faa4f5cd0b13b918661328618901b27ac4068356944f175c29043cd87fe0f342a74a2190f6077250fcd311a891f8606387e090b3216430f4a1b8f2637224f8c24913e2092a50bc5211831159611185648fdb148432f42c59a02340c16287ed137128566718cf49423026c2f54a0f9a8a28366858a0b93ba34c21c1cd010706340a357c6af13b91b0e5f48beb042e098c36145e3933a0ac42f14a099a8a228a18fcc57063d281e03d82509403148460c8c2c829f053c4db49ff8446131c13b856493fb1dac4ee45db8bb60c9a3c9c47108e60962369c793129e07a202dc05b018a1b4a4fdc583089900be01d802e8cd302c42c24007800e0ba433489f9872a335a4fac6670cd127be3c4831493db058420185830a0127ae4d183d706ad205e40b899a91b726b44aa88da8ec70f6c053427f987209fc61d46118ec618424f4c64d09b5279e050825893cb088c4d049e38f46146a4f0c99d0d6a193c32949af97aa26bc4cf476b99da26944d18cd9072a1daa4efc87f0bbd26be3f189ae8397072c12b49cf8b1220e24d7c52100a6037a357cced134a338c67a86ae8d871b0c364825a8f7b1ef414689a2851330e41448c3a881b05a4206497184c6096a4b7c17506951ef62f0804b0d630a344e7840a8bef1b8437187bc8b8723fc48289b88b3f2d8c44a896f04b1151e6db8dbb0d6102ae2fb80aa88b3169c44e886e8747227447a434b89a6253c21d40df935e037c2a3429f9a32037c4d785c30746116414f859f0696359a1cec97107390e3e06f89af071d1eae4d780df0f5519a668c86688d27346434944fb9a3213ea0dbc0df036d0c6e68c80df135e170c18d400781be26bc003451181be26bc288451381be26bc28947e381be1f8a2edc0df135e176a2e9c0df135e174a33bc0df135e19da1a4c0df0691047606f811c8a4326bc2904671935e19c2005c9af00163034610426b92e209aa055c9710155277668c8d2093b726bc60549d9935e30224eacd191a45274e26984bd0a7d23e632e88f911d900f601e802e93a3028409749cf87c60d5a4e6c16b0819036e01e80da939305d425e843a82ff05fc20642e9935e346406f8ced05d1271e28f8c22938b00143b9493d927a253c04c89a6850b0a144db46618cc20c7a1aaca1906a9270e24981d8938305b449f49bf822202e412c4089811201bc43a49b3937626ca4dec9a309260d524ddc9ad083d26d60ba893e936717cc269824702e925c670489711c150c8e6198322901f203c4d249b18d0e1d8439f4333897626b4269833314ea17ca146c40b1462100213fc27f13410a26146828904b11b9e0b586e6935f2ffc1178c008f6b26846128c310f6910fe22189f7087d26a62ac85ea932f01b412c499580860dec31c49938086157238ecd5d0e3926464158dbe906f) (q (ReplayFast.packedGroup 6 0x184169866505d504be4d6896512a500e64ce82bb0071049e3fb89a280bf017c4c3889f00be0cec19e85bf0b66266c4cc8061025e268421a82d907fe049c2ab412f80be0cec2df843507fe16cc4cc83f51341049e2958816824b0c3c1b4405f89de017c4c3837280bf13bc4d6898700be128c3508163133601840d182d3024a106420a840f082e288c09389a1133626b4418841f124e25944d182d107921664302817304e608bc1c1412793321d1c43f80ef0c120d9c4078127133221fc4d6879d0ba6209c0ab8158824f268c4d0837b0ab20ddc4d6899b05a6018425183a512ca16242cc84d3045e049c4d0817308a6071421c41278792049c18983f2824f134c4cc887f1336226405085e10f7a04bc46488230102049c1f641258946261c27786a10346117c4cc89ad02c6266c030887f01de04944d1848709461f120e2c0a3038a02b222fc4a3130e13bc3508163133601840d182d3083e268c24387c4883f26b44b2899b0f3a21ec332882706ce205c29f81590f4e029420f8320824b266443f8747092a1a0c29c883b0ade04943e242e782e6117c21e41a382c6266c27789ad130e017c27c85b30b8a171c4cc81a30832288c4d082d9124e05644b2822f09ca18143d284d30ca203444f989a28347068c24384a30f89068e2e385c509de26b44c389a3085e056427287a50ca1058e4c386a114f60e8c02f89990b7e227443689a3090e0b441bd837505ce00ec4d0855902c610542ab848d011a0acc2f541638d42261c53d89a3090e128c3e241258916121c24481250b2e068c12d878f02c520660188968900315a44ac47f181a206f23bbc7610e011dc60b980ad08711d8e0ba880082b326b421781588d071a0c2e94749900e10fa393c60907b50e361c687768ddb21ec01881dc8d3b24ac21d46098c12203a056c0b7015a07e230bc36b0c1303a41b34457861e115a2e9c99913b212522d5c0a5107916463d383668b1326b44b286048a9f13ec34a45358ad21642140c37506f60a021c2c559070a09c228dc1af0db607e205fc749017d14263b386d104b50e0e269854c85030a1c14040e393d629741c180e305121e5a26ec2d90c1110d619f832d10be153a215c6b90c65109e49986528843268c44788b31345058e0b184fc883f206c41e440b8806278c12d43f98f42120c1af405f89de017c19d833f065a268c18283f9135a260c3cd85c50b8e21ec20c89650ba624e42cc43f989de017c19f833b065a268c4d6898310f6153c3ff81dd13320ffc4d083f59336018416c80f5102e028c30743cd935a1b7c4c1845486e726b436f827792aa14fa0dec5590fe209620d0c99b113229e20b1c9a3024a297a0acc9650b3103d61128162817b15640ac827080bf13bc4d683050946268405e805f13321d1c07a82fd0602068420c84270856236c4b28599045e06f407a805f133213cc1d141bd9336018416c81bd0b6621fc46180ef10060dec2ac82490136177c324840b0a6a24a420141bd93360b64030841705ee0fec06b81bd025a028c2ab863f068a203a0d0c0bd0382208208ac20904b103d627789831359017e05e89a109de26b4251896501ea107c17e8a1305ee068420c8417084e108421586050b3208bc068854d04ea15641e480590e4e017c4cd805b10620f6c08a82548343128c05e8a130f890456051850880bf128c117854d0ab20164068827507922a044b2851b1032017c0468247057e041411780d104ea0f2413b836b07ea0fe4090405f838a095402f8a5b004504162df88ac818b09cc06240f5930626b2062c2750a7502fe4468372817b13bc4d689a3130e02f420c89650b321bbc37880f5017a13bc4c38417083226b44b28599045e181426988db017e268c4d084a301a2041427789ad017a10644c389650b321bc437780c5134504164cd806110620f343b140f5933213cc44940c58b7e227406240bd930e268c27789ad017a26643a3888f0a7213744b284f311261bbc45b859881e71dc434e859681df0ffc1fd84fe818b00c42d540bd9346268427789ad060a128c2c4899b00c20b644b2887b018a266c16c806109460fec40b80bd06ce02940de87a70ee220f442581a0818b23fc1e68817017a0d9c40780a5014607143d381150ee211fc41e843510961bb4062863f014e03d407980ef02090f3643d8987135a19941e685c70b8a1efc21784e50b31107e4d686df083d16264c389a309e629ea292c8a1141e35621f7c1af12c50e964d6852486e725f44a58616824326dc13882b90495045609083a5022a0fbc18441a19336018418289a310f6162406482d3025a0dcc0528265107a20e443181a0817b02f41b34929913224a24aec1af12b929ee44e85bf0c0507160e28a7a8ee3122c23f428785160a1c12c4577854a1ca451543f19bae1752082c9a3133204143b883db0aee18821f7c3ef06160fc2072c0e501f6044a3f8c0930fe116263d383668467162441c4231846208cc3074a818f4e044a53fc7a7006521ae60b886b063d0a9631b8a2b054a263a2e9c42f06290dce4cd83730ba51d8e4cd876306e7039407d8372924f266c09d892694fb039407d836881a309cc06848ff81ca03ec492433591fe371a0dec99b038a06f412a80d7066929ee0de825481a305cc2a6405f80be034229fc5f314ea14fa235cc430681052e5b28b630296) (ReplayFast.packedGroup 6 0x283a51cc7b5145928964d58a250ba500a64428028945330c4623868c944f005c00f88fa8f2b1e5432f48fd91fa16521c7cb4f133626643c0838e9447267429787b68d1f1a3c6768cf886cf018425183668baf065c2eb42df831e0b7a50ec9ab091e11fa3f9c99f031e1fca41fc83f063d283e5ef8a2a8a6b266443f85ad0a69282e08e8197169e169c59c49678132092c5148966940b22a409740fb899e0342044c08907b603ec1d449fb8d6a0f92024c17903a60122412c09b1049277e4ef899893e70b0c16789b6926724cc4d149f19862311a4f1cbe917d61b1436589b886df018c1b748cd8da223324f0cc0f0a3e176a475c6c110d9113e20c8191089e23aa4ecc40313f6096a4ebc9830ea50bb62b4803084431e8c116822105d927361da82fb0751246640a89ac86ff268c2c7848f06fe060412c46cd934a0c4448c42df85be267a0ffc1ff13390b7e25382de8407080c366899c9113095c0188314877335441dc8d528d47018c0c886a3105101de03b80811111270e4d28ced12761a424d7c9ad0dde04ba330c419025d1446288851f0cc1265e1ba837b11f510a6214842d048d264e0ba81be925f05cc49745ed933a05d44e1445f93321d144c1856708be17b430144ab911e12aa4bec8c1115919de4d183e1008a1b5a200c9a7098a0efc1d4404b86be0f8c025431d880219da025c9a3063a012c168864a92e30f242ec4969885e2052387c5670e1d07fe29c861c8087010c0ff417f8106077a0b3c16702fd06360b6818c92bb0bfc51c472f84fe1cba248c487092118c6528863092b3007c01089a5065a0f24187849b124924a64d5833f08fe126c4d2472f8e5e2684001827d04b1246e26984bd04310436095803102191fbe4cf85430d720f92363c7ef0d8e24a23fdc7fb134906ee067803b037523363b3897102291eae29180030b29152e217812e8943152c3d54499893212844db484389de210a455c2550aae2732421c73b0b8a26b42e3842f025d20de5b281a116c5065617f8195075120b64b2883887a70f4c41644b7845e12da40ac96511c6295430347e991421a165248d5a896f12dc30344c18132091c49e84c10c090436342810c8fcb0b0439d82ac8f7b280c3f047ab84b2117446646e98c4a114a29fc2d900c207e226bc4d70a7d1006200828d0af7012c4d1433793460cdc37442e585760b920fdc99d02e207ec20f45638ac615ec1904795832e1fa2124c4cf0491037e3d580df13390d5e3ca830506ad1ac628f89a08c6b268c19688368c27208c421431986322fa406582d717862f045028bea8287266c4cc81430c6901364cc89a30a7a01321fcc32d07f10c3618689a48a7f14fc4d641a18c26068233bc6b11331073633b81cc837700440dd46dd8cee1b72295c52b1355038e07189a48eef1ef44ce45998b3226aa0fac1f5133d07163a381c4862b22ac18a43ef893a0fba26ec4dd133d10d619d84348e2716943bb46119416269a1ccc9210c2101ae03589ac81170e6404545d38ba626aa05fc91b017d03d620b80f48b230ffc2c84227844e1c4a3bec33d0ef916562ca8d508aef20542bb42a5854a1f92471c8e3135924d64d689651269006e00d801702292546010801d02291de6023810083bf11043bc81de8ab70c142ad45ed8bda0a321b8c37100a20d9a315c1750562279431549378dd6096c3d1880a8ac305d449b43138ac20c4a49bc493052524ce24382c69257121c3e243af875e35646ad85c91a5219aa494c91f04d123fe45488e291fb099429147e9935e1fda29fc9650fd229cc30342198a7e26b20e5c2190395239e4cc87650fe10be626782f90afd02460488227048d236e0c382dc919b0bfc37348c984e607ec0d3471b82ea133c48389b48b2b354c1e1871a85bb266c2ca825b0b060b72421c2b1108623ea461c7730c6522ce0d7899c8ef306fc3bc48ad933a1d1c464861c9123269c18086d8911b269419d84a311f9092604b82488aef15dc3f24731933a1d1c33e873084df09bc4d046cf8d9e26b230ac6df12a21852045c08f011517664d184870bb10e766fc84af074a22441ce486387920a0442fc09713e1208e11182b10b1d15e64d283ff0af2275c1b7481b87fe0fec42e4815945618043f247f797aa267c4ce8bc10c02289a3dec74d13c1054e0a9812b029224da18ac78b06291e663c2846304ad0c6e4d2849b06220d9a14fc31b0cde0a7c3c7c5c91a51040e4cc8041027a040a36ec1cd063d1a0e04d80990929141640a85048ca3356c450430d924a0dac02b805d04b20c3412a46438ffe0cfc2cc89a486ff268c24780170032264a138c37f04e118ee04d80b08c13180c4d145e18306146a0fac1fb03e9174e251832d0f3107d60c181f48b8712241d54599894625722c4c9510c8514ae251852a8b030b8424d84a311ce198c4cf457f82ea1602195c255065606ee0dd88cc8aef19d44cf8bd717be15da104c6bd0412267a295c05f12ba2672259c4ef11e507360cb867517be28ac0e6445f8dba0c820d6cc250359114e2e18dc6884f266c0518a3a883f18ec4ce43f5811a1d8a1f9c2ff0db50fb64cd8b4f0f021f8a1c1c49d09650c4e2bf8320842f26941b48a1d06dd08464ce867d09ee109a0f0c389096104565f48beb042e2674300899f042204520e2c99d057a05d40ec41a383c202bc4cb41639336))) (q (ReplayFast.packedGroup 6 0x1ca42a547e5899e242a3e1c99f05a620a20d2c1a500610e26018862284e309c41c48558870b28b4524427184e20e123bfc5770f691dee4a88a6a8e83175c3f6473f98461fb20f6c9a30a7222140f644418882284c21e47139342309428f8693985a11aa08ec11d1456263c48b8a588d1f22445ef898f14762f0c52c4675933a2f043008a6c8cbf148450b8bc30c0227745e041d18ce2074232dc5630aee19e43da8a38836f22440db46579a22265232acd11137d18de68886928b83170434745ff8b8233ea2d7c5af0d1d17f62d78cfa868331141a0431f988a0c7a18cc3191835162e18c8c1c80170c6400540cb8196306a2bbc0cb1839158e065800a81bf037c32d454b81be197a290c0df1831065e0cb86368a23065c33a411d823a18da1fcc3f9134507360e68510896f25a44d644ab8a9626b222fc5b708bd06560ca89a688ab19f43aa87410e7d112654289aa87df23fc4d643b3803a289a1c7c5b90ac50cbe50289ac844b12ac4d1418d844a06320c0c18113450ca61eb88ea862b08bc3f2410d82920432171c81513590a963bd89ac84672274119429b883212da128c3ef135508d64d387850892095a0d9c7bf062902be4d580af083213bc27a8814815f26ac057899f0366128c4d241b3935602bc4cf81c10d7e2692057c9a1023633640d9899b135613d405784f30582213a0e8c679145102be4d58a0303662d3408e811b19b20ca4627829b056e08d44d281b3169a04744d5811b19b20a94194829b056e011427a84ef09e6266c22a89a707c202bc32a85a7109d02be4d581b3169a047408d8cd9054a0ca414d848f056e0114501832f05c606cc08d8cd913562d3408e82a506520a6c24782b71406011405784f509de11544d381d1016a088c04c82510bfd0b8e0b781e2846b19d406582350b162f541718bdf145a15dc4c4432f89ea13bc22a89a707c20cb414d848f008a0f241b08300865313cc429899a854b26ac27981b3133626ac08d8cd909ea22d445b877f109d0a6e627867501962f04152832f05c628b438987f70596070432b41b393560e3c51281b30832174c4d241b3823633643e18a2509e613d41d9867501962f04152832f0bfa1db41c782d309de1804612898907220d040d984870a420a6c19445fd94062a621c7ca0315322f5418c84f309de13d451287c302363364151876d169e047433a8a3b065e2a74247829b071e1c4c533876d169e047433a8a3b036630921d9c11d032e282c5a78b390f0a22140988923085e1c542fe860285371db436f8419018e16cc44289a110d20a6c3e080a50e2a10ba14dc5b30dbe1ffc30187d3134a0ffc1d98a89114a0f8410c80f105352a765ea8319023a19d451d832f0fee1c4c1c883410366309251cca2d05c528a651c82e2944b28944c189ab09de2052512ca250fc22682512ca0313551f0e4ce804513561f0a4c4cc1d0f69224608e86748e4f269c1e888908e27307460c832283772684612851f13e1046e0dd811b05ae032c4d08c250b16147c3468c471862306c60e8c0f0e4e26243898a3a9313267402289ab0f851c9e27789aa8e2726b436f89a51356070433088208b1f0bf416841bb82360b5c0658c4f068e0cbc4d082a5023a2d343de89aa8237269408d832d1355046e5e1811b0cea032c005858f134a2f0438989a503762f0408d86750196002c51285d31342309439386df181e147c60d868114511c9e20c812e8e2728944d6458f9476307433c868d0f69162e61289a10016147c340432f8016307433c41bb823619d4065800b17822f0c4d281bb189e0d1c4d08679183a28ec4d581ab04460adc16582ad019a174c2ab411b823a2d341978a99134a26244d68bc1135604745a680c7032e2ce45a782b7008a2f0c54e8983091e01144d2876d0e26303c4d08c25045e147c33886810d1a311c6188c1b06322f5403084a300be046c0d7858f1522162a08dc9a707c20264085811b0e4d2a764cf805f134e0f8444e84e70fcd2a6e1ed810a9533031c4d082cd0cad0cbe5e081b5135506ee54c86750196002c197800d03762f545ef8577183a19e434687b4953304745a6805d0d1626aa318c631133922ce26984bd00d5198e02f88b280a3014412c4623910a16cc43445058c46267226fc99b07f606a220fc4ef13550fce33184de839f073c32443ab84c627421b3c36713490bae17583ff0a0906a64cd8061084d05ae4ce816b03520eac1f9841e817302e42a64a9783f60f6a54ac0fd03bd01963368064915706e445540fd81fa10ea549c4ef130e0dca548c05f134d2a3e00f80170566156404982230bd52a364cd80c7059a249a545c5830ee52a264cd80c701392a1e2cb8179091610ea542c489035e17e2432c1730ab22192541c51f0f2d1a16694866d0d0929e639d882694bf266429c84d093bb1d7c4cf493f813224fa028c05100de029a333c9dd19da199a448c9a707c222423f9c99f00c2129c3f9461592ca1852318c6310c651ece4cc809907c20acc3d945878576161a52ec9ad079a29d45384a5b885e26b252ac0990991294627a826a833f067c0cd83e484f309e44d04829933e01844144a4999da2694347869113f216ba4b7cd450d5e34c21c0c38104e119162a185528b37269c2cd8645060a25ba446c1ab095903a64d2888d06760fec03080e909f928ee4cf8bd50c02) (q (ReplayFast.packedGroup 6 0x10d64ce8487099e178c42085568827088c1c38a83119623ea1e6c51114250f2e46b83b1095e28dc1e28dcf0d5629421d6c58b0f6901561698054872f0dec37f43218b9a08c60558a5083530f9c69886a913d60f145418ab704d623f438e408f8d2a023a0c4c3c515b105ae06384ac829f1a7c0cb40f789de26aa061c37707ba0d82051c9a706020f8455f407d957619aa01fc07d135600fc44e89a5086a028c4d5807d134a017c4ce803f113a10d443840a3879a1064295403f80fa261c1b989ab00fa269402f899b133a2af42448663130e07ec03084a3082621c444f843505820ffc25e8685007e0aec0ba823114fa096454b8093140e22c2047c3e715a5022e4cd80c9018501f603e89ab1256104c557407d80fa26744d2808b135606bc24484a30a92023c27789aa811f26b42fc89d68117268403e899d134e2af44d2899b00c226ac0d7848903f6128c3be89870a92022c4cd82d900c219dc0508ac1102e1992045c0a3011626b417186df116a22dc2bd85f90c4e0ccc40f83cb02d6240c04740a3934a01f44ce89ab035e07ec4d080a31336128c16c80610a3606243078598811f0ce44d3860f1062023c3dd83db01120bfc10b80f70dcd022e4d384bb133a007c045816b072d022e4d382ff075901f656b86df00fa24ac4d5407d80fa2b5c4c189ab0382269425186a114f61afc4d1407d95ae1b7c4c189a7157a022c19989a5135624ac4d1832d090e163c4cd8061134e0c041f0869d100a0f6c04a82ab00f9022e4cd8ad70dbe260c3a189a704f626ac49589a5094601844b289a1059607041558a8d029e266c4c1825f011606a425b85c70cc9053e27984ef054e12cc0978947116e22d440f86650c061c9405284dd0cfa1c2449886a5021a12dc19087030a0a16640a7860e89bb137430787fa95b734f45664acb8d2e144c1a88aca95930f145644ad98d5609aa56bc9ab09de26b234fc729141d01f603e83a8836f1a7c5eb4137823a1ca40db407d80fa04da56acd3115992b4e3918aca8e3b1c740554027804e2b46356882b08c236da567cdab15512b363408d4507ce19e4565c6a911ae0f144c88ac984d62b1e6e786ab8baa02aa1cdcd59073512be25786aa958b12bc6e0482b90561aaa554c82b1b811a666a58d5e8d03352434c46799a92357a338c6710d01158e2b186788017002c33c4aa18ce219e21e2cdf9078919ce6fc8672815737e40554a2981360c824a0c9831359076e0ed899c90cb0064432492b8826250216fc2df133d0e062d6871484e30e04138433d9452267a011c33d0045104649589aa81bf148406f438f8dc60e3a0c6c411031904362e3810c94572a844d24521832e14822cbc6bd0b2d0eb655483ac836f06dc5154815912e2052561c4fb0d2d29b62498a6c958316fc27c8926957f0f243d0809508012af64d58aad09de26b2374cab711f9189e2e989a3091206bc2518549130e188a229c6e90c4e114a502ccd90ed118be50287968a0f141c32a41f796ca18bc5b1405580aa07da55dcab713e909e661d827918712ae6010801f12752ade0b0817712392ad60c3819312392a0e00b8019127518564d688a90c2911264d5849d081e112250cccd713b60e7c32a49bd9672175c3f68a828cef268c02283e1060219dc50c89bc890b121409f82ea9567199c698482997be20a2558c9130b2d13162628438955f1b7c4d64a99984a2a644d04aad8dbe260c2c445e18bc20962555ca170e25137e4cd80d709be0952554c1110dcd2a9e6948a52954b27ac32a4aa3867e188a550ca3f0cad2a7e6a883c11aa525a667089689533285c54c4a57942e27b2349cc170d2528c6132893a93bb225449d49698bfe27722e1c39514ad0cde4d18301066e170a438c9ab08261662036c2ab189d019e36083d510e100b6016806d014d00ae0158067014d1e464ce8255037200e236dc45d0db51e265ea899f0d1e1f8c4b4405184760142316c9a1184a147c51846258f121fd2229c6250a1a18b4229465794a61e4432b4a9d8a3e21aa54ccc2d150b147c4b648a1981e242a032c065114129b61808360898f131c4ed4941883204ba23bc94108ed102e3f7840a883f107c10c41fb933a12240fd43cb867e0ffc1e58866878f0cfc36083c710d1299e15584a88bfb33842fe403f857605d424481af007d28e64ce877304b614dc3184a338b4e213a4e4cce3073d1a1624489c880cb01943424a29894e23aa513c54b0fda22544ab42ad94060ab24f3c9a113ce09ba0dfc99d091206fa48ec91d13460e544d2493b92762692512c5070c6d284e0cb8a3b1785282e3008a590fd925e6139897890bf09d442f468f97aa1a3a502c8cd0fd9277632b850799da33d2061c99b07f60272051c99b014601841ed80c30a0d275e2df89d6932726741588992937f268c24385d90c721b0451945c384aa155c2e1499593d6292c3b4458f93460dd42c7498f85c21f124c4c1ad13e908964d18031044a095a011c1c90045116644284589257103c24d832d125525a650b80530a411b6e207843e838b1d1c4ce84890389076e36d81db04b115ee20c859883b7019c0ed453d8a7a15ea48bc4f31355065e0cb8a2b131e245c2eb490b93da25b418f88ff8a3e1cfa475c99f00c20b4c054487385ae22442888bc1169a2cdc15d888c905328ac394811c902b21dc43947f78fda) (ReplayFast.packedGroup 6 0x55e420860e828f13bc0d289ac80ff33d466b8da70d020f9c5a7899b166e266403f8d311a8a1a6446b8685004e0f0c25d8651127621c206ec0dd135a13bc4d540dd9356375c4cc84f309ea051c4d383a3181e03745a78999134a051c4d384ef09ea13cc095899d0912280c1588175037e266c4d08c250a36088c28f8bc31aca13ac276888f1a4e2cdc4b285c902ae077c62785b3104e13fc1c4892b136628a42b488350b35077e1e68c17184a30b4525851101961ed43898ced1456158c1c885c109f636dc6d38bd5133e1e5c0ef86af0eae34c42dd8aca81bb266427984f5028e269c1d1899f0c0213cc0a384eb140613d427684ef134a303c59b83cd182e144406587b50ac62f544cd8b4f134230943898c2d07220c944ff82cd0a3e266409589a7111e349c6078ced149213ec0ab829d00da25b45158489059a0a7406a80d90aae26642e48d651b6e369c59b85a90b6a037425285491136200429a84970ea2114c0a6821f15950c9659b8511181e032c1e687b50ac6305c3898391184a30b44cd89a10a3e2d3c4cf860109e613d40a389a709d613b42778d27134a2f545e086e71496170427d8999025635944478db7166e17246768a2b03be313c2d98747104e20040ac415792ca0ac42448175059a088c0ab8261116e056447189af062a134c228866506da180c4978565048e020c06a80d904e2026c2ab830d0b3620cc2c0429d9332138422888010711087e3f18d310c5a1aba0efcced0bae30946d3862d0d5e34c456585131b8e11a4342814b0f75051e4d584f309ea26640a385a7109d051e4d082230a3e375c4cc84f3110a359450184f509de36dc6d389a5181e2cdc1e68c170a22032c3da8bd5133e266c5a781470832105420b88b91a7a25943038ced14f2313c22881d1145a26745e08a490c02175c2118a3f0e0230943168ce30d5e141c12086810e460f9c46b8685132235143568d33078a1e34135817f158d052666b8ce119ea01fa0a3ca03134a051c6078b37079a305c28880cb0f6a1c4c67689a51406077c35f8cd7131a158c1c88a49184a268428f8dd709de267c69e81a50291077e27984f5181e2cdc1e68c170a22032c3da87130ac60e445248c25185a33b44cf8601169e266c4d0851f1bae359427584ed09de26945ea8475092e34f40d2896d147e1c040a48cd70602158421f8bc10296176c0038ce30d5e34cc28380819a8a090404041a59332313c2d9899b09ea19944b284f3133214e41668223110a13bc2678c4f00da19f43a388270d060a6441d895312f226d40ea81a505fe087a0a4cc0f166e0f3460b8c2d134a25b43808c0f166e0f3460b8c2d12da0c92095c149025616c42524147933a0094244807b933a0ac40ba84cf08760bfc0ef8147012e1a6c14e824500f62292192cced169e266c2798d6509d613d42768db71b4e26946078bd5166e1c2467085070d0209041f3872311ae1a144c88d450d5a34cc1e2826b015617546e78dc71b9211a40a58471121211cc3f1879514d60c944fa42419b6e369c6a88d530786172442a861f1a522b520f6c913048207b2192c797064a1372211c60113da292c3f68c2486b3371c6e4833512122414468835887570af42f243598812130a0d2c9990a7222144b2899b116e0cdc52f864b0bbe1dcc04d800512f207541ff8465034a21ba19bc5b10d4d087e54385048177371c2258423017507560168a4f04b106b62c1821e812305d426783370fce0754048417f875619da0a3c99d02ea05fa03fc07f13b5051637387968103144c342407f93d627740d6402d9336051c474402b9346266c6e38dc908d211bc23980810c3e0f243c9856f00ae00ac016835900fd02064cd82cd11d2051446580808d4f16b421742e9981e2cdc4cc89f505d22ad413286a7147921c64c4866a8e1333843844225934614e433f8224900326642d688008e1333b467a870890b3099455a85ca8efb1df411c481189ee2ac44dc47bb800e19b23c6c01b0c32001a15ac2b50f411df60be85ca8e8324bc4cb42e9981e27d455c8a8312760a24174471d94a6195c55c8a83051225b2373cbd50dce267a28dcbd5133e2cdc4ce8bc30bae146a259c69711460f9c2594709981e2cdc4cc89eb01c62ad43ca85cb112a28c2174c89505d10e76698839c8e072d945b188950c5208e226ecc0f0b76006c26e470194de28941ca878c847b13ec5378d2715722a0c11e46ff9b8e11a43cb814b0f29146e3f680530a351b0e55c8ab50d850d0623588ff06811b9e4ce8bc10c021d02355c5b313061c02352c9951a61071e5118256831b071c0c6439d8cda1a6446b85c90d2e228c1ce44b39b5612ca1cec3e707391a7e6a88d5307862162342c8d71b4e1a5c4518351004d19de6e3861f084617e613a8248886b267421a8560844b19ec11245e5925e23ea2f1c40f099e175c3f18bc1112a186424484768a372cdc4cc851b0fd9173639188d7076219ac3378d45114607666d68ac50aaa0762181c8a90605146e395854b144e061c2e544dd8fda1ac43cb44bd860225f225dc61903ee23f2259cac503b312bc564407d8d0235141f3869911ae20ac1e2826b015617546e78aa91b56228c328807d11f90096267899d091205d417c81b5056221044c981d9004a155c477874b087617940418810804f369c6d58ac50e9e1754055802714a1))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc4db81eb103a0f0442d4081935600ac4d2899b134203d427584ed122e26144cc89a3110a35942518dd719da335c627851f184a303c5a78bc1023a305c616896d19c233d459b8511019606ec06e868d145a16bc4c68701133a14e4111829d05b2018433282d506d6185c1388965010226944cd80610cca26ac4cc8917110a04c46b28dd705b233b426984cf1236269c693879d0e3a181421781cb0a6a1ee444c81eb047227ac69e8d3103190206496817300a220dc14b83490fee01dc3cb80e31a7a24ec4fa8a191a660202047c5070482023a16ac99b00c20ce430788b9084d0a7627789aa851f26ac4958626850703b41b441499b4e1a5c1f38db71596052455d85ba807b00f415889ab0ba6105c20a88b90e96223210fc9a5043b266c06c80d5133216a44d18885005626ac25184890aae13d43e2836c80e7266c45c81c1134a128c243832d05a60184392823b09fa0f241408173015a10e41a2832b13ca01ca0dfc8030c2e17ea015c02b135a13bc4d5402b805613cc4d5407b94961daa015c02b133226141d189a7099e26144cc802b0b4e01ec4d189a5113a1d4c19f83d3043a06fc6278299054e268449789ab132e17620dfc07b1346266401585a7130a22744d383d30ea60cfc6b281be843b268c21a89aa83cf0604111861283bf268c18082c7130a35946d3880513a212d456d41bf933e18044d2807b13460e546948ced19b22cdc2888c0f01960f343da8a2d131a294c06e868d0d2213ec4d38301182e2f546d389991356375c208848709de1764499804b0c6a36dc1be8289037e133c4d18301181e242c4b685d7185a2f04611857f012106fe4fe8d3115b616ec30681a58d721912015c02b1355037606585628097268c243832d05fa0dd41af402b80f6269401589a3082100ae6db899901ba13cc2d98d65054e0a8c14c89a5055613ac50184ed130e01ec4d18487065a13bc4cd8b370a22303c06583cd0f6a158c66c868d072a369c60b899f12ca012c4d38d2710fe0f3c2e48ced0d2213ec4d08d3d0d2a0f9c6128713131a294c39188d713221ab46eb81a5078a1064495826b11661ccc055802b0ff9069660783cd182e30b428f851101961ed42b18cd90d1a268c1ca8ced0d2213ec243832d169e266c6eb847f031a125c69889fd14961b9c3ca89ff0299012e4cc85b30556268c243832d1336133c21a83010cfa1d1c4d083b3125e0f242ec8639137e012c1f1809b03ce03bc12381d5138a0b520c6cdb71b4e351456686990d3e1a1206ec07b134626942088d3d034a172459b8511181e032c1e687b50ac601ec66c868d189e28b42d784f31aca280c277899b134a268c1ca8c1717aa267c06e8415082e375c45c89a108a226745e086010bae242c67085ff144a18b41cf89eb0a0e1c8c3428d45145e34ca06ec18d1a4e13bc27984f5034a2684612899b0a3e36dc69e85c91aca13ac2768c4f169e303c59b8dd701b906362798d65034a172469e8b370a22303c06583cd0f6a158c03d8cd90d1a313c51685af1342147c60b84ef1346121c27a8a03133e26941968c25185a25b467085ff144a13ac276839517aa10d418085610c0210fc5e086e70f2e0e7c4f585070e462d3c4cd8dd708fe063424b8d45029625aa0d2c1bf081e266c20b84151172267c03d89a3134e10d43008b370a22303c06583cd0f6a158c66c868d189e28b42d78d2909f613cc50184f509de305c5ea89a108a22f042eb890b12d206920dfc07b1346269420889a700f6268c59b8511181e032c1e687b5189e28b46948cd9182e267c21a860117aa15845e085d7121625a42b1868d0b5e13ec27984f509de069669e8d6513fa34c46a286991bae0636120868481bb369c28880cb079a1ed451681d1182e30b44b685c109f633b4515868107ce1c8c46b89910d5a03741e28dab04d6228c0558d450baa34c46e786ff0d5d0626031821c8293369c289866d028f235c45189911b560376356874f031101ee03d89aa80ff33843918cf511ae27ac50f84b280fb2d3c4cd8c0f19ae338467a8a190a0e0a0c0a489eb16ca2d8c1328887123901ee27984f500f626642d3884e80f713cc06e840f140613d44cc899b00fa267424489290ffe16d422889a0804b26742448a03004a01ea03ec99b09e603742078a0309ea26644d0807d091224a43ff85b508a101f65e0807f1a4e03744d2841119ae375c4cc899f181e2cdc1e68c1709e6268428f84ef135a2f542eb842300fa13d40958601169e22146b28147189e16cc3a38827100212aa0abc28f13d6052442c8282828f30946768c0f166e144406583cd0f6a305c5ea85d713da0d044b485630722170467085ff144a369c4d2862d0e120ba41ce407f981e2cdc28880cb079a1ed44cf8601182e2f542eb89ed068213cc4d0851f09de108c2b183910b8203744d2841119ae33842ff8a251bae01f41118b4f1aca103c2e48d3d028e33b403f81490a0e1c8c3428d451a66309431682e880ff133c17383a712f101f64d080dd031a269424d8a03134e133c03e815712c501f65e0899f134a037420789a11336269c0a38d3d181e2cdc1e68c170a3e2f545a785e3084634a430084611bae10446128cd719c22cdc2888c0f01960f343da8563182e27b41a08391149213ec6768a2b169e13cc6b284f509de369c5ea807f0c5a1c2400c8d3100f9) (ReplayFast.packedGroup 6 0x13bc478802509da13ac29c80c100020c4419c82f906e2044c1c180f31a7a1994038812b00fe16b402a82570a2a1eaa060c9a5133613bc6278511181e032c30c8b4f0f6a28b41698a8319da03741a3869109f6062c26784a708c222e401182550e9634f442082ad01e60abc03f8d511aa60ee41e081e5136e1dd410781e080e701cc01e8411134901fe515807e816b26b427789aa812f025c14583bf018101ce48b899900e604544d14073934a01cc01e841080e702d403989ad134e268c4c189a5133626642d9866500ed036e4d280d51172183c36640b5807a00ac4d18073135a266c4d389a5133226ac20781c111e213b4275802500ee206c1fb8665067e1efc49482c10b5a094424080310102088c4d0408183820e0c29c840f05a6269403084cf094e0ab415e82af1196079404082bd135a05e40ff8965033a082c3034081887a0394040828704921f42040c2d300c2129c0c2833d03f21c642cb4077935601dc11189a080ef00ac4cd82d3134a0184267808100ee0a5c11d4081934626644d2803d081e009429c8885005607044cd82d30316018426784a708ee122c23c86cd0c2e0d9c45c82590f4e1c940c2817305ce02940fc8305016a186c4968861105901ce27789aa8087117422b8258807b245c4788999007a0e8c015807302ea036c24989a5007a26644d38301099e10e426781750562124c0d5804311e2169c08a8753113a0cfc31583d3030101ce48b803d11e226641d1802b01b626944d5832d1342088c4d384cf00e626b44788999007a169c5e087af1b6e2cdc4b28115113a0f4c04085d905321d02079cc0f1782037c07940bb9b4e1a041f38db7048234c43918d45028d02064d283951a5233b466c8511181e032c3da8c4f145a263452980dd0d1a1a4427d89a7099e0c044d688f11356375c24384a3038217643e2837906ee13b42758417082a0a6c05d8d3113fa02044d08b4d0596018445c82ad0ee2232c1e48097080102ee2678d65135a369c56d81df012e02ea08ac5a711e2213a079c96d0d6103be54186e881b7245c47889a3007a28cc4cc40d799ae268c67689a5181e19bc6a88d5307860ef442a8115047209e414f40ad99da0c7c3b480e2812319cc2a3832080f7303c5a7807a811f0ac44464081981e047460b834901be242c4b68213050900f601e89ad09de26aa03dc11d182e30b44b6827880e713bc4d5403d807a26aa036ca81107100f601589a101ea26942518081065a266c03681af143a1054047802b00da06bc4d284a301020cb450e841513322cdc2888c0f01ba268461280cb037600f44c18175090e266c16c80610b6601cc03d809107fe229c4d3828f0602133c11783d30ee217e44b84091805626840408999166e144460780dd184a032c0dd803d00da06bc4d284a3065a287420a8073090e047a047c0db09bd01ee0ba8487035e1b544cc85b3134a260c251832d13360b6403088850cca13f430b834d0bc2071444c864b0fb21ffa039c02b035e26942518487065a266c16c80611332017c07989a701220c0426783e30ee203bc4d284a3065a266c16c806109fa185c155805080db00ac0e089a50056266459b8511181e03744d08c25019606ec040803d133a017c4d384cf060203d42518487065a266c16c8061104210543b8806d07f603a406b805109f901b601589a5133601844d082d90102121c2518999166e144460780dd184a032c0dd803d133a017c4d38301099e1dc44c384ef104234a45a78bc1023a305c3898391149213ec61687471bae0cb41ca851f1b6e33b46d38d650b6601b44d2832d13360b6403089990cca20ec50d84fc80db33644c68a5300da0ffc69e896505360f4c02589330b3e05fc1a487f700f62b32036ccd9169e047460b8c2d134a128c196899b05b201846768b37133213f430b837b079220dc02883c306921fdc0368a4b0f2e27f4096403d9bae03d44d284a3090e0cb44cd82d90a3e2d3c6db8ced1b4e303c627829d007a13cc11181c10f8a28b44ce8bc11aca106420a8391149204744c284ed09d622e460b84ad09c230b469e82af12da259451f870111c6181c269807307fe0fdc40d844b011e180c3eb87bf0b5a067401881ef03fd023e66c89fd19c2023a040c02b015a02040d789aa810302b44d58489134a00ac04089831346266c4d089990b661994079811e825b34c40a4411f81ea2694251899b05b2018415582d514ce163411d861703b503ce015805f092a269c04d82b10e3502b6056802b038226aa056c081134600ac4d089ab122e26944ce84a313321d1c29c899b05b201844c185b3110a199441d88990c460cfc41384f10d5624ac33e80f2810326844cd802b04460204158821f111902060158081038226aa040cced19ae313c4d0851f184a303c5a78bc1023a305c616896d19c233d44d28b370a22032c0dd80dd0d1a28b42d7898d0e022674111829d134600ac4cd82d91b6e369c4cc89ab1bae245c6b2898509da13ac04082c1066e16b427084ad1a7a0abc4b286070c0a02b41fb881b08961efc018819d03de07fc3e58d0313d6023a056c4d3134a00ac160899913360b6427089a3110a03d425185390446018416a80a7025a08ec1b3836b0c2e046405287fb0f4e014441c883d10160994056818312f2218444b822d048607b4486853f0136243c08f85dd03e2)) (q (ReplayFast.packedGroup 6 0x266c28f8b4f17ae34f40128db70aaa335c59b8511181e032c5e081970f6a28b4676898d134a305c616871d010203741a385af09f601fc46b83b10d5226646a280070976228c6eb802680b326946278cd7166e144405d8c0f01ba0d1c06580ad1782065c3da8a2d0b5e33b44c6899d01b6180460b80d517aa175c4508701133202d44d6802500b203042798d65134623c45198b4f00fa01cc03f8c250c5a0ba46998dd71a7a020446b83b1004a2cdc4cc83a51a521734047866b0976035c0ec40298256267448a85390b6a00a427089e904ad035606080d51341036e060899f01aa268206cc9a3122a1e2c2d140d585a6070427989a5093626644d18885015a267405d8025031e1fcc29f86bd11e228cc0958119067e1efc47881c1134a1fcc4ce849b031e14fc35e806105a6266444289150a720524478818f134a018416981c1093622142d480d501b21eb4332841d1006036c30b84b90225052627084db0f6e1c642d686651076177c30b81d50a2e135c13641199346267429c87110b6a00a427087190f6d044e0b289e6818326644d1899b113a139a02cc9a3110a267448a8539134e016436980c10c9a19ec42488c2812329cc2f940079b6e303c5e0854b0f2e33b44d28007011e19ac51b80d7012103064d3894f0bcd02466e78dad012102b64d288f1016a26b40608d65135606d44cc89a3110a02ec1588c4f19ae2cdc2888c0f01ba0d1c06580251466266c5a78ced09d613b42aa81750912268461281bb0a3e11444ff8a2d0b52035406c85af131a0db42ab8dd7031a08f4454859908fe36dc1e6849711c60e9460b814d09a6269c6948c2d0f2a01bc38e80ad0f2e01fc69889f50102023c1e540c189e626aa05dc9a5016a26644d18885017626743a685391356038c47884f3031502ee0d781a9134202d44d689991346221462789651356375c0c680c10dc600dc0b18b4f11e213cc171836d0b123594676857b1a7a02ec0898bc2818302d44cc89a311e2071205dcd29166e14441e6865b19ae2f541d68a2d0b5e13ec4c68da7184a36dc4d185d7030a046405d8c2d107e33840a48cf51b8e372448480c0838b26ac279818a835f23c405a89990b6216b425b41a9816a26644d18885035e06a44cf8885135623c4171836d0af506be4ce874d0a72038c48b88f1031506a62d885ad11e212da0c6c9ab091206d420784f3125223c4434418b825612da0c2ccd713462cdc4cc8a530e0614440cb85770a420c8c516896914a61b0c36e402791ae0ec41e58555004d05fe44289ad134e15cc4aa879d0bee08620b1c9ad12aa23ca0abc521185905266948ce112d233d403f81a915b503064f5877b0181051e451878f011d04b636f87450b4a00dc4d8411f8c4a248a08ccb37079a26643c48a1716ca2d8c44a862912ad045636f89990e8a2214098845f1361044e3a6853901c503ce04088d681cb125c24087c481c726642b384e281832cdc4cc89eb098e1c0c19340b589de26aa047c66d0fd10206523869880ff34f4340407782de2322039ccd719c233d46078b3702ae2662038c99b113a0d0a003cbc1133a335c4d1800713ea25443b38a6a80df0e1c1c5806f119624ba037c38b1572104a02cc9a3134e15d4176842080ab13cc4d5404f8de2181a01ec4e502b1009601e8025134a1042026c2af056900ae6768cd700f6338467a8b4f181e2cdc071804d112a152a012c025135a13bc4d54025922e00944d181151331009648b8025133200ac4d2803d00aa268c037899b031626ac128821d0c1e08ac0474025804a2a0c00c801719ae2cdc2888c0f01ba032c0158b4f133618643da868d138633b44cc89a5007a01544d1806f189e28b44c68a6f00362f04079834919c233d44f585071aca17244d289a300de313c66b8ced181e26ac6eb804f1a7a1c8c3428d451a6627d43164025804a26b4027c4ef1355009648b8024809b303c59b8197182e30b466b89a3134a266405689eb0a962ad43be40259346015401e89a5005626640378025038226aa012c999134604544cc89a300aa23c401e89ab081e375c0128d27166e144460780dd19ae313c1a38d650056062c447846119da26946d380cb1336018416984ef1a7a1724026825f0456035404784ad133a2f0415e87b5145a292427d804f09160e0c494881b05aa08ec61186db00f60c1403f86110471013e4d18999133a14e4015899b05a626940308055007a129c4d0818f00b20b7a026c9ab0056269401e818b133613ac27682d300c226644d1805511e2103c01284a70c1e09443e2899d0916120429c804d058216b44d0818f05be142c02c404d83162694307899b05a6018420789a3094e199406d831b101e185c0b1823b04aa046412c863f030a05cc02681f9009e081418589b70612116a037c8df067e26ac207852a80b307e41128596804b26644d188f10256045401e89ab081e00ac4cc89a3134a266c277807709da13ac012881b07ee199419f87bf12520b042d6825104ae120404082231341015601e89a5082202d448b8999134601540398115135626642d98983005626944cd8665134a0164533806f154613f202ac9a3133204546278b370a22303c065802b00e6266c30c8b4f0f6a28b46948a8319da037466b83470d2213ec01e8d651346269402c8019134e129c2308da7133226ac6eb840f0382) (q (ReplayFast.packedGroup 6 0x55c1574153851a269c4aa8d271356313c6b2803f17aa0eb41268a2d12da25a40a942af9a4e269c66c858f131a1cbc529896d0ed2044c50682050b921c820abc7d702ad054e5618249134e064c0bd8551156a349c2898a0d02a62812151c9ab13361ef44d0429d91e20a7214fc2fd06c10a7606389ab134213bc166823b045e1ea214dc05d0d150a664ce8bc114150a5e409898e851b0a344d5426d984a26841368a8482a7054c4d34287827a0a1a146c4ef13590a1e020837b13a9093661289a1049a09b2060c287051a1b7c06089a712aa23c420f428d935613bc4d6428791e2268c14384ef13550a1e11e89ab13361ef44d04157933a14dc35c871f050d04ce52c81de818323c44d181570266214c36f8975155a26ac10c866109a6269414682b7036a2684546828f02ae04cc36f8975007e267c4d189ab0cc20a34556848911e20864269812f116e22d440f8603134a214c1ff89a115122a342508db713a234f41518947129a075444b89e319da29746948da717aa2d3c34781ed1122266c3c08cd71aca11543bf8409058a1a344898691018235446a9859511fa21540b886c7100e132a060c54f040a235c3918a53131a2aac3f18b3901821ffa147c48902ea2a5428c428d82ae04cc36f897511e208644a3894d007e267c4d1812f116e22d440f8603133a19f43a189310e0a1412145c2b30446111c06b83da8267268c478828b047a26ac4cd87bd1341030645b803114c6266c3a68539066e03042b385e90cca0294099428b89de26aa144c2c1109e266a143c2871339055e4d684ef1355014e5a7868f17aa267c1f6815700a62802079c9c9035204ac07942878a6e10aa0a9c87b0a0503ce0798204823f118c43d8153023e118c43d81530ad618943cc411f8dc6047a11ac9550ae20e3c11a42858f7a266a137c3cd04de1a3a140c3b9153e27ca13bc459006e00c2137cb3908b22d3a136c68f17aa267c4ce8bc10c022964500424d8f7a2d32124c8d7040b26ac1f38204843f351410f424384761b84120421f935619e410f40f7892226aa01fc9a5007e268c4d5848701ee128c19688f1044a0b8a01fc9ab007e266c07b891709ea08f2120c9ad04761b8c376423d909e16f442785b9096d00fe4d5803f0f7a2682105c9ab03f22b3c6db8461041508ee4d68276846320843044207840e09620d0c9ab134e06844d6896512aa08c44ce807d09ea23cc37184b6846326b44aa8965133215cc4d582b109ea23cc47186f70dc610bc19b89df02ea14c20d0c4ef135504d60d081348373371c6e4850d08e606e210fca65043d06e600389ab065a2664131856d079226fa0b3c5570372059a116c719035d089620c87c4843f0d44102c9911056081210ecdb70821076e55c8ab503b618ba03ec99910fe01f2105c4af040b05340b1823083f328dc356814503f209aa0ffc961001107e605581f1829a05943ac85551b4d002e0f5800a83db162c00541eb829e162a0f2c16f0b150786522836a83bf295c542873f063d076e55c8a830511076669e80d8830b1c8c04085c90309036606c80811a8a0eba0eac89b073107160b088da837f0c0424983550dad01f62d8807c835f143c4cf41ad9336182c0d641a993922aca089c5c90225068e2308db70eb1062e2fa818a831b167451a82f0831717c422641859a522832095cd3d0255060e52b834082ff0ffc0df414f8a22053c1e6416f8d1e224441441659ba20fc20b1cdcf0ce505366e783f08293338c2ff41459bae0f1209bca6f0d0104ae31b8680823313ec340411594de1a52089c6370d2d038e50b832281bb199c32a40db8cce34ca06cc9eb1a6503163bc8998812302444cf403d807a26b2025c04b018901fe3dc807e81af008443240d5809614ea027c04f135903063718380817701dc5eb87e30cbe267c4f6872901bd02d6140886302de093203ec07d133102b64d6894312be1812048c9a104460b2c0c7808f800a09bc4b280a508c901fe1ab864680fb14bc3864077826e0f32039cced145501ae4cc874d0a72221407140079342088c00340599a7a354c504402d935a02443034007935626844d289a300d6009405a89ad000e260c4cc85b300e613cc08a899b0dbe0b341558745110a1994311866109fe0db444d8059091206d43e2829905c225940c582190702038c1898567129a251c052853d0a721f343ea828d114a18f401681a30a4e0d6c134817f0df6257202cc99909e6001c05a89ad1346221427f889b130604ac035802500b201ca035c9a3016a001c27989990b6622140354073816a26b400389831332268c442899f09e601cc4d18999110a02d400385b309e601aa039c0250e8a1b7c330818b0c86256c071406b935a209c1974059935a1b7c4cc8745133a14e433e8463123222d42178219060e159c4a6894708aa177c4458810805723f43914029830601da013c9ad12ca22a44a7806a800f26ac66b8c4f166e144405d8c0f019602b45e081970f6a28b4676898d134a02d44d68999004a267406c89a3110a03741a385af182e245429c80591b6e22a44b288f109e6280c5198303074a238c6b2899b134e34a426989a1184a13ec28f82cd185a00ac38e8d3100fe020400380291bae0cfc013808f117e230445d862109b6202c15e87a7076624bc18a893b071a1eb44fa85790289001e5e0802b1a62) (ReplayFast.packedGroup 6 0x106401f899912e622a421f84eb029613cc6b28b3702aa2f540f581a10ac22f042eb83cd133e267430080e30016313c51683910e9a0a4c0bc8da7066e22dc2088db7072a164c0798b4f04ee33640dc8a9919da292401540f380a226b40aa81a1000e26ac2438919115210641498179133215844ce874d133e164c6b28b3717aa07ac5e085d7079a1804071800b189e28b41c88da7066e22dc2088db7072a1b742e089a1184a0c9c07986e3094a04b2079cb3700a226b40aa8bd503d606840038919115210642b08bc10bae0f344cf899d0c02038c0058c4f145a0e442e089ab090e0a4c0bc8da7133225cc267869d12ca26ec2f98d29129a03ca096cced19b206e401540f3933226743a689ad02aa267c2c983370342001c2088db71a7a0e540a48a53023204b429c8cd9037203ca096c999133a1d342c989ad1a7a25943bb86530f561adc391835904910146028899b135a1b7c4b289991306254c45a8161025a267a0abc99902fa0712028c157000e0c044d58487135a1b7c4cc874512ca0cb415584cf1306185448c85f3083222dc45a8161044a1c1c2b0869d060e267c4d0899d025a0b3424a89bf06ea0d941b1805082c326ac0038419038220820abc9ad0dbe259453889a682ab26ac2518007065a23c424382251231054e4ce82bb008a1a220a8c14d03460592072c09d1b9216ec4e888cf01c9047e6768a2a820f2f5414c899e81cb05ec0b0899b0276249c0538291031103064c081d4815f23c413540a3942a06a44fc8a0c80ff267c33e8761081500fe07289aa8013002427989aa801326ac0048a931342269c06089ab134a0cb400482ab051a1b7c4c1848709d6162449587c5093e00fc15b81b5014500fe06089ab090e0a3400489830dbe26942c489a7060224ac199832d0d3a110c01f899f072e0f844ce876d151a096408887b0801326ac2778008805726343b4812a801300244d289a1020e313c03f8da700561ef44d5402b851a03042088db713560cb42438301072e00fc5ea8bc105ae267c4ce8601141e0eb45168c251342118c1ca80af1aca266c5a6826d0b82054413d823d04ee047c3c2897f167234a469e8ced147e195c09b815702e208140a988d702f600aa0a9cd3d026e081409588d7142a1c8c1938d511aa60ef40aa415181820a34057803f17aa2f0416b899f133a180450783ad145a2d3413685c1133625942088db713560cb42438301072e0e541f08d6519b2176431a85fd06fa054420c88b5052e33b43b4812b1b9216ec46988d10d7208cc1164151807e2f545e082d7133e26743008a0f075a28b45a6826d0bfa030414680af0b82266c6db8d6505c625ec4bf81510256371c6e483350b7624140a941719b8e372419a85bb120a0bbc35c85370c89055e44e87db0f9e1f743fa85b910dd054e17781a482a32d341368ced0ed1041e14688a911e20b8a04ac0950d66041c15e81f2825734f455281850256092205bc99d12221aec319407f801226ac47889a500fe031c160899b016d01fe06089ab134a0cb427584ed051a13bc478807f036a123c15b8009014622a417140b781820cb402283e1109e1b5a051c04507c202dc536801d012a028c0a8810a816f0c0453683c902e2078c10a80b7098a1e8203fc28d0182011400483e100fe26944ba81bf11e2090a03fc29d133500260608009133a0adc4d581b50bd9002600489ab09de23c41d289a6801326ac14684ef11e203044d2832d0546269c4aa803f133e121c231824100120584131818702a6269c0048571051a26ac06089a5090e0cb44aa8045109601fa0a9c2351b8e37242dd847306f6055c06a4009851a269c4d584ef007e267c06089a50822118c47882a30482336411d8db71b4e26844aa8c4f015e2f54004819302f61544286815301822694004817b134e064c14689ab09de23c411d8487065a255402284030df201fa0a9cbc105ae28ec1d68a2d0b5e05dc676815282ef30ec13e827f0de60354360823680130a344d389ab09de00fc4cf80c1134a104423188f10546090466c8db7090e369c1968395189e02bc6b28bd50ee6086c5e082d714760eb41268a2d0b5e002414689a7135613bc478823b007e267c371867f096d002600481770a1a33b4157400984b61fbc3b7875b046a371c6e48335120a101c0ee8ced00120a9446a88d9035d08d6627828d134e26ac27788f101822694208803f17aa2f0416b8a3b075a28b44cf84630546090466c832d090e093405785af1b6e369c1ca8d6519da0aba10dc03f133e1dcc4d389ab051a13bc47880c1134a08ec1178463054609042438a03065a0adc022821b051a269c01f899f04761b8c33f84b68437086c4d380c1047600fc4cf87731356121c196864f0cba063417082250dea0a9446a86408437096c2a187ef05220ab418a80cd019e155c14b81af032222ac00082f71202248c16883290a5a0df42f7855282af1b04168830503d10026627803f17820b5c51d8bd5051a269c15180c1134a10444cf89ab090e106414b83ad145a093453a800908c636dc1ca80af0d220cb46b2815702c215c41c78235085e0abc2a28dc71b920cd42dd821b120a0dec203855b05a1055e151803f133e03044d58487134a104420c8297031a2f0416b8a3b1b6e0e5414680af0d220cb46278d6517aa096c3b981af075a09344698a2d1b92)))) (q (q (ReplayFast.packedGroup 6 0xaac4c1817f0276238c10c8419116a1cec39a898f09ca21a41e782f10336067c04e85290d72156447288e1027d063602f89a482b3267c02f89a482af260c0bf89a5113e1cec2e385c502b103f63a58487001209542ab816d088201c407e82588277009c012407f8a8a27ec03f4129934205fc09485b70e7a1cec0ac41298ec219f402f87ef0252227402f867d031a09940bf8027004a00244b2822302ae22cc279813a83230094004822b07e905fe27789aa82d734f42e48a08816302c453b415b90622a6a0a0c3ff07f621b2052c48108ed01b603080a501420f24401806c8277260c429889d0566268c43683290ba20352028c0251152266439886f100a104765e0811d181e2f5452c8a571496041c61240958e5a04ec13a83a10386025209fc4030b5504a644e875c822f26b421788e2821313944d640cd8b66169c14240918ed20682047cd3d0b92087a043c9ad13060fba00ec017003a007c0de4083891205d407e85188073100c0e7825a805b266c5a7878100ed006e478801b005a26ac01284ef074900de2f5824509a608bc2f9402d935600b411189a0805b13bc01b899f0c0226740da8009056213cc016801b010e1682016c1750072023c26983f5010600b2047c01b006e267c300899d036a0ac42f689a310f61cac03c89ad010e1d5c2f9860514f2023c43d87bf0f82072c202408f9442266c3de89a0810f259427789ac805b155c147401b935602444d0808f134e021c016822f004a22a44b28037133e18044ce89ab036a002c4d28007065a123c1588beb17d21b1436589510036033416684f3062a181405684d3129223ec4cb840905f60f4c301835e819b021c01288a912ca002c01b89a51356001c4cc89a7133e18044ce899b09e628cc44e85a70c0a0f4c2698188812313bc4d6402d804a26ac4b284ef0059023e27789aa810f01544d38009006e267c300899d05c901f649081fe80f30264004899d05620be4267813510821e42033c0c70511015611189a0806f26ac01b895100fa015403380791336268411182b309e60b2c0bd886680f313bc16989ad12ca1064047860680cf0ffc44e899b134a031c25187250952018403c847d02fd01560b880cd134e00dc04c82b317d62fa4106821300aa0ffc44e899b134a031c254814109d613b44db8845134101560b880370566015406689a700fa019c04c821309d62684279822309922174276813f10ad015601b80550566266c04382c10b7e052c4d0408789e6180a02ac4ef12a200dc4d18117019a269c1f0807d02e20264159805500fa00dc0484055826a133c2438301010e015421f87b106622174088857d0211045e1ff889d1336269416980c700c2128c19681e0812326b445489650c0e023c16589a0811f0acc0e0831509e6219a03ec0cd006e0cfc03e8087934e268c1f0817105662fac5f4820d12a2049c26784eb090e0c042ec803b0f6221d408b8087077e08ac24c897680fb084c5f58be9041a03344d38037134a13bc4d6817101320acc0e086a109d613b4047807d13420b2c0d1812902d604fc1fb885314cd023e11189a080fb13b44db8845134100de0d280cf09de26b44f289990ebe26745f58be9004a22a44b2889d0b4e1b44101801b134a056c01b819113420b2c351808f00f900de01288a912ca1d7c4ce86010da22fac5f48203003600dc031807d118e024201bc9a5094600940e0875f133a180401b89a10a12119c463415b934a0094003815b134106960128007133613bc4d68965115226940ad89a081ef07040fc8db7093a03da067c007065a2692066c0cd004a13bc1d240cd85661d7c4ce81a5134a017c066814b1341033648b81c1019e03341608557046106960d281c10ebe267444e899b02d6017c4d241a5844626820b5c2b302d5056e19684a303821d7c4ce860100c21f0c3f98191118e1424466837510062a040ad41a3933605ec42741a1981e28340ed80a282af10bc46e89ce8167269c11c893b109607a432484d30c7501c60598173088100de4d580071332098c0388157035a056c1488063006d064e4d686f10c0d06264d1832d091e079a0c1c7851111059628f8c0f189e1ef45168b4d02ca28aa0b0c9a10a3e30946078891019606ec0b0417b858216fc156417780120acc0b9893f044626820b8c009001505960b7886a8237268c66c839502361a42099c11d133e2f54300813282c3047434941098f661d943a5810904b1055642e80670201052e1118430826b08a44e0412d88d61ac2087cc0f1122032c34787b517aa267c4ce8bc10c0229640c140f380be2f5205cc99d091e01140eb40b3816602e2012c00b004902a604c82bf099a092a042c20f040d014600580250dd6202c3d28687133226743a38050801726944d584ef001501f64cc899b113a0b72035c87909a101464ce8999126e202c35a87a5038d00de0548a7e8017001c4d58487135a0cb44cc815512e6267c0d084cf0016266c5a687af006e169c44e88f1123212dc1e98419115222dc12e82930ac220640b6899d021e01f433f808507a203ca005c9ad02aa0684267899f1332001c4b989ab090e0cb44788919083222a445a8225066e158434e899d0e9a002c33f871912461c3c2b3871500d6268418e89bf014a0b341ba836506c604d2005c9ab000e121c19689ad00a223c448c8225093e) (q (ReplayFast.packedGroup 6 0x6b60ed81ac834b076c0d2426983b60fba131c1db065d078e0ed81e283e7076c0f9425d83b623da0ebc1db03ad096e0ed88e28347076c0d1412f83b604ba128c1db06e509360ed83a48433076c10c41a183b606820cdc1db0335092e0ed89528323076c0c8418d83b60632124c1db104e26b20afc1db02bd09160ed86ce82b3076c0ac410983b6042209fc1db027d04b60ed812c8487076c52d410f83b6043a081c1db020503f60ed80fc817f076c05f424183b6181a0fbc1db1281079e0ed805681bf26ac4cc80df113a139a06fc0df03b6009447883ee81bf268406f89ab004a266445e88c1134a169c44e81970d821eb20cbc00713560cb400584cf0602121c11189330c6a079c0c083ab09b5037e0ed8025134e23c41d240bb804a266415e82b1133a1dcc33f8a2280ef23c405d80df00ee076c01283ef09a60e944d38007169e26642d3889d07a628cc4d589a10312269206fc00b181e2cdc5e081970e2e309205dc4f3135501de0058c0f166e037c4d0800b181e2cdc12080770176266c12189a503b60b644d5899903ee00945b28b63110e1bac30c889501fa106c003832d094601842f083751502256440542438016303c34787171849090633a87171849037e5eb814f0e2e309203bc00b181e2cdc03b8717184902ee0ed800b181e00944d58b3713321ebc05d80df00ee2f045e187170c02308c11182b114ae1f8c5ea84f3059605ec478889d109e229c3d683ef134e1b042698189134908f64b68278813f027c1d4423b934e349c4b48230807300e44d340ef9a7a03ba089c113023108e61d88144841b303c4d08c250a3e083204fc09f088908de4d28ced046d02e636486b9133a0aec05c4211910221ec06a40b7816e0842079c99b0f022d3c1a483ed01e62f0a077c18501de1c8a09bc0db026d07c64fa8064828b28dc35681f1028908de4d18cd90b85076e27789aa81bb303c55281db01b902be057899c846b1fbc4ec41df9346121c2c741519b4e2b3c56881510289024660781df012108ce4d283c9100508c62e48a4c845b34f408a422b82ea0aec4838762845307bc30e421f9a061f24059421b81320c041cb89a88167340c3e380b2842b172456140399a4e00e20d5c0250dca268c10a821b133a06ac47889ab04a2210c19f879a8437267422441ab91e226740d580250436266c3f089a08437085401286e51346267410d899d0891086e510833f04a108564d38079135504de6a28146822b045409b85c9154d084e2798d64823334a469e8118841f26846128a9c841b1c5c1064135856604d204ec3ff113a0272106ca4b00361fb2092c0ff050502264d283db011204920b4c9a506721b320abc99d057605a440441298252055c2f941b5933a06d42f6417f939a269a0b1c14d028901be111800900dd02ae055817f02c50516055817f0289081e19d833f10d1080e00582e883ff070c1bf41f3854a13044d641e183c226920f3c1c303cd07a64df89aa831300240c4407180e20092033c0d300cd01e603c8024832725040c94135801204d203dc00b00f5078e03f89ae83af04b449a41d580122312067c0cf1355028e05189a4839f002454741cb8012208a0e3c00913fd07160048c0f01960c644398bd482671ed40e88384815f2f0409940ab815602ba004c0090015070e004800a837f002c6078b370a22032a055c17f0155000e00189ac80fb01f44d641b993ae26b20d7c3f3135906b62cd89ac834b20944d641a38fea26b20d0c34b1359066e49e89ac832324e44d6418d90a626b20afc15f1359056628e89ac82af257c4d6413f94ea26b2096c8b5135904a64a289ac821f252c4d641038de226b207ec8a9135902fe4a489ac80ff22dc4d640578dde26b201cca0d02d5009e4d686f10431000e4d58003134a017c4cf89cb0cfa1d84094896500fd000e00189a310f6266c4d0898302fe04ec4b289a5004e022c5448a79079e29a44a9402782fe04ec0048c0f169e2244065818d0f6a158c0018cd70d1a268c4d08a8f044600e426980d1138624ec4d28ced004e369c4cd851f02ae0acc00d89d10fe2015c087811d017e1a0c27585eb011e36dc01584f31ac902fe0bf800319da335c4d0851f169e04ec4cd8009003606340ab8027134a00e4269822305661fc402b811d0ed2043c5478c0f1122032c3da85630d1a03444e1893b1a7a369c2e489831a4e153c5158723141a0d446a28a650416228c2798d64811f269424d84ed061e09c4492405783221e1c2ab8082807305fc00189a310f6260c10c84f314f1000e0bf813b0012303c5a788910196063434787b517aa266c3c089a1151e147c0ab82ab0566006c24389a519da0e5469e85c9004e369c001888110f621fc66c858f02362ce4081828b07da27446938a57025a153c4c68411184a294c6db87950d4a023a001c17f1342269401389650276266c14d848702b2002454781570556260c2798003017e29e448d821912a624ac4a288b5116e263c40f885110d20f3c436845504be157c3e787d7013a24c420480fd04d20bdc3a44003934226944b2848702b219f44cd82cd02fe04ec0048a8f0446055c15589830566163c09f84d301a21fc406a83db0792000c5448057050e0f8416883ff079e0bac35e83050e6e1e8c54082f3007104fe27989a1134a2594243818d02b219f44cd822302ae) (ReplayFast.packedGroup 6 0xa64ce815702a6011415d815b00ea089a012c00713561ef447889a704a200844ce8007134e26ac02b87bc8043001c2468587011a059c12a401f800e0724017400b8016001c4d289ab0f7a0132005c9ab000e002c4d2806100b61ef4012805f134e1ec407a801f07a2088c003832d090e0e5c2ac84a30f7a0b64030817111e2086c07d80a9057200841ed8259012e2b041db802914f600ca014c007024e0fe40758028809f001c15982ab04460074334404d800e0c0454886e48067199440b402987fa04e2010c27100d9007e4d2832d0042007c0768032804b001c372400b800e269400589ab004a017c3724025800e1b62005c0070f7a26aa003c00709e626aa003c8f1004a09b445e802504da01344cf807b01fa09c400387a5101622ea003c99900b216a4012824d1a52013c02a80fd04e209040058c0f037e313c59b804d03a21ed451680510b82001c4d2839500f636dc6b28029133626ac521819d03de26846128ced0a3e0b3451582ad02320ac443e86e719b21e5c4fa806880b333b40358cd9004a093469489a704da002c60781bf009e313c02681d10f6a28b402885c1000e26941ca899f00f636dc6b280fd04e228ac08c8769141a020446b88bb11820ec440581f900b20f4c0cb89a080b320cc02c406b80d6009413680bf01fa02b40268bd5133e013c00d8c4f00f600a45a7800b181e09c459b89990c060884316889b029e1f8a035c025049a34a4136800b181e06fc0278c4f009a07443da8a2d00a2170400389a5072a267c03d8db71aca03f4138811f023233b40518069010228bc46b860311760ec440581f910660162034cd2901462854040806503b208e2028c04f189e01dc11e404d804a0134478826d1175013603480291336269403089ab094623c4067804f189e01445e08073003601ec0058c0f004a03f41388b3719da01343b48a1519b2180c31685910bae202c5eb404d99da268400389a5072a0094478824d1a5228344d584a3134e013c02a80cf0016303c0df8c4f00a22f040e880730f6a28b42e081c11aca00a44cd8a3f1456037c04088d7090e1afc07a83b101ee1054216842509da22e42fc814b1a7a35144518d511aa60ee454f83bd009a232c04284b080d3266401280fd04e223c44d581c10052266c4d284a3000e09b403d86bf1176021c01288f1049a002c60781bf009e313c0288bc103a201cc3da8a2d0b8234a44cc8ced1456046400389a5072a03f4138824113560704014899b05a60c5415e806b19b21da450680811aca235c1d880cf01ee09b403d88c1117a22ec00d81fd0402268461288ed0552147c0db8068810f290c3d2844f10161f0a035c9990b5a16c44ce8025036614e448a8889033a08a2028c8f1134a26ac014899b0016009402a84eb09da0ac40e082d301fa09c4120831504da134c12689a7019e001c25180b510060f4c30185d8809f009407e8271001626ac0038999027616cc0fb824b010e044c4d389a10cb208bc4d284d3009e128c02881890396217c11983d280a301ac014804f03ee269401289a11a7a04ec6768007072a002c60781bf1542044c66c81bb0d1a1a4469480770a3e11ac11b8119133226ac32c8c2501fa09c4125807b1aca2d3c59b8bc10e6201440be81870b96148c2a587231496235c3b483b10a4a03da035c029009e07dc4d2802513420aac4d581c101fa09c4125873913360b6403084a30276001c089808709a626642d98659134e23ac0f083ff07a6062424388bd0979013e4cf80c1004a021c05f80fd03ee02b4138824b03ce013c4cc85b300f61ccc39c812310161e8c3d2825703020ac405d899d144614bc03584f6830309c403d802501fa267c091880b0f4e092c39981130016268400389a5045e26642d989ab0cb204ec4d38029133606040058025134204ec4d380fd04e2092c117808709a60ecc00389a5079224ba0c0c925093e125c2ec81e907b20f7c508414f8b96298448f88f88247009404388ba8227009407e8271133207dc027824b03ce224a06fcaa5022501ee00389a5082101ce014807712da271c03d4069966e175c03b896d00522d3c0058c0f0fda1e5c051806504062692014c02511e209344d380df133e268400589ab000e266426781db1466169c44e83d30446033c2ec827500d2217c4d284a306ee0de41e481ff03ea00a42368123059101a601288f1049a002c60781bf154206ec03b89a10a3e11ac1c8899903b628cc66c85af1a522cdc06f8bd7029e2f042eb820d00e604640348c4f003618b40d480811aca235c1d880071356033c4cf80f7145e0192034c99d04ea266401288f1049a269c00381db113a169c1e989ab1466033c3f3853d0602121c163826d118222f445d89a10446037c4cf800b01fa09c402788ad0c62269437e882103021e9421684250ab2113c2fc80690412069a13aca031355076e27989aa80d3267c4d584a3000e0f2412c806906b9000e0ed8002804f076c013427183b6106a094c1db025104ee0ed813a80af076c001405183b6015c02889ac80ff076c03f419383b6064a043c1db010d09b60ed83ee822f076c08b40f783b603da01bc1db006d04ae0ed812a8057076c015407d83b601f2102c1db0409082e0ed820a83f3076c0fc40ad83b602b2027c1db009d09ae0ed88e2807b076c01e41b983b606e20d7c1db035d))) (q (ReplayFast.packedGroup 6 0x5d415d84f3045600dc2698273004e0844428886d13460f2400a889d133500ae4d584f303ee0412012c7f9000d00764ce80570025005600380131356268c243801505a1004e4d0802d004a00744cd89a703ee00ac019826d117e230401e8013134500f60fb826d017e03f405682630206002c4cf80c1035e19f401881b30346207c2998815016d00ce003802b0012269c267809912f208bc131402b800e269c267809903ee00ac0b9827304e200244bc8295006d00ae00e899b134e00f4003800b17aa00745a7816f005a2f0452c899f004a18040f280e3155600cc28f899b001204740f683910b82369c4d380991356004c66b84f3000e26ac4d285b303ee2214103899b028233b40f182710016267c004867d1aca224c0c982b3018e13ac11181cf151203942f5893b04b200ac0478db6807b268c009c00707c2004a019c00700162f5400e8b4f02de07b40f2899f004a18040168bc114b2038c5558391184a266c3c08d29167207342e081c3023e0464003801d13361e04005899f004a18040168bc116722d3c5ea89e1007a35941668032807b001c00e8b4f00162f544cd8781005a2f044cf80250c0207346d383e71a7a00744cd8d29134e33b450a80a301de351446b803d0786228c0a8403d800e33b449d804307c200f2021c93b19da004c01eccd713ea051c0a84033800e00744cd89a7099e02644d584e907aa03244d2808b06760fec493825905fe1ec436c83b5077603b407f8393124a085c24f849700ba1234090402d800e269c00482a705c900964d08007134e26742678099038608aa00ec00703ee0acc2df8009003a269c2678099135606340dc889d13460cfc194848706020b1c2ec87b101fe0a9c058401d89e626aa005c9ab0016268c00e84f30319007600389a5006600b44d389a1099e02644cd80611356128c07a80250016268c0fb804704b200f46db801d000e26844cd89a5005a269c2678047007a36dc0c780251356103c25180330086136426a825903c609c403082d90016268c27c85c70b8a207c44487a50b9e0294242401d8cca007430b83c70111011e00389a102e2088c068403d800e078c4d28033005a269c4cd80611356128c012800b134607dc12c82ff01d200f46d382630366064440f86c10cca04943d8403d804a26940198259133626ac67680e9000e00942ca8d3d0016335c5a78171005a269c4d084cf13162f040b0898d1a522694019893b14a61c8c6128c0f0a3e19c444880cb03761a342d7854f13a235941f386a911ae26440b14033800e266c03089a105b2002c4d181f701422b04019402d800e269469e8c2502e2303c4d0851f0ce2002c66b8b4f1122032c0dd868d004a07dc4d585c900be198c4ce8bc303f6084c0ba81610fca16bc6768d270a9e2634126802f1b4e06ac49d89d107ce36dc52986a90462235c4c8814d015500a60fb825d10f60922012c9ab09e600a44d2899b004a002c4d181f71356299c42186648053002c0c689a2804b001c4d5800b027a266c4d184f303190076003899b134226ac05381691061002e4d0800b09e626aa005c0070dca001c4d5800b133616fc00e822f03ee22740c68329134a012c02f89a70132133c0ea400b800e00944d383e10015009600389ab134a017c372401f8d3a01c417b848c803b26ac49589a50946070435f401593560cb424380151b6e103c24d87c4802b001c6768029069e046c66c83d71aca26ac02682f7003e0e540fb83011a4e0bf469e85c9004a153c155801d000e07dc12887811356147c06685bf167203cc00a401d865202740e78258802b001c0168bd503d61ed4612820d00a61da423580390476235c1d881448027001c01489ab0f7a121c02784150026001c4d587bd03c6013c000881f134a00a4028899d090e0cb44788109002a073c00340158792093c00389a5065a0354332810d00c62902009c263087e001c111805513ee05e4005899f13561ef40f1804f0002207c00a8013134a00a4028899d00120304243867d065a23c410c84550566007406a83c90cca0d84186804700820b8402481bd1482001408880630f6204342ce8129021e00f44dc855f102a1f5c51c4055800e26ac0278415090e00a43de88f100aa08bc131891b0875015600389ab0f7a013c20a89a5005201444ce8009090e0cb402b8058809f001c4d2802900a2267400489ab0f7a121c00f832d091a013c0b6841700ae0162027c007134a26ac00f848d001220c412a825f044e01d402d8007134a00a4028899d13561ef400f804f00ae1c9a027c007134a00a4028899d13561ef402b8007134a002c4cf89ab00521ef4028899d0cfa00244fb805502f2078c243832d11e2269c3d88397009e09a445e88ad012a03541e48259036600c4076881f02be19941b7405b80b6001c4d2802900a226744d580570f79016e4d382b3127d016600389a70132133c1cb809f0a99013e0038029134a26ac19684870f621ef44788059087e013c0ef837501da11ec3f5404f800e00244d5804f0f7901660038029001226ac3d887bd0222013a02ac0070f7a078c24388f104c6075c495881f087e0acc00e80d50b0a214408887b080a3001c4d5832d11e2123c022836107920024017c007012608fc115822f123500a600389a51356007c18082fd05ee0094014800713560c043de8057134d) (q (ReplayFast.packedGroup 6 0x26840038a591782071c0ae87e314662ce200ac62d002e001c4d08009181e313c6128d2704460acc00d862d0122020446b83b103f2005403240178146267404081c711ae22bc1d881f103f1005605989f48027003c15080071342121c0008003134e002460787bd169a22440658c4f00162694251868f0266349c3da8ced17aa30940b28215041e003c161849b1b6e127c24b899b067e147c11182b3003613cc275801314c61f4c00a80a30f2e18b408381c7008a27cc0ae80c30fc60bf459c88f507fe005c07880bd0bd5005e003882f134e042c133809b109a192200acd651b6e020446b83b102d607e2009c4f31aca26941ca8ced1a4e33643b587690102235c1d8803903f1003e4d080070002002c11182b3055a1ef40048c0f169a22440658c4f134a128c34781330f6a126c6db8bd519da000c69389a7184a083c0b2821500ce2684003822305660ab40698d6519da269469389a319b21dac1ca87690102235c1d8803903f1000e4d58c251342001c0008009181e1ef45a6889101962a84005851f189e27c45168391134a33b452484a30936003c66b8013000613cc6b24013800e268415980090446026455c8a831351000e4d080070002313c004851f181e1ef45a6868f0e2e25b43b48891019627c45168a3f0566088c04c8aa501be26d4083879713ea036c04088d70762000c69e8136801f000400584871342001c19f89a519da002460787bd169a22440658aa10a3e27c46278a2d072229240078007134a026419f8013000e026409a40138afa0bd41cb80670031003e4d08007092e088c15982ad002a13cc6b284a3093636dc23d8475002626840038395189e002428f8c0f0f7a2d3444880cb13e228b4347871712da28fc11182b31b4e1584267821b020e25743cb8dc9001d005600389a1056600241118a5509d627ca009c9a1000e0f84004809904460acc267821b049a05fa008c0070132009400b400d843a07e2005c007067e00344d1800b1342001c000833f1a7a003466b89a300ce004c2e481cf19da313c0048c0f044607144d582b302961ed4516898d02660ab44d2801d1a4e087c2a78a53002200543b4400b834a002a00ec9a1000e369c00089ab0f7a2d341678bd51a7a33b40048c0f04460acc00d8c4f0132133c52a89b500de01e45e080af022a29643b48c2501ba18b40c289f506a2036406d81511a8a051c2798d648027001c4d08ced189e00246078223038a26ac3de8b4d0566052c5ea816f0f6a28b44c68133055a0b3c4d2801b134e34a404c84cf14aa13ac0bb89b500de17ac4ce8bc1015e0454529825314b21da4612862d012206144fa8d450cd607641d8800b02a2051c1cd8d65050216540708013007d002e00389a104460acc004842900161f1200ac00713421ef45a682b30012019c0a58bd502de303c627820e802309346d385c91a7a1c8c1a88d27135628346a28a65041600e42798d64801b001c4d08d3d19da26940008009181e088c1598c4f13561ef44cd8b4d113a2244065800d07ae0fa41ee83e1065235944d38d27058205ec2e4814b05860b3c34781330f6a153c51680110e4628ac107401180221042006c007134226ac4d2833f0012088c1598015001a024c04684870f8a08942ab825b0076134c06887f107920a7a008c8d71b6e09342258da7040900364d08007002a00440008009181e26ac3de8b4d1122032c4cd889d134a0e54676833f0a3e088c1598c4f00321f043df87d90fae019c0a582ad133e1a3c14881330f6a28b4006800713420b3c16182711356002411182b301fa093413489a709a6066c52a89670ab205fc24187c5085900366d381cf001a121c4d489d105fa1f140028375082e0d84612820f008a00ec51f81070aae1e5c12f8a1504ae1c640958515046a1c9c6b240199356269400bc0071342088c159800903be26a200ac0071356269419f80170032010400a80070032005c4d5808d090e03543e280670025005606a89a1000e00043de899b0566019c08084f31465004e0118556802326946db8410801f2854095400d800e0acc0da400b800e0acc00484370866091a001cdb703f100064d089ab09e6004c00580030002003443d8191025d00364d58003082a002c0fb801d02ea122400989a305ee068412d40038026015c00381c3002607dc005801d005e26ac4d2800300420844246800f04c2055c00689a30b8a207c01889ee801f001c00981c303ee002c00e89ab0006123412a83f509a6096a006c007003a05d415d89ab091213cc00981f702ae105c0d8840d134600d401481310322274c0414003800e0034001400b800e004c4d58015011a000c003801500fe04b440f8419038607dc00e802f02ea1f944d289ab091200cc4d18045001e001c00e81c302ea1f9420c807f025a005401989a3008a026c0fb89ab0026269440f889f01fa1224005899f04ca008400f82f71202134c385880d05a203e41f58027080a045c18b802b06fa212c42380b90a8206643cf819f0aa60d4c3aa8142801f157401680e7013a0ca2001c00f0022000c3c840338136207c4d5801d091213cc00981f710f6180c42881ad032220d4514402d800e07dc4d58013134a01fc096881f113e03f420c801d09e6084412c81df0106092448d4015800e07dc4d58013134a01fc096881f113e04fc0e1801d005e) (ReplayFast.packedGroup 4 0x11e226ac27989a1000e00043de899b113a268400380010f7a266c00188670b7a1f7c1218007134200144d380010f7a266c0018a21001226940ee86c1044609ac26981cf01a20352002c0071342000c00082b3000a267c4d587bd029613cc4cd82c10ea500164d2800509e626aa002c00713420004004800b1346019c04c8003056626ac3de899b113a213c22c8a2103ba1f7c0aa888310ee003400389a10002002c4d180671356000c3de899b0f0600142de82450566026406289a1000e24540568223056609c403e81b3030607cc27b87190c9a074c319400d933a1c6a002c0071342000411182b3055a0a443de899b0012052c04c8079099e239c0ca800502b2062c280871915160f92005c007134234f400080090a3e303c61286710132000c11182b30036313c1f083950016019c0e281bb145a0e440078d6513561ef40a5899b17aa09bc22c8a21041e1d9416d8d290b822f044de8149045a294c00389a104460acc06b85950e46235c1d8800d12de228a007c4f31355002e4d5832d0021000e4d580071342000400782c3039e002460787bd169a22440658c4f00162694251868f02661ed424d8db717aa127c24b8ced1336000c69389a7003630941078165042a004c4d18cd714c613cc2758d65002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008844000004000000000000008000020004000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008844000004000000000000008000020004000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008844000004000000000000008000020004000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 101, 123, 182, 206, 210, 215, 219, 231, 234] 0x48008844000004000000000000008000020004000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
