import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfcdf23e2)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe25bd24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11361f26a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd5da4346)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x108e0a264)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023f4768bd)) (.fork (leaf 0x16e27c4c897) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xee5d5254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1398c2)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x105177) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xced96242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x102dfe260)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1da3ac728e3)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x118e2a26c)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb224a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x153876))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10de14266)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6a054)) (.fork (leaf 0x13e2744d893) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf5de4258)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xbfd782ee)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x128649276)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xffdf825e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11018f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c1380)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x115623444)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c678af)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd9dac248)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10ae0e41a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x87)) (.fork (leaf 0x1422644b889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf1ddc256)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xbbd702de)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x124e42274)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd259d338)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105603262)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea5cd252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x138840)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744680d) (leaf 0x144681286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110619430)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x11620c05803)) (.fork (leaf 0x1b62744d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12e8ac)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc357f2fc)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12c651278)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc32855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x120810)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfedf625e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe35bf37c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x114621440)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd7da8248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844e899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x109e0c416)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c470881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12b8a6)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb8d6a236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x122e3e272)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e434839) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd0d9a244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x103e00260)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x129822)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11ae2e26e)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12681c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15a29451825) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x134838)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d81b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf85e925a)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x11e80c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x12a64d276)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xba16c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1308b0)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14224447889) (leaf 0x1458da))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5250)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x11762726c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1922a444809) (leaf 0x142854))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdbdb024a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc33863)) (.fork (leaf 0x16629c51883) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5b036)) (.fork (leaf 0x1722844c889) (leaf 0x149862))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf3de0258)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbdd742e6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x126645274)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x104a07) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x20230440841)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12a8a4)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb4d62234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11ee36270)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe0dba24c)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11161b434)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfbdf025c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x11f80e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13d84a)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc7d8830e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744d895) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12f8ae)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe2dbe37a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x113e2043e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3ac738af)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x124818)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba16c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10960b414)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xeedd63aa)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x121e3c272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43b875) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x122814)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1035ff260)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738e3)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1378be)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19626c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x10e615266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4e89b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf75e725a)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc0d7a2f2)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12964b276)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c54869)) (.fork (leaf 0xea1942a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1005f93f0)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1141f5)) (.fork (leaf 0x11518f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1288a0)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1368bc)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de39c5786f)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12589a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd219c32863)) (.fork (leaf 0x1822844e821) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1338b6)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5602c)) (.fork (leaf 0x1b22644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12c828)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbcd722e2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x10a16f) (leaf 0x125643484)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xf61cc3585b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x123816)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x105e04406)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xeb5cf252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x11a804)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11de34270)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f18d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2b452825) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110e1a432)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xc4581300)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d653278)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23a473869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2844e895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xff5f725e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722a453889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x114e22442)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x151872))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x10a60d418)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf0dda256)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb9d6c236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x13a844)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd1d9c244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xde19c17827)) (.fork (leaf 0x1be27c4781f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x131832)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe95cb252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11be3026e)) (leaf 0x1141df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10fe18268)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62744d893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13c8c8)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1dc39867) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1025fd260)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x117e2826c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768d1)) (.fork (leaf 0x13623445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10d613266)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6604c)) (.fork (leaf 0x1b22e44c889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf4de2258)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x11d88a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x13b846)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd55a3246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xda19426845)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10760740c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1aa2744a815) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xed5d3254)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12781e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x111e1c436)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfc5f13e0)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xc658523e)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f65727a)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc758730c)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12f82e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x109151) (leaf 0xe2dbe24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x113e2026a)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xd65a5348)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f89d) (leaf 0x150870))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10960b264)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xee5d53a8)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x106a0b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcf597242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4d897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x102dfe3fa)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a224446889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe75c738c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13783e)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19623c45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x10de14426)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x79072)) (.fork (leaf 0x13e2744d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12d8aa)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc05792f0)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x128e4a276)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1541a815)) (.fork (leaf 0x17a2844e81d) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xffdf83ee)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x11318f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x128820)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c678cb)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12581a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x14227448821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4f01e)) (.fork (leaf 0x1722644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf25dd256)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xbc5712e0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x10616f) (leaf 0x125643274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xeadce252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb355f2bc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1388c0)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x110e1a268)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12ce52278)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c72869)) (.fork (leaf 0xea1cc32835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x120890)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744a88d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfedf63ea)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe3dc024e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x114e2226a)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3ac678af)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844e899) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148860))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf05d9256)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb956b236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12363f272)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e42c839) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd159b244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1941a825)) (.fork (leaf 0x17e27c4781f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x103e003fe)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13625c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1298a2)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11b62f26e)) (leaf 0x3bc3f8700df1b43384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1348b8)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x640a813024043084)) (.fork (leaf 0x1762744d893) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf8dea25a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11e88c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13c848)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcd593242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0x101dfc260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16224447889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5388)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1da2c45688d) (leaf 0x63e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11762744c)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c4768e9)) (.fork (leaf 0x11e23445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdbdb035e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239434865)) (.fork (leaf 0x1c62cc51883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x10ce12422)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5d03a)) (.fork (leaf 0x1b22844c889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf45e1258)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x11d80a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126e46274)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xba15426845)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x107607262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xecdd2254)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5563234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11f637270)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba372)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15687c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x111e1c268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfbdf03de)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x11f88e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d8ca)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d439835) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc8589310)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xda1341680d)) (.fork (leaf 0x17a2744d895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfe5f525e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e27c4780f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe35bf24e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11462126a)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124898)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4e821) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x109e0c264)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12b826)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb8569236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x12263d272)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b869) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x122894)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xda19416825)) (.fork (leaf 0x1be27c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1035ff3fc)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe7dc838e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10e615428)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf7de825a)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc157b2f4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x129e4c276)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x130830)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f23dc738d7)) (.fork (leaf 0x12223c46889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe5dc4250)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x116e2626c)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x114a27)) (.fork (leaf 0x19226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdb5af24a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844e821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10c611266)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5702e)) (.fork (leaf 0x1422644a889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12c8a8)) (leaf 0x10d1cb))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbd5732e4)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x125e44274)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10e1ed)) (.fork (leaf 0x102a03) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba14426845) (leaf 0x123896)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd219431845) (leaf 0x106605262)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12a824)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4561234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11e635270)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b9370)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11161b268)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xc4d82302)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12de54278)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 13 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xff5f73ec)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe45c124e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c678c7)) (.fork (leaf 0x1d22a453889) (leaf 0x2b5))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11562326a)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd95ab248)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844e891) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10ae0e264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf15db256)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba56d236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13a8c4)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd1d9c336)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x620bc1682b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1318b2)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe9dcc252)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11c63126e)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744888d) (leaf 0x143856))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x110619268)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d88b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc357f23c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12be50278)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd613425843) (leaf 0xce595242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1025fd3f8)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe6dc638a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239c728e3)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11862926c)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023c4748b1)) (.fork (leaf 0x19623445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023e440879)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x10d613424)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf55e3258)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xbf57723a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13b8c6)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4e899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1328b4)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023f4768dd)) (.fork (leaf 0x13e2644b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xeddd4254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x139842)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13583a)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfcdf225c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xc6d8623e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12fe5827a)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x234a263c5fb0bf20c3225ec8a3096b161c306449d8e3a12d2108c8d90e2a127445282110c26078418844b98bee17d418644b58e360c320bec17d11ad07460e8831088c7118c47044ad91b217c4451860c89571c8418644a991be099c4a0826284cf099c46f44a78be2238a252c4cf11b1128e1fc88e28943086c10a830a893f0cfc1a3809506ee0c3a22fc22708bd08463a482110e9d127646c88a50c19126e46b85830b7512663558748892f1d444c8874e892b05dc46b44938012213444e88c689231f4c3ea830c891f2284471448d8f221e64477447591622362230c75908c111ce17782d708d70a44149830a88cb225c352880f0fed118e121873908c31d74188445f843e0c2a22ec8d70b8625fc2de445b81c2038c18744598e021c14186424391c21cd4121873888af0a24142830a88ab0a3c146830a88a709b4139830e88a3362c6cd43d787ae2f2a227c3d7179111361eb8bc688970f5c5e2444987ae2f0a1c0c38115c1111e1c08ade888b0e0456e444387022b6a21fc38115b10ea61d48ad2887b0ea4568443787522b3a219c3a9159910ae1d48aca875f0ebc55a4429875e2aca213c3af156110961d78aae88470ebc556442180162a921e8c3d1149d107e1e88a4c880b0f44525440187a229221cec39d14590ede1db8a1c87d70edc50d43b98772283a1ccc3b914190e364ff838d073227c21f3c38d13d90f9645083e38d5a1fd21f0c8d70b8625ac2e043df8afa170206cc0d911a50f665ee86af17bd0f5e5df800117810f560b988d687a7211442188d700a6237a021c8dd0492010c12843c1944a289c046c4bd011a23821d7caa906a22aaa1d4cac715920e6e2c488d8871f2adc4948ab887032b541ad8ad686ff2a54549892114d1002e52a800b079e0f44547837f147e293c530800b07a20e74547837f152229d453b8a6914ba29341e98a3c86ff29fc53e8a35122a28da005c3d507ae0f4452883cf14860f0451983b714460ebc1c0838f07360ea41bf800b1b32365c4d9400b801627021bfc37f139d0ea61d489d887370e6c4f3438f871e27da1c0c381140d0ebe1d78a1487af299452a43d587a20f3c1ce8a7914f629a452a8a61149e29041e9ca2d144a2444513438d871a276c19c89dc871b0e344ef43d1948a0d5452343cf873a0f04518439d879e0f441ce8399071a280450189fb13de27c44f589df025e27721e8c3b914210f3e1db8a1e87830f041dc83af14250f061db8a20877328240018a0a876f285c19d8a18875f0e041ce8a0487030e3c1c089f4871f0e6c1c789e487370ea41cd89d687530ea41d78d971b2a26c21d7c00b137d0ea61bf89cc873b0e041cc89f287030e3c1c089e2871f0e6c1c789d487370e6c1ce8d951b2626ba1cec00b13790e6e1bf89ca87330e041c689e087030e3c1c089d2871f0e3c1cc8d931b2226b21ccc00b13750e3e1bf89c8871b0e044e8838d071e363c6c689a8871f002c4db438d86fe27121c0c381071a36446c789aa871b002c4dc4381938e0dfe46789c28017232c4da40098012258c005437d8012258400543718012257c00543658012257400543638012254c0054007801224e40054005800a23fc003435b800a23f40034355800a23ec0034003800a23e40034001800223dc0014351800223d4001433b800223cc0014339800223c4001431191a22334475430f919e232c474430d919a2344473430b9196233c47243078016232400442d39182002a163c8bf00150b0645e800a857722d400542b99166002a159c85f00150aae42e800a854f216c005429990b2002a141c7b700150a063da800a84fb1ecc005425b8d82001a122c6bf000d090e35d800684271adc00342118d6a001a107c6b3000d0836345800284171a2400142098d0a000a103c599000d08162cb800683cb165400341e38b1e001a0f0c58d000d077e2c5800683bb156c00141db8ab2000a0e9c4dd000d074626d8006839f136400341a389ae001a0cec4d5000d066e269800682ff1344003415f8952001a0a7c4a5000d053624f8006826f127400341358936001a099c499000d04c62318002825f116c001412d800e1164002412b800e115c0024129800e11540024127800e114c0024125800e11440024105800e113c00241038006113400041018006112c00040ff8006111c00040ef8006111400040ed8006110c00040e988560022073c42900110396213800881a7109400440cd861a0022065c213000902ce1088004815b083c00240ab841a0012054c20b0009029e1048004814b081c00240a3840a0012050c1e50001027e0f08008813b076c004409b826e001204cc1350009025e0998004812b04c40024091825e0012047c12d0009020e095800480ff049c0024079824a001203bc105000101d6055800480e7029c0024071814a0012036c0a3000901ae050800480d30274002406781360012032c0990009018e03b800080c301d4000405f80e6000202ec0710001016e0368004809f01ac002404380ce0012017c065000900ae03180048053017c002402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x40f346b18dea237a34fc6ed11bd1a7637788de820f0d44083429d853a238214fc29f11c10a8e15188e086270d8c18942a18542238234dc33b00f5092612488dc87b70ce4016417982f2235a123c24711b904e61ad813886cb0d941ed417582ea235a0adc15b11a91a660aa88d480df000c037415182a2235234bc15711a905660ac88d48abb0d442ae426184c2237a128c25111b9093e12788dc8497092c46e45ad8b5a2352347c37d118509a613488de84bf097c46f468b90e2238a004c009118d1a2643488e28c7718ec46d468790e6238a342c86f11c51a0e43588e281af035c46940d581aa234a1fbc3f711c514de29b88d28d030cec257453b8a76234a298c53111a514e629c88d28c7b18f446d45358a6a234a220c63711b5109e31988da880b0024220403f807e23721dcc427080a2a741bf8a93152a2a7c2a38a7f150629b41dc8a54880b1014340840514aa0ee45378a57080215341e083eb073217dc1f389e9120a27aa340ca6914da29541dc467f9906148c642467d8c6a236a0a9c15311a919ee1158231061519e647188a30be216aa33bc0bb01720c2a25dc6490976146a338cb170b9e2c62336c3210615036e06d88d287bf235c2e383de83bf235c22e81df0b960c422fbc5f713f910362068d5e8cb310346ae4405880a2a221e0c3c1145115362a68a388caf20e4411465591ba00ec02d824a8c03088411282170c02206a329cd39108e34ea327c115013606b2320cc3304ea30d2310cb690c422daa318cc830ebe3212312cb690c4a2daa053c8dd0492029c12545d78bae06541888005061d188e5d281d91745183630688d88c3f0b5448c82de849b093446e461d8cd218ca1e2c3c510a6237a30dc8dd04a2240c126448980aa12244694617905e17220bdc17b11ad182616d894505a9167e46f821705fe167a302c84b0ae6206a300c84b11bd17fe0fa8415067d17f63ad875711dd0dde0f88377068513860fa8409067d119e437870311c110861e1813f0741076646d842103b219b446b44218ce2234a180c2ff0602234c1e7c4cd0a610ebe27088e28753235c2c38554855b0ab43af88e084cb099446f439d863a0e9419f438f8672119a1c0c70d0e120c32005c38f0bfa0e041d483b7158a0ebc0058a55073a2974210837f14e1002e210837f079e29d4546800b154d17f65718aec871f2c0457f85fd15de0e3c57845fd876e2b0421e844708532b8c57543b7885217f42028a8d076e0f3c53b45fd954610145438a7d14fe2a8454a8923152510161db8a7314aa0ee61c68a58876f0e341ce8a5e871b10142fe85ff076e0ee42fb838c8bff0f0451545fd8a9a28ea2fbc5fd0bee234c4fc848913f517f646f85fd0bee234c4fd848713f117f646b89fb00b227e22fbc9f900aa27ea003cbb1000e2eca2facbeb000a2fb22f5c8dd17f208945fd43058bd6234c65e8305197d17ae65e87a9197d105e69783b31a61103620b8d5b081a356220bc41711c5107e6bd837d1af90f466c180091b090f3e1ce8a6307a215341e78a3e873b107c2f583c1073917ae2a68a3c8bcf23642c386630c29125608e818102f5011646b8185008a12520dfcb69037e2daa2a6ca35094a28da256ca93152a154c2a6831082ef23642c38663095905ce46b817300fe05da2f2c3110bc70d5418745af88de16ba2f0c57d0b7d096e12d83108b93208c4ca881c8a1b0bc4173850d0a35170e41788208b7311b423345b78d921b3c16b415f91ae16f40ef815f0621077e46b855503be16f22dac27f04f60c3a2d9c19502a116ae4718869133221c22d4c33b0b4e01f403d45a780ca01a40d445a380ea01c40d443fb87f6238a2d0c6690a61167e46f8453061e011c254459d91c622843e588688b331f1c3e4830c8b2f16a446a459585de23722c9c8d30a6a05fc2c8c5410621163646e825100860d1c19f80b30b19163e43f87bf10e5163604a830e8b17193c0e488d48b131ab43a9457991aa04fc2bac8d5022206040ac45738d8e1b3418640578162234a02ac05700aa235a2b8c3a7063e0cfa2b6c37706f20c3a2b4c33306620c2a2b3c8e10e72262c39d417f91a614d40bf85308acb114c12545518e6a23822a7c54f0aa223ba2a4c809100a200c40383110a92152c47745619a1e202c688455b8ede1dc4188455988a6099a2abc1a9121e06b21d9c3b311b915562dd88d689170de4089834480af015c24588de8a6715542ab88ee8a5701fc18744ab8e4612aa290c8db0c96148220bcd591ab6105c44288e08a4f189c31188ee8a4b192c31a45238ed61d94188452191b619a431b4515882a0a6a287c7cf0f9a0c32286c4b711c1098e13188de8a172c74599450992d214ea283c6ab0a0b1d4c4b8874c81bb037446945038c7a236a280c73d11c113fe3a989730ea113f63fc898f0ff913ee2b3855c89f3350c1b28d4489ef0c741ff44f59a1e344440988150621037e06f88d289e71e6c24b44f185b2253416a44ef98ae31aa276cccb06c63332272cd6509c913ae30b88d889d30c741fb44e791be0f0c13144d389a635ba272c4d31ad9136e26d88e089c7201440188ee89c30ffc49b83f4897b12f446c44dd881e0fea25ac8ab0969136e14f893f05411366425881e89af197c2e485c089ab343c1bd8d10882f356420b8d5a89a735a41b88d6a89a3254416e44cf8a62)) (q (ReplayFast.packedGroup 6 0xab6156830e906f1b8427684d30cb210a42728446906b0dcc4764833968e2d7240bc8d30f46205a40cc46106221a843a9481791a613342428530840f081c0f18614902314ec4b88534901f234c29f84c30a6d203620783f6900f0e9c210480591b2161c26688ab0c19200e0f5830a8fdf0e6c3fa450d85de14fc2864693816a02dc18544b18d2612c23f6c8dd075600f412447e5909200223ecc8d5014e1dcc34c469d8b1618e2107c1410615057e21d869d041e057a18cc31b06320c2a3eac10b023e041a3ddc10b0276041a3dcc84b10351ede125893d049d1ed60cd81cf0a6d1ece3e087c306191ec627589810c251e963e087a4897f201c4048310895f12fc25747af827e149446a47ad91aa061401d81548f5720bc41347a9844202dc3af47a58d2212c2336c31f0cd91e7608b83b103ea17fc4aa833c8f3307a43594791806202dc09e83da8f13044c0ac478791c6103c0cc83fa8f072384207808505351dfe46e80350ed91df60f686b28ef70cbc196830a8ef323541d881170eeb054449781528ee706040c2830e8edf022c14d476d91ba07d41d882488ed7235401d81850d2d1d9e46a81c50216054a3b2c8e310fe1f14341475f8066051c1ed4233846608d418547518d4e1aea323c8dd0f0e0bdc470420d841208343fa41f783ee237231dc8db0c8e18ea222ccdf19661112377cc8919391b7e2128c788db7317c63c46d998be31ca36bcc39189d001e0038c228dab303461145eb981a30a2224c4490bd51b3e5b78b828d872dbc5c4443f887e2d62346cb4316b1188e5a18b5e887310e4599427f84fe2c3a2fbcaf5161d17d613f8b088bcb2bd458445d78aca1b7c6454565884a1b6c63a4425884a1b64630442587ce1b5c62843e787b2188c61d43d9800e17d4612400787b20f9c212800717a90f661ec8c0e87cf15341f386d51735153627c86cf170913e622886c316e1114621f868d16b510fe21f85f7168910fe21c8565166910e6211854d163d108e13f843f161509fe20b842315ed00b6007800d06720134250802c84f709fc37d86fd04f61792215c5d50326175a091c43902450e361c686ee87330e34541839909f22a6a20bc38d08561144542440d882e1032375c4170dd51b8637086ea8e8b342c68f47439a1a347239ecd0b1a391cee6738cfa8e73339c67c47379952113239acc7f192d1cce6408c948e6331fc64a472d98ae31b2394cc2f18891c9e6188c448e4b30bc62347239862311a390c44318310f5e5c783d68e232e441eb46f996ce2df237acb3b169d1bce59e8b508017002c59546f180162ca2377ca8308550e36377838d14b51bbe52b8a6e87a335cc1e844479ae20f4221ecd731aed10a66b88d76876f0edc58943c1876e2c42005c3b700162c521dcc3c115f10ede3778429088e10f41dc83b715851bbe1e08afc8ddb0f0457d43d19aea0f42269cd6709a510366ab840c8dd7355420646599aa2196220bcd2d082d1b866958416889f34a422744ed9a4e113a226ccbb0899112e65c844a860b32dc2768305198913b62768cd28dbf31c436dcc5d0db3313436bcc370c4730842fac3d91815110e5ed8442886f2f6421b443397ae10ca2f5cbd308490f6600385eb0bea2f441ec8be08beb17d45f745eb8bd62ff21ebcba107ad10065cf840087d72e741f5444997320f9a003c6d50892001c5cb8623174d001e0038bb48dab2e04367cb6d0d872d5c346cb410bef2cc42b2cb1b0a9b2c1c21fc42315e510ae54c8398884713e42a6843f08562aec54b84228a9b2b8c57244f99502114652b8a6a861327ac184441f93d20c221e8c45107a2107c6c043d187a23622228c45109f2107c6bf44f987a2361a20bc4f91a82105c69b44f989f2352a227c44f1a7e105c69a444f89f23522226c44d060a3322226c4ed19ad112e2258305198d112e2768cd4888b11141828cc2888b13b46684443888611141ec8be8888b17d45fb44438bd6301221bc43708860f645f344438bea2fd221bc5eb180510ce219843707b22f9221bc5f517e510ce2f58c00884b109421983d917c510ce2fa8bf0884b17ac5ff43d787ae10943118bae884b001c5de4401889e10043118bac8803001c5dd43eb889a0fac3118baa87d7001c5dc43e788960f9c3118ba887cf001c5db43c1878211141dc8abf086d0f065718ae887330e642218433084a2af21cccae315cd0c26200854d07820fac1cc83e70bed052e3d488d306121e9446f4149829223740a580970ac9119e2058419082a119a258c0010d8a1aa434644af867612c425745e191ae171c2f0407b8676020403d46c191b619a431945af91aa172c2d745b98c66236a27bc8e3081213da2d9c3390b71163e46a803b0b6513ee1a884fa8a9f163c4714549900620142a7854883cf00040f5831903cd0d8e1b1876d0f751afe3cb87a50f46015c16e43fd886a207a0abc51912da147a0aac8d502aa24940ab43f991c60ff44a883f889af135c46b46378c6e236a2dec5bd11ad1af61fe88e287eb0fd447143ff87fe238a30ac61511b1184630888d88c27184c46c460f8c1e23622dfc5bf11ad17062e088d685370a6c47046bb80021a321b8c371116d1ae600286c288771bac46f437d86fa10ea31cc63911b518d631a88da89bf0d5426f46b78e76238235ac73711c1124e3ce849282430e6c46781208d67) (q (ReplayFast.packedGroup 6 0x26be3258994935b26a4213407380e201d40d5406b80d601cc0d549658a36259428e42458b9609124d5c64b0c7e26a62f785ed0619269e64182b1190903ae54a8a9301d623a4469499380d6264a4cec66511a52666446868e8b17236c2c589958882261c31a494b8b321a4435d46ef9866252c61a441f8dde107a4c9c0730351263e05685a3061d263646d865d0c8a18e24c5c7850f01056e46a815b120e05624c2c2e711c10f8e42183e2844b211440d40fd844a237207cc83501f203f42b6497f815a0c3a4bdc1a700da06b24bcc8d916a618845ae8b7292ef34642764495892a235a4bac037030a05722bdc8d70b8e15ec2e044b5896a23624b7c7130e2e0c324b6c71709961a02312cb6916d6189431788ee851b0a340f482150f1d00ce019824892d72de45a98b5c92c7120c4b0c46d071d257e1cc862d06212576085815c92772374126893b049524a61c3830f102624a232ac0a70caa0c3a4aac61d19e9254e46a81411261253e49d829e929b12dc18849478f2e1d224a2c5f1114a21d24a0c52511b524fe332860c9273014c273493191aa0eac4984917922e236a1e2c26304ce0f1435787f4926f17c44518874926300f40a9492d808e03721a7c107069e0d12494c0030621249e46e81f50b19248e35586ba9243235c0bc890902f5247e085891b838a069a48cc10f067d09e613c88ec839b07340d345898f2e162231dc63b11b5011602288d2922f198c21346998f7e228443a463b8cc618ea2c8c089053d0656451868883272c5c58c8193032a0c3a29cc53f0b21023e0a9808f0d3114d6469853512de14e2048c1a7012206aa463c8dd03de0942274c0cb061d1226471840909d1016602c848911bd20de0f8833c8f0f01cc03581a487ff238c1ff83330f0e15a21ffc8e3081e1af41ff819708a91e1e22a87868e6f115c42646b591ae04740c081788a03238428086b48773220458288d711aa2bc40c483b9161a2c82329c653106d11164638736883f107c4638444860b231c18246ed91021bb2224c74f089110ce3a7843289f3220418484f9171110de3a784368e431d3c39043c191020f0248ac881077109fe184888104fd0ede44083b6884b0c243a78881084a31ca1ecc8810e9e0c241ec4007861222043a78006887f2204184843e88a3220418484508acb0c243a788810ac90f9e18488810e9e0f9c62745f5861222042fa454d91020c242a649118612220427c8b82887322041848438884722041848422882f2204184841686ff2204184837e8deb002c37a46f380161bca36fc8810e9e0c2436f46e18ca61b82206c65308191bae32986ea889f194c22744ed8ca613b239dc41f0e751ce620f87388897231c225444d918e32ac226490f883e338a30ec41f19c900be0a9802f02b116be30e88da8b2f20a441688ee8b27234c09384790b2511be46a85af08de172c2cb4905862212fc35187fa841b17b42f788d70cc6161c106830d02620ea2481c26f062623b247fc6690c7d165e4bd859691fb235401e81c50ef109ee619827b186923ee5b481bd16d523e6422882291ef0874111830a91eb238c2f888a50d1123ce2f888d891e313143a648eb91b2228c2c3861491d32a542a38a9291cf236c2f888db0cca18ca472c3091102108c28584390ce22c12137c26f04e223b2468c7970f01233e22981ff04d10a5e0fb8297011a1542466c1171199221e20a8886919b00f41d8815c9197190461388c5980e3042461cc3d187e190460386d48567134c32c84e511890a6614c82b30ff91bc62ba84528017220437888cb16062324461800a91970f0400548c983122bba20fccd90fa2336a184c8c9061211c420f48c991aa237420f80410611231e65782f7195923166bc83d091870ee41db48c1877a0e8245fc67115e122f646a8031074e22ee08b81528bab235c2bd85d50b811e260c0878891730c3423f838e8427084c3fe48b785d60b82424c84911ad013602688b580620f6a097c12f0a6104ce29b81330a6122ce2a1854511dd22c6469853f098214ea280c96d0a0122be469831108f6164a44fc8d30a7e130429b489d877e0e8244bc6ad10011e3e10086b285ef1e3c17b88dc8f1f1e3c4704895806a0f6a267c8d3099a133a2ddc5bb11ad084e10987f491270264187489191ae171c2bd83e0848b171c188419d8e9209143a9819d0621223e26687489117346468d84d519fa340a443c08b10d1064658b819116310e665b4862916d50e363388b050bc90dfe1c6837f0731221661e88839822309a2eccb170bb22c620c4cb1703122c6241dc83b11bd074e0e988d891032ae408c8ab690fb235c2be87fd040a170243cccf11a0507e60fb88cb03f1216e42d88d690b3235c1d4858710b121c659f8b4690df235c46c857b0b820794275486d91ae23642bd861503ca1702435c19b062121a608b81a68c5b2da43168b6a8ab7320c2ad8c8490c7045c1a241e18c2607843064861845e08a4185485f962e175458c474f979a07dc5e741d3898a1d3c0e98612906b0dd441a485d8ea606743a4455f8abe157242dc587108a0ea442cc1350b81215e2ae830c8eab0c4423086a10ea9215663d8c9090a701443c8420384061aca122c8df0d421d4c12286b0909f2064230874e903325cc2628818909b0bac16b4849908a0ea2423cd071a3120ee35688430d61) (ReplayFast.packedGroup 6 0x28c6471839107160e5c1c983cd022e102c517834912b60e5446f8a31146e0d2c51d83af0d7a072432581971472054a51dc3bf11ae198c31e4a39806a11aa51bc8ab0f7a28d635687fe9463238c2f989a907ee0fe419c829305220d2c23a830b020e1ef41cd83e2872b0e441c58395072e0e4c1e684211182235c2c387bd1321247616b891d05bd27062be8809132123363a789c08d4f0e2c1c888e30d4e237c51888cd145d28ce02082f704910436086810694631f34104839707260e441ca838b1182108446b88d9129722ac4ef402d806a02ec01643db806a0f6a353c6c701fe238c1c8838b0d4e252c517c11708160cfa468c67705a91fb63c288d087cf237417787ec87b3285c50e8a5507b21b5c37783e68567287c37582b2945b285c52a8b3f16a613e204bc8d50222056c04b81ac94572dd459f868c8d871b0c1f54a2791aa00f45134a298f9619e2513c8d5021a28961d881529447032c04d830e9443114c3d246ef983a1bbc60f4a1f9ac222b46b14a1d98922874624870718952876470828b18951bce50b8b390de525ae5b1896a927324e446f4a1b91c61f2c3454a19837a06e41874a17965a2cbc2f9c8db0be6236250ac8e3086a0a1c244492b868e24ac1a14a0785de281a509c25904a124ee01d8273127528464aa8d06941f1b14365830c80670bd4019420f8286083a367c6cf089111c60fa8a0e808311c402088d4941f10241a34a0d881606b24a4c31d0816218a16dc2dd12920b6a505c77302261a5a504c2ff01620b62503c2ff01620b724cdc74d13361d2a4c2c71f0e2a1c0c4c282dc86cb0d944764a0594aa234c53e88e90845105e20b8a549407196c6154863874e218a4e5c453036609ba20bc41706fe23a453f499f8c9611024c8c7fb13221ff2440c145028e11aa402c143028211aa027c8d90ce62012015c02b009e09323a7c2e5139516d661985b51869175e1f58b73170d0c262c3880080e30a6c03882a2860b1cec18288810e9e0c242eb8ca287d71cec1f544498e761122200c73b08011c4639d871087af1cec1eb43d98e760f62003c73b000d0f9e39d83e69167228c4ef45b791ba0a1c17385b687b702ec02583da90e3236c459865108811f6e08a8379068903965bb896b0c4221c2069c0e501a60d122dfc3b30fb61f4419f447d91ae11f42df486f9156132c3a4475991b221bc4b9886c8bb72c5c2ed8b188d431a843ac84fe8dfb30cc37e8c34902f205c33988d2880f101c1be47b78fea267c3fb463b8bba18ea30cc6730b0e1862326cd0f1a2220543db46438c8619344774a0188fa172c2de457b8af6213a231c46311c127fe0028310929b021c064475388c21d4c2628496812b02541a34463929a118a4fec8db0be2265a489c47f1225276e470875913b527ee25f86a50ffd27e646f83c900a6097a4fbc97b13eb193c18749f38b0a15724f8c3cd0716208a4f7c7cb103527b6471871f0d11187620c84090d15152e47187c50c390d8e2a583628e772e540e48b92876f1cec1db893516190ede1db8b24926b2c5c58c8b05126a2c0a3dbcd0f0f6e34421e6c3cd1086237a4f5c14f062127a635384810619279e2668132932f236c331842683fb07f4359404d8286013243ac8df00a60bfc12f4187830e060c47644c78f8a131c43a468189661a023a4c749132e1d2a021c8dd05ce07d402149e595e217dc46a8b211646062458185e49313085c4c449e391ae121448945c78cca14da2d6c6650c7d091642282450b8915be46a85c70ade16b24f0c79b02960b6202cc1ad12f6025c229405580b2015446949df8b0e21143fa466191a619842a1853a93bb0f4c1ea49db8d2a14023a9c46106221a943a949cb85da23b24c4c2e705bd244e46b86730751133e46987a3099d1ce60d68913035d1876385861c8df32da40dc8b6a8543238415089130545187643f861c8d071be45a98b608a331b4c40e41a38a32068c28b461d91c61a0c4c48686888b111430e444d889a1872219c44d0e710fae1f5843287830f04592473b876e2c9a30ec61d0e75270e30e8cf688870c146448ca2886f10dc3a784431835243e21b8c168cb710dc60a4305860a243a225cca708950f3642283cd11ad07260e4865b11a90f1625483c48ad716642b549a7802a272a4a5c1011295089636982248faf040c3eb857303ee1aea466c10113851dbe47084150edd1e263c488d48b2704942c947d5838a2332026c0af009912c63e084b08ebf0e941d985c8865304ec3ea4227844e1d7a115c22b065124a602589a6851b0cb414647b7871224a23d2c7b711b91c2638487a48bef1bb42fb49d98da61b441864685914a1a124ebc6b306152756471856907ed274e028825e93a3069408b88d486530ca43c749cf994a112a4e6c4850aa9177e3e887cb07ed15ae18685810bbe15aa4e5c77b0f1d1df63be830a93931c0c471456b8ad615724e3c7cb11c527161098310938703fc38086ab1295270613782508b7f172c2df49bf8d4a216c188490986460c94185446988d20e3a170c2ff05c1036e46980db121203724dec4450e7126ee46d86630da626b24d3c0af027a22d2485c4230872142c0c48b02890f269c31888e080b3016424388d681bf234c06d890b01bd26e60328069035526de3de88430f5526d664689b3921e328418249b191b6110431a898711b1)))) (q (q (ReplayFast.packedGroup 6 0x179c25c4ac596e61b0a3f5c2871559179e2f388dc8a031fac3f48500958731bc63b469588c212fc34a83108b27234c093859289f313e41f545e791b623541e68a5f11ae2364331885b1156179c106881a9583102c55fc90907ed092646e83cd10360ec407e8248913f234c26688ab113e14dc09984bf13221ffc2bf8abd8d4a14e255dcc6518de31da43ecc6f18f5137e43e8a528987130c26f4ab9881211542ef4869881621a233ac67500112ade4848a2e8d6f1d7435b4ab58a16188a279c12909e52ace4848a8095630a1c4c44a4588fe15524efc78514891ae645586ab0f9a277a34ac6a50d2a1ae2480c15912021a5a513c3b90d3127964f286988c7b30fc51d40778d2618f403b8a26955f198c2134aad85ce0b7244ac8f71129061629c851c81e32a540788a9281eb061403740f381e603d22f3c8d911ae198c2c385e6955718845aa45e39a1e344427a8389070e178a003c4ad000d2aa612b824e954f00d41264905825a049c0958904954b1b244d04a278392289a319c6650c65255e4e18d0686870d0c4ab833c943b302446e88df183e190452a4535986630d437e8a1c8a2f11ec29a414d829a145a551c21711bd2a8646b8b050312114254fcaf111aa235c582818914f52a0e4d0881f07662a0a54ec42701622672512c8d5007a289207dc0fb01f12a6e0dc813895332e2c20048af8bba192431c4509915e14e42844a97885a0bb40e34a91935219942134a8f862e15b44ad4a0d822e2832546c6631352109a545c6d113752a262cc8822950f2c8434c4247848e09224d0c81f1342206a542c26d118d2a0e18b8a2e885710ac58c4a818762256a12acc3d1475091e12a824694f717942854a01832e06641854925940234420d5c5f1084d06a60d48925035529e62858b4894ef1dcc0aa45bf8b7e207a514c50b0d1927be33184270bda17bc28786048973235c46c866311c612e44f7453b9452238a260c4c10a7529d66098c26918730f451d8c629167230c51d44b991b2238c3e588d7116608244518587097216aa539c859138912e625c81310aa929c64b8800512bd29be088845292f32d244bc4a6d8be62364535c8db1457198c21342b392aa353c15945e78bce235a4bccb5312f22d745154a6798ee26d2532cb8707d501f603e869a94c7237401d8273049923b653488d314fa23a421f42b39a0e346427682b281eb03d4476424f849e2372466c8dd042e2332483c6af04cd071e0e3840684a3221451d424f84a2241c1274899905a165c27188990ff9298620581170762242419f49c590fa271252fc7d10f7a211e1d88a2e8ca71cf44aa88470ca528061c38389061d1eae46b86631121089e3e287aa815f280446b404b809602bc1134a5d89020e3a48cc7bd1231296e2bf88150fed29662618496923321fc49b46d788162462003c00707b21b5c1bec641180d0bce179837c94af100c35e4a558daa1b5a529c8ab11ae26fc4ef44f3820a118426184f294a3237417782488d471a9435149b1821e041a2b7c8d5105e15ba1cac9b1072a235432588da949f052c3cd861e94830f7c46b831108f2077a509c91d1426205c46f46a390261fda34fc6a30df61a7a282c6a50a0923c63ae88f08d0317bc34049db86aa12fa1e2ca41078925a64c089688a372c0c4ed88d6829b053428d4885983e237c46e8c090c822212526c035112a058c34b4a4b8d5a252a340c4cb0d01292611f815493b717d44ed4a4788c212dc2b34a1989060e3a3a8c6ff109d1a462f685ef0ae626a42cc80c285ef0bdc3c282d881871a443a840c181860302435c1971485179e43685e7042621ac30649db8a1622fc47248c3983e237c6098c27118500263d380088fdb1bfc3f64969824e04ac27e48af913e22ba060c0c102a51aee34886a90d75118e4ed8462812f072432580968a7704ac09485390a7625a444f497196d228645b545938a72164c23c89710a7529164ec84778f361e02234c47708d20c3227ec4bf0ffe13f4351857f0621290e085810694830d542294a3f91560f8a51ec57f09f9203647182871019284e50982de946328c41864a1f90260c4250ec6fb06210e561ca88da942f1ab450b402b952603ac015830e942f1e8c485c4cd11561d222a7c65909c90e561ca87030a9d239650b8a5512150c1650e8a1714aa0c1239dca1714aa2392329ca1f0ca51b5e50e86d689f3295450b84f88e5b287439644ef943a13ba13fca5504fd109650e8a55142e1cec212400794aa285c003443f94aa285c21f445194aa285c2284565943a285c52a873b0ac917d652a85f48a9b295450b854c9223295450b89108873295450b843888472954211437f94aa0dfa285ca170a151bd650b86f48017285c0058b3b16a11b7e50e8a1714aa1cec36f44d3943e134a272ca1f09c928ee50e8c529473285c59c4699942e2cda343ca1d18a9060e0e0818302b1153e1ca811707220e2c2a7838b072a0e44517887f14721a622a7c7cb11421a1c2a78419067d28e62f888d8946717e42fd8573104d1fb636487ec92b7045c20583488977237432484bb1466055a353c8d30cca14e42848536872b238c353829507220e2c1c988d9072a256c46f4a318a1e16143fa495b91c60f3408b840b145e0ebc1a4834b12b628da353c6a711b228c446e439591b20e441c58117081628bc1a4895b0729) (ReplayFast.packedGroup 6 0x228c46b8587097a23ac42c819b040d19ae316856391f610aa21ec2ef1239086e46e821b154d104e22b8562845308a43354213838a22ea103c7fd0426081c18842f388260bca1e8c43d07a11fbe35787ee86970e541a546c38d862aac27c487d890a05fa3f4c3a91351164e09285928fcb04bc52e47d7991a112a1ccc39909591f2605882e08f8f235c3348a448f87243c61547c1991e112a3c7c78f11ad0ea646b866308fe0ea23c9c67705c11ade25b86b68d3321fc34c45d191ae161c42c85c10ba20c42299ca950a662a4a3c7c30d0906198c1d4478d811e0c3a1f3c8dd04420f9a3c5c5870425111e4508a34885310a422346598b0e19623a6c96912091cb62be87f68ba317442e988ee89bb20344ac84dc8e4325641fb4711842e0b82061c7c701851aee1bf85e48d4331042e3469198de1b622bbc2870ac70b9c48e44dd850e1372284c8d70ae61b9435d434d8836295a1a5c34b0f8a236c43f894511b10d2e46a88db069a0f340028509000a0f2446b8a6d11ba0d2c46a450991be236446987a30d022a0c33284cd0d4215cc28485018f9217b42b185770ab9133e46984850ce6133a1a6c8d911aa0d3400288db0e42237c3f688dd079a1a043888a8311ae03f4366857300d62a243488351105a20a4213846b0cba199c48e85fd05ce1402390c00511aa0f2446b88dd14da0d2a1a6c39306991a663df89368cb322ac35687b680df011c037460b98fa3242303cb3f16a6027a2ccc8a90fc913fe356886e8807106c20183f8869b236c1a686490c6a177446c434d91b225441e688d5000a2a0c07e88dd0de6236c1a686810cb21b3436385730d2216645488a8906a2109c4c688d3105a20a433386770bfa0cb435986af09fe1e4c2cb888911361d3430586070aba1f7c1b8465991aa162c1e68005150603f446f83c911ae29b434c44c7939606c4137434d91b2236c4a888dd079a001446a86f30e421c4446b8a8301fa1b3436384c711aa0c5c1d88a81022e0d2c1a686590332065c4eb472191aa001446d88dd11be0f2446b866314da109c2f8834a898f21fc45284c68e23198c54184270d9a1a421a5c3171502102c1a583f88d3323741d88a630d311bce18b8846885710ac58b46bb8b02155234cc117081625ec547468788d61822335c2910f1d01de2f980768cb3235409e8a4c88d303b423442f78f0a0bda260c4c111a510de388843687af0f5c21b463b8e221c82269c3d70e4110f6269843c8853134c21446338d0e1cb2301c68718d1171e3438c6687830f0451c43b7876e28e2200cb8d080116c659186988a1314244694575951a236a2a6ca9111b513964ec88b889c718cc46d44df915e236a268c7c10d75030e38080c2897724ec46e40338066237225cc5c711a5112636889ba87d700444d343dd82021f5a1edc3b5152d0d8e3c5836287970ecc4f843b98c76236a1c3c5ed0f86161427d438580ea288a178c8d70906198c424425791b217bc26586630969091e45584de830b02c44ce863883072364266893e82e3102c1fb400591aa237400287cb14be238a002c00511b623d446c406b844601aa0b7c585147d039e3328132800b00141e6881a812702e403ec09300f9001646d80050d5a0f3436686c701ce2362085c78d1331039e455816e81bf04f409d830a813f2444224400591aa2374002803d11be0bbc1d88246813b085c1778a0712a22822002c3cd000a206a035c13d07b5001646f818309720eec1e583cd000a01ac46c400591b2235446e83b10816045c19e8a97042e298c2c58779008200d453081990c9e28344bd81a701ce0c3c229808d00ba017c4668005070e093c04f809d13220bc406f857f030901ae1e688db097201ac58288df07960eec5348417153e060c1dc869916922cfc4bc88dd0c82307c6048af1122a0edc51c8b4d12d62e34200865b1856310434386f30d061c4439087290e5a05c464c89191a9e22ac2b088d5031233f43188d210762208c54b825702160f3446d84b911ba1a04411882d1052162c4558665099a00243f487e10ef226443ff80410afe161435286ab0a720c340ab81310c8a14f42fe87950b2e0dc43018426821729fc3f089910ffe15fc35284ad145a0fac4428a3b18d221f43998c91139e113439e86e109a6042c272865909da346468389c3136632345a9854d0892287455d417182e2208a12cc6510c8a138a12bcb6916d606fc0da88cc830723640c188da8493249468741838c92177431a41718da61b4434089a913b227cc2c287df132105be3408a3080d712e446e88fd00d5053e364881a80d70f3440d806b11be292c46c410b9af20f42035c06b14962362035c4b9030601ac46e84b901fa059c0b8816b11b60f342f385b111b101ae46c84bb09a212e446d83cd0b0e264435c86631156235407e824f04b2095c4e0816702de05c40b588dd076223e453682490b1600d40ad85750216114c235835514260b7425f8a8d0882164c09886450cee1714359814f07ba26e403580d7099a002429e87951131060e46a88dd07620eec1e5816b079a045c2058a9703060cf4466838511b2161c4c845b18cc6252c2d889068bcf08f452445b182960bfc44f44d18da226ec46c44bb81fa12ea17bc2f109a20bda25dc3cd11b6237432484b911aa0ec447c84bb105a110433585b10a92264225cc8db079a)) (q (ReplayFast.packedGroup 6 0x2072163c9690e0a2352140c7150f2e1b2c140878085731f2c155c84310350a0646e86cb11b61c8411086470d5a1e5c3e58843104e0ecc1c780550906235c37b88430f96209c16383b311ba08843cb8715027e0a0411088db11b2272c47a428190760a0415588d911b61c5447a85f1092624dc21a842703b219741b088ef0572111a37bc8d511b2192c118438f91ba10ec37b838f04ea21d2390c7cb1086206a1b0c8d7077e22741b083d48d2326cc3488c8e825f133409740cb886a08b406540c38d8e030a1fdc8e30e420fea480c84311bd068e331850282af055c0d189ea91cb25a446a40cb850e2402054c0a901960cf2020c04111b9221e0e288868fb704fc44e451b882e146a39dc73b11ca23521bcc7db127a0de20b8c17111c5219631688d888cf102c23388e287830f0458b83b7122a2bc45778933163119ee324867a842b085443246c38d8613e2202c217080925e637f89de923327bc46d45ad8be216b2150c2a111b910e621c8978812f192404b48d1955e236a342c7cb0d0921ce48c88e28dc72b0447145098dc61422234c0ff08d106460cc819090a719244c341538c96054a13bc27711b50f3e1e788d28e0b086446844dd89ba238a1a6c34d11c51ade35b88e08d3f1a7c46f44038806238a373c87311c5079e10a81e68b1b163446a452983b214a2196c14b0dcd08c64ca88da845f08bc429404d84620132114c32d04511a063828680855b0ab464149fb91ba0b9c3bf407380e602244a749f1886a08842bb401d803a00640c648938046007c0c64767807a1d9a446c34511260562030c05f00c206a22ffc1170bfd219e46e803b111921960f48aa90f3117fe1d885fe8eeb1dd446a44758be6106443283f68897112c6468c8f0c62316c36c40fb81f623821fac5f308ea219c1fa496b92d6238a447c8ab111d223613987a491130d6c33f476991122234477451b8a361da24ceca011339275e099831084d3237c133890d04d1274647081f50a2907b64718a011019059e20a81ed02cd272e21a82e9863a201a171c2e905c6061a156cc85090e0ab24ddc12b024e21144fd45a191a611fc2d048c7827e235233dc64b012e19ea449c02f112521d6020824a8edf09bc13142a191c207bc46380ad815a0a822c8c8e103ea1dba208c0d1019103ee0f4829a81f3237c1168410808b236c515842703b2199402240f781f203ec07b856c835706ac46d4411878621d2157c8e108220abc2c846fd85fe1bf24c1c4411306109a40ec81d103d26e64978174936f22ac2628748934f20bc46a803d11b9250e46f83c900a6250c4fc438d871a2792237c8d50c9611ba4d1c8e30e2a0c4c4d188f4933b065446c485d8f2e2284356871510b9079e10081e69333114c0dd80890351248642186c9103523ce0ec88db11e6109a3b4cb0311ae2354577867114f51d863b0876911dd10fe3de8998873310fc1cc86ce893f0c3c0f8849e873b07ac1ce452b8d5a237a0e8c79b093105360a681d080b7016c29542978f0a0a5a03ac08900ea06a23c4c8d70ee60c3c08e89208cf71eb4187406d80da01d20dfc67b037d163609f87888ae301c42c644938cce124a0b3c1170ae105960b3816504bd250e4a18260903b269440e4999908a208a4a7c8e1129e0a7203ac8e100ea253c4cc438d8dda235c5828b0d071903965a388d916c6039232cc8510cb1266603a806d053926360e485f30c691e261d38788854b07d41524979882e1bb45868a8712f1240617587c89153238c205831707ed12be25783108d871144361409f96aa027a34dc90111a9058e0b188a885f7020448d419386060bec0c34191801a1154042869a831b2c5c58c819311aa19c446b8191031914a6252852901a9261e0e4864b13a1065647185f10329054e46a81c9022e054a4b5c5f10d1117a62f985e90351084e10988d4917b23540e288bc8a170a1c4f644f9882e1bb45868a870bca142c4bc8b3f16a613e2407c019003600742cf442f82960bfc40743a3841e0eac1d04379822a0de41a042f3874610bc0e582f29237045c48d49698c96265446c44778dfe11da04ac095067d259613180a304bd1b9e35786e704bd1c2e23587248d331c2c34c495989de1cc249fc4b312c924ee41f8642880b0bbc23587c8837709b413981ba84f3075c20242778cca24ea0dfc04d061506d65b48b6b037e25c40da827704f124ee2f78426898f1a4c16b41bb8376131a492c65d0bf92466500817091e322ac47849138d5e1ab443a450588c21414188491191b226a40c1450d8a1a052c16f4685908628ca189c8e30be21a120c6c18d061d0be617c83128093012413146fd8cee0b720a3c1470df9241e2c2855c837706ec0db830e920b065c194438d871a232454346118c1e18444c388d880f7066403d47b58f6a0c4247cc6c9136d14c602a80530a6123b60e180c891d71abc356826491a30eac210438d8bee2a1c1c685b0879f19941e7472585fe234237ec1450615063e3e289448317062c0c7830e8df7307446f87290e4a30cc61a86fd18561bec32d895f119b2dcc20048bb8fa2206a3fdc7ff13021fea45cc1b1027122be4bd830e8f631ec446c48a982c2036244dc8e30be2228c50d4899988218ca442ca6911a629f447688e90c431b3c3108606887f181c21f86210d9d16fe2df881a897b244c46b420791b2) (q (ReplayFast.packedGroup 6 0x16c449a85e492df052c35f895105b1127e266896e8917122c24f435f86be235a51dc797033928e621a8a1293cb00e43d249df956a24f439d45f591a629f447485f493bb21fc3818936938b014c2aa45038c96140a4d7c36b04bd260e230899a92df1e8c3a447838bca28a238bc7170f0524f65a98a288c1b2364331860c86830d1449e8340921f236c2f8842688e311c404a84e886ff0dfc54385b1126a1aea37ac5f714f22bc43388a3915dd134e37a84d280e723842138441130617cc0e4807284ff0f0413f45c79886171a301cc430c0518ce621863291cb31043014723921e1c8a3c7c90f1859196e32d872288032dd4200473b96ea29921dbc3b71695002e1db800a8c471cec311468d8e761a322fbc73b1691105e20b85f68ddb105c376437f86fe17da10ac21511b905ee18a817a8d8717bc2f6878e8c2b185446d443988721b0a453c7cd11c90f4e42283d2828b051451d40af815e235a3e4c2170f9105060a088a68d7b1af44714923908a277248aca8511b9243617f89de88d303bc2344195832a238a482c011135d16ce007890c89bf1e6c4b7878089a71a0c48283d687731b341dc43c186fe1bb21dcc4810b650e365bf84d30782002c49188d90d062d2c59f838d11b6199426f438d94fe0dfc4f283b907190f0646d83b7078224543768b0515e20dfc53f86690c96110230cc4cd1156186230dc1f10c35248e0058b4d0d0506563e5819488f317b42f78a2c848b11e4122491f91c20a1c2c848c78832102c373445192d2231a04fc451013d0646009819091cb1b1c49143d387a60f3446b8175125e27722c1c6630355126e10b87ea826b235c24d85830b8204d44e2429d83e602a414e482b85de088416c4233828220141194807900e23920cec13703391b5e045840f0dad1fd63ef88968e1f237447081f5050e15c236bc197123d188619286d6813f188404f403391ba07d40194473844211ca17dc015001a280417d46579056195a30ec7cb0be2106430e89370e1e238206dc9930b4e036a1a3c84310021fd41bd8346948b0f343fd4a4381560cfa4f1c9e311ad039e46980e68a0f1c042834a3b8212046c19981068f1b23540f783ab0f1910ee469847f0cd2204209bc137087528e60c488d68e3f0e6c08f8a3f11b11b5638f88e28c7b095431e86ef0da91f2617787c8946b00742ed8a708b23238417a85908d6323843588a009467040407688db0c2926be00a89ae9373066450089af83d6298228ac8e1010a14524bec8db1352138a4a6c221086a0e82453c333148511f646d89ae815f02bc4be847c8f73191445386508c5318a446c43d5852a1c0c1fb435f93720f521aec35d06bd0df660f88df0e461ca41be865a8a5f07c4187435f86be097a296c52d0a5e15520a4c14902a11ac617a87b88b97038c01b80c881f3238443f80f88aa31f142e444e791be0bfc35840e181c2253207cc5cb0aa1028e46f80f9045a0bfc02980a309cd029e46e803d07560bbc11080a6928f235c5818671127d24160728a988abb17b42ae48ef8832103c44d451b8a361a320abc78502ad1946322865111dd209e42288269113222415647618ec2320a3c1c6ad128d0a3e470828f0f050cbe19789048e4f06040888a9a898f0bac26342ab91c60fdc3e8831d05551af620583170d791c8e39187270dde30aa4f1c85113c5179620b85e48a7b13343d1853c8d0f01ac34342338466187a4c5c6ff131524fe5868a86866f0bfc32c88de85830cdc68742bb8f0a24fa13ec2c104fa0aec4774a2d93b2143c3b64a2b843e1aca4d2c7f9134a1fda427c8db0cca18e2097c0ff11a619cc272879b025d0fd633984cd07e920fe0788a708ffb1e5c42745d38f7a21143fe457d8afa20fc2e985c49447046c0be4a07960a235c46a8af1140d1a2e2f8868a861321141844a1b897e1fea509c82f1045275e2308a5906211ac646f820113f1042e328810a8c8f192c31f41cf91a6133433281ce826f04dc35841cf932a1e6c0e789d683c3236433284cd03c109962bf88090f7a1fe2024c8df08a60f24024864683ff114c0ff8264898712dc26148eb879a23aa453c5970cad1ee6470808b081e03ea2a2c6c90f7114de46985450f2a14da408c81111a519be0f7824e8013229c3378841001127761e689dc8ec31d846424a07831213e24e0c84513812736191859c857315cc15c489d9086053a050c07f02b9009e050802706151db6422881a8ebb273446b417b874a227204cc8dd05ea00f43b640838132020c0bd453f874a0e541d044c38a7e1d7426149ef8256049c09688ab0a0927ae381870702e122364bd888c93bf234c0a584cd0971138620484e103ea202c1a448cf864e233a4d6c8dd0756086425d45258a4a236a486c10f002e2804205897a8ecf234c3d183ce8c2b198c4d644eb8ece23520cdc615033618321fac4eb07ea183a2e5c1f707cd117646b84790b961172396c8150e5905ee46b817b121a05f20e8c4cd115607424d9c9b30da620724d9c50f1045265646984cd0f36199429b498785b224ce0a5890a9043210c2b988208cff19fc00182ac919f0eac467492991b2235c25a84c51156161c3ac8859062212fc3528800919f0864460487584420e8a390c23512511bde199846a82270604089815c8d970a1c4704647919e0c3a1c7c8d7108a0f7a1b0c3b3074a) (ReplayFast.packedGroup 6 0x1dfa012c8db102a274c2f988e1082a237c46b88d511ba07d401288e113a617cc40a8a14804b212c012814f0d921f4440f82cd0555009647088d711be17cc46a88dd03ea238c1738515004a009c484833912322362013c8e111be235446e81f511c60a1c173884b082a17240ee83fd0ae617bc46c402591c2235c46f88dd03ea0b9c28a88e3050e212c325841507ee0b443718325064619dc013802511a60b7c3d284850cd2052c34f817f03bd0ff647081f505ce1454143841507fa16fc2b8810f11ed20564e988db0be22362241c48312c116de40a888885a3238c47085b7082a0aae471828705550b3647082e7059a0b442b849d391ae236c46c8663084d145647082890a29251e46c8a6b11ad218659f86cf107e027a335cb5316ba23642eb866b13bd1806376894686370c6c1e4831910c2274a2e4c5c90c0215c2445cd21111525de3e7816e927f076429845c588fe166c2e248c99192105a389cd2109d9074638981d08dd7102455f444f889e1bac5284571905e0ecc2b8481593ce1b62206cce9081916663338598854b1024152448b8762122a1c4cc6305670acc6878d1107121cd44de8c771482273c5088745056628dc68883d1102a267c33f8a5891eb1f4418b88f48d0731bc341417b8d5a05ea464c8c9127d19364cf864d12ed29464cf842885671cd463b89bd14820aca13fc37f119209fa159c73d139e0aca206ccf10819194e3988855137a194a445ca371a32222c214475588b21d52445c4ed133d10366748a51111613b44cf8429081a25563a2895509aa33f252cc9b509da33c444549c399e22942341c73518ee26f4341873d139e1b8450883d11a3213b42a743058aca323c1824443991a110a3a1c9c30e85295e4e18d0892ab25543a14a5192aa3422520cc7d19251cd663d87348d0731ec649400b80161a0a370cd4d0dc1153e6a6854e946f353c37046eb9a9e1baa4cfcd4f0a9d1ee63de87b880e701cc46d485d90ba238a1a3c50f068d225600688948e6f004c39b41a38346236a465c8cb11c109e62188278825f267c46d40ed81da03bc0974145832e05122c1c58311b5188e2fb86228283065c0a044698d9a11a22fbc4170bed1f9636687e488f7199423d43618ebe0d84366850e802b088c00a427f84fe2a1a511c845104520e63de88291072209250fc4ef0e6500fe01f87749417140418649ff80aa0f3a29ec2171559143646e88d50762287c286447b88f6150429e466f91ba0b9c33745db846e09aa2ecc68d15891436505830e82ff234c286817e831b17642ed818c85db0bb421682de8f1709bc3d24553908a1e2a0c0ca950aa62a4a09dc13b0301185e3de861693f3212c4d043dd843a27e200ac01507b927e601e83b103d629424f9c1110ee9279e0928a548c532dac3148b688043008c01082e2824b04140928534825b04ac096853493cb006400d82e293bb3024387418d93fe0632358c8e1032e11543584653939e353c32949c58b2e20922dac9e711a50efe1df83270b6926964218a368e2f22ac26587168b6b04fc2da494d862e22041df83a5129925fe035846a8c7b12fc18445dd83360c4219ac63d18c50b0668782c104920cd403841e38d5a210c3ff81e307c5104e46e821704e62792181c30311c10ba6116843505d1094e4bf85dd11b102564708409076207d4173836f1196085c04a845308e200ec1294015802e005447b84128c070954301436986d227e24bfc6490c691b1611086c492030bfc24d48e7851a1bf2181c8dd05ce07d4465836f008625fc1274279883a0c0c13c43d3934a0e6c1e948cb83ea1024038488f86f60d02387cc110e1d21764dc8170851f0c7446e83a5051d1f4e38088a6851f0884147471b94f22ad2387c78f148106060c08a228e1303ac187436f91c207d420482a2853723840fa840905350da61b4836f06bd1b1607e82171202206a354c8f713f50a7614e88e08d2f2354185820f1179187620a82a48bd71efc4ee40a1822202822e3c28705ce1c42268c6a11196171a255cb3f13bd0b3e1678c98893b01544e243dd91c6280426e434793e60c3207fc0ff11ce2362147c8dd11c21024173870e82f71e8c44740ff91ba236c46c8a5701fe0c7446f86a9086a234c38d83dd10861b1c1d287d3114617c430e87af068e1a5c2bf8a3a81ff03fc46c4147982617aa07fc147020603fc24e414791be05ec46e814713e2239c469417b91c21b1c268414791be1c2447088dd05ce040c07f84ab0962295c000817b051e051a0bdc8df0f2e217435488dd04421b1452b87d3086a210c09b84bf02f6111a52bc8db11ae2364331890e947728ec46f469793e2088429f88e080ff0e9c517407980fe01e434b4a4d91a61e6c4f3c66513cd29263468a2901d610aa3d6c0210046237c10b82ff009107f6185845703f9140e28188da887b088421e46ef91aa04fc1d587ac8b6b0eac4a645358a6a237432088de85c716d446e42a991c61c6c47a429f91321bbc319418791c2061c17182a9053d1cde05a8736928f105c4a38af093cb0bbc4f24a418d42171c377c6ef184d186e46e826d0c35093646e826f0499287e46e826d03e2093249ac8d70cd229022fec5fd06e1139e46f8017002a21842734315862a24aa2b3c8e10702159a3fbc5f303b2109a396c7f70e5a287a2d8c7d1062e05ba20bc417150e))))) (q (q (q (ReplayFast.packedGroup 6 0x45c3318587081629ac53688450b8208342c5897b0b1e10d42df88bb03e227d41a2428991b6198c3258440840f23840fa82e70bfe1454336418191ae160c46c416791b217c446b88d90cc6081a005c3b70015056667e8ce913ba0e22096c1c90c960562010ca7f0042234a078c2e70a2900b6078812d005a28542f98946805b0054078812d005a235c29088d5045a0e9c08b88db082a23744d689fb03ea17fc173866d067a0a24042861d070a214c2f4867c805b235c01688db0c9618dc33188d8805b03c409688d511a6005446e85ff064208640b382e7005a0a243c9402d82ce083c2ff802d0cd904b60c0829911ae04b446c867301e2005446d82ab074e238c18e822d1182050c402885d11b90aae46a864b0881060e2f981828533235c422812d11b623641d485870d7222ac488419b91aa045c446412d91b211f40788181002a235c46a812d074e238c18e822d118229b440288a8825b060447180f1063a235403f81f711c204b43c286ff0d6e236c46b8949108a23643318587115621642e086a30e5a0c440f287590c2208343a3898a825b2dfc46e88d711aa06044718015108a234c17f8c9918b229a43768b3f076e18040728a9909a62d1c5818af10bca19ac39184ef19fa236c20588e119d22364331858710b6127463786310d021cc42e489bd0336277439e8855139e284468c844f1a2a340c67889b518ee09446314021824e001e59f8a6914aa0084096835b0df2001a0c0c8d70b062362078c0f111b504d612882aa81e323641fe80f1030203c400a88dd11ae0ff409a418191c60a1c46984cd11c6102c46b85871156095c30682990be60fea0abc66314da07d442283d50c8e17bc23c89b3067208941d98621157104d647182870b8e02ec05c8a6d0dd503c625188d707fa236433182e314da23843f6801505fe237410b88450b0e127407883d90d7903c646c88d70cc6211400a8587093a170442d88ab18b229a43768b3f076e1804072800b181218ec46e864111c20b8c3f68c1f0e5213bc37f82ff16a61a0431883fd11c6102c6908ce919fa31bc09a819b01e21cc450186a110aa10cc39e8a370852267c2768d1914221f5c63b8c6304a20604325838f1366135c2e687531062166c246846502ad128e46c88e111ae198c4698593099a235c33188450b0e22ac1d485c10c1e24440f284610a0d0f661b389ae85c72dfc46c88d70cc6211400a8587093a216c42488ab05fe237410b88e10d02316453486ed167e0edc30080e50016302431d83fd11c6102c6908a990cb613bc171831707b229b446b43d98d7a27ac1ab836706d60d0412f81170dd215ec46a40f1967e29a43008b4716ba1bb41db80e5119a03c4314862d0a0a29fa171c8d70cc621142c3849d10b6326417f88dd0c62190460488e3081633a467e85c9183e280c3508c6f0336194a14cc8d7108a198c2c385c111561ae446984cd097a002429b89a90a1e186453982990c56194447f41358dfe22ac46b88450d02198c25e897909e6143c09a419b842e161c27a85e304e6099c357894b0fa2066a010cb3f14aa00844f282e312e20f62243c6a109a200844f289710bad0ff646c858311ad0f6607583d887c329a42fa43d591aa07d452f831588921db2166c4150f390aae67488e118b22774631873518ee26f452089cf081a28444da8745190632142438a370ee21934214429f91320a7c32088c4824f2cfc53485e51452049a0c0c8d7167e29fc46a8b53160629a457885e5062a234c3008b4716ba236456282cd0c5a06041554015802a236a168ca4706210b3646b8b3f15e223545818a690bca0b343008b4716ba2b1447d83fc804b23c425f401591ae237c46c8015004a212c06182d086f727e43668574862b28a445f82cc85a3235c33187bd0d8624a2078cb3f14d218045a38b5d0dda0edc07288cd080203c428d427b90da177200ac01511b9066e45588e311e20f542f9819a840b1a84329401591be009429388e3002a2364340831d0816172446b884b074a161c45586ad05e2143c184837b062a0d040fb81190fa61b0c42b401591ba237c01288d70a4e238c20588d90d02172418b801512a229b425188d70b0e0bc41ab850f0682181408c855c802b149c46f80250fda235c46c84cf0d02172400a8c59167e29a43008b4716a62d74471840b062e0de463786631932212c690863119d2307437683b701ca002c581858711561ab44f1885905e20f8453f850f06120dec102834104f6045c46a8aef0ce217946048a290ac618ec37d8a0309de1a843988855137a273c20689b518ee318c12a8c2705a230422e4c8d714960bc4287457185e224622b1c93d0801149e46b858311b10e662058317111d03c60c0883e813f03c404f41278732049c430442b8a4e17f2012c02511be235c21589f90d9a1b1c2ba88d8887317bc2b9401591c600542bb442b804a237c46b842b0cb22362215c8d714da238421588e3086a1372215c8d70b062362166ca69059a28a21fecb3f14d218045a38b5d085604a4095886507f910ae59f8601168e2d7458185e511ae10ac52482d087fb12b42ec42d1887220fc56242cd90be1a34524812b09590aae59f8b0311ae2b142b1843883bf33cc52b41dd905e208a0bfcc0907b1009e256868c804b238440a88e3004a23740fa83b10c420b9c28a8a6111ee) (ReplayFast.packedGroup 6 0x236c470853b005a237446d80db01ba234c06981170be2229423383b1067e07ac035832f140211ac185867700fa122c02040d391b2034a06ec0db11ba17fc4708703005a234c00288db00d60ec408b88a10f960f8c463839b067e07ac0f8899d0f7619dc18588d906761f2c2f8867902de11ac15c86350f5e16a433d40db91b6235446c806881ab23840fa80f0810717ec38e868880e3150428b40658cca1302002c02d11be001446e806511c6102c18b808311b6236406d811707b60d041b9837500e210c406a80690082122c2d1899312f6070441a826f0e9e0be2038c8e308160c5c08b8341065e24141d888df00e222a435e829308d60d4c06f8051112a0af407940db91b6236403488d48107001446e806511c6102c18b837911be00b44698083022e0ec4482832f06ee01ac17f86770b3e26e406d408391b6235446c806880cb00b400288dd01ba019404188d881e7237c10b83c904be0c6c0288803067d020e05488da80cb237c10b88db022e0f244698053101e139c17f8083130a236445288f50be2119c2458065039218d206ec8d511b2034e46d80688033006400d8048810719dc4798082815319940d5409791be07fc1874083823e0d7c2c188d8800f236c2f88665084d0016003800511b2236c04a88e280bb2cfc5778417168e23543118423012d01662c386730489001e46c8005099a22ac01688dd01a6237c06a88db0106010433282170762045c2058b53000e2c1405485870b1611fc3088a0d12f60c040dc805c800f00b400288dd01a6016446f8217010603cc06e8c9918de190460f8a690dda2cfc1db8af1082e2dfc269872901ca2a646048a0311320ba46908b47120a0ec40c48cfd19d217944ef825111ca05641598c5918ca07d414382e7000e188437e40f391b6199448740dd8f0a11dc36986d10a99035646d86650be6109a041c8db00d2236202cc8df005a2374069805911b601a446c405991c20ec408b840b050e0b9c04188cb00b204f401a8a7681a7236c46a864b04622362052c21700d61c2a038c9b9006a0ec44dc8071027a054a04bc5d711f62cfc4ef85d710ca063204ac5f10cca109a003ca7d183e237c442800680e317cc42788d880d3192c11840418076162c3bc402791c602e405d8a010dc5001646e8005004e236c03888df11a60bfc4718217005a2364034895100d6020c17b89b90762045c218842d0816014c118858b0c9601944348a0d0ef202340dd804100761474131805d0776025c0db80f302d20362041c8e1012a07d41738515121101a647188d300d626e448283b1022e237c10b8431085a0bfc205805301720adc33b8a611212037c43581f107f2046c0698867061e01a40ea816d0edd01c646c88db11aa192c118402791be234c00288e3005a01c446a8af105d2348404188dd0b8e2384318802711be234c17f800511c6237410b80830b8e2384318802d00e2235403588d918b226e41d88b7f05d234840c4811715e2236c20580531812162c3bc8065007601740528299160a1f441128479132d009e64c802681531ae430a40a594d21bb459f83b714fe0dfc26980e515320df427788df183e280c5a38b5316ba121c39988d9000a234c67e8ce90bca008409389df1166319436d860b0fae10cc508840d0e8a110c51b83d1133e13b468c82490bc603ac47d81250ac9020e00288e311a600b403888d5081602e405d890911b223741d8890514c226e406f81f10b16066a038c8db0c962364118402798de001447188df11a6171c3208a7f167e2d4c5bf8c59183e302453486ed00160edc1bf80e50c761ca42778cfd19d22a640138a031a1e0812013cc59183e302453486ed00160edc1bf80e50c761ca42778cfd19d22a6450186a10ca63444409813506fe2d1c5348b5d0bae1cec3148026800b001446c405d861e017441b405f91be25941e5891480bb237c229830f014a09a202cc0a911c10016016818111b623743e583b111be19042f88189022e228c60f8a690dda2cfc1db80050a7606544f688e118b617fc02c813f125e27f45bf85251a42162c0a88b0515e2289c01d85e5168e03942698ab50ac6277c39487c3053e27741288c630e2a017202cc02d0302236c46e80050a76237c47081f50762016202ec8e119fa33a464c82e705821a0a02cc89b083214ec47085f10f96228c4f68941042e0b9c2c5824f00e21bc2002c8df022e234c029840b120a0bfc002813d01be26e4479858b00ba069a002c40b0762237c2f8811711a6014c00281d90c721a74096815302c200d44dc897b00b219ec13081f1014a0d0a002c5f111be14942c180dd0f96228c02f8703022e0ec43b5840b11be234c029821700d626e4002405f81ba102c1d885f1022e234c02988e103ea17fc1a183e907de0fc4558815700d21494041876b08a60c3c10d829d010a298202ec05d00be0352002c06911be0aac2868173000a07c411d877304ce1fbc0be40dd8432272a06bc2ff0a7901963c3806501b902a605481f3054501a62d3899301ad0196034806503490b8e14c852e85570f34422817285330454327834082e7237c0b9845304c5060646a88db0be21492016c8d911ae0604471802d14da0a6446e83b1062e102c08b834506ae0fe214cc8d508f90a2646d857111ad00b646c88dd005a060447188db1156235c14488d50762)) (q (ReplayFast.packedGroup 6 0x77e46c88d30cca133429b800911560c9400287bd11ae21141d481df0aea0964355830886eb234c05488d886bf0d4c19288d311b21334455800502d21ab43d1835f11b611ec14388dd05ce1d2c291836e86bf236450b88d286a7234c47088d906be31bc50b8c1f01de237446a88e106a61904469863118b229a44748a7d064a2cfc57886230dda0edc0c080e5001632641ba8c9911ba23841a9864111a618c462c8a6911d229f41928b3f15e2188c46c84cd11561bb41db818101ca001400588450ce619d409a8537105a20a460486250c7623343948a0312b21a8442a89cf089a0a744da8c7711862dfc19d4375940e2a8420084370e4627744ac8855139e113414e89b518ee230c53a8b7f05990d7e47088d9064a00140f188da86a7234c46c8a1711bd0d1e4ed83088687235c42284bc867729a45788a05064a29f446988e9004e0cea19fc999049d0cee6048882866b16cc18742f9939e255c17c424990aa03c43188248865309340788c7708950ace4e782b283bb0c940028a69140a07741f042b7864a00145348417056e077657881dd1609077e334844082ff05fc0ef430391c207d412788cb08a503d63658302807709cc01d80f4864b236c32488d904610b8e00980b90d0d0a8e27082a28567113414e42ab9212128422a877c85471abc0a842658e7e09920eec8450f7a077214ec2e30539051e0a38334853b33a4159427f8ac20a8c350827f10aa273c226873d053a0f442a782ab12ae26d463b88c31812051a0a6c785029a0aea159c9c312aa0a7c15983d0864333a419041df8db2077a191c823103e1b4c28743219386255414f84290567267c15582b309aa33f443c431f8bc2259c1ef41df883e077c15542f9889a0be2124cc5b118506e62b281b904910a86150830e863731bc14c430591a613742f984e282a726a40a942f98e8a222a168c2a30d4221544e7844d14ea230c63b89b512ae1d1414f82d1085109263e082e281db236c46980ed132a112412442cd91ae2c1416642e392ae1d1414f83d105a3267c2b082aa81df236c340897901de040c4be42cd8312181a04ac8db012a238a160c00d0e6d0ade37688c90c010ace68d87128557346438942a398261e3a14fcd21146d0a7669086e0853318cc39a427f89de1cd212ac8990e61093612a8c648083010446a405d849a0172013c02711a909e64d4834680d301a446d42618cc6236a041c08311c502a605488da8337066c46e406580ca234a12dc3dd11b909461e38278827704ec46b424d83021bd2124c8db0462138c28885ed09bd091610788ce847f07d41d88a63151d08f60fa83b1151d06b60dd8999022206b2103c8db00d1070619382c682eb237c10b82ff00a60ca4273806b09520c2c37e826f012608fc11e81c113e6012203ec8df11ae014c17f82170952139c3d683c9065e01ac33b86fd0616280403e8237047e08f420180490ee6093408e81d502e9081636988e10f0a2764259856683e70b44470415382a60c32052c2ff042e02940f9891c8403192c1dc89a9109d07fe4fc86c706f507ce1e4805307d608042ed41e38e061f1443f89448393197c3228440837331bc182419d91ae0f2435a893f0929066e11189fa831b1b1c36686630ad6142400a418184fe18020bec6ef061d05ce3d0859882db22ac01641698afe22ac40488430f7a225a0b0c6cf02af235c582815681a731bc06941598d5e09a202ec4ab031201720abc1890f05054e2c084fa82a30f4c3fd409f91c622843df887f0e061b9a00eca7f11a6007404f407180e2234a09ac7bd144504b654888da823f1b6c34840f195862902069c7d70b6e1f0201ac6ab122100b64048a3c804f2bc42fb8b3f0cd6281a002c02d11ba034c47180f111aa0ec4482811f11b600142f981991372236406f803502a6213a002c8d9005a001446e80d301e2009c08f41258bda10e2013c8e311b6199446a87a3099a11ec01380650fca04b43e88325062e28fc4c08124825b238c46a80410b16053a092c125099a1e8c2d881e30ea9049647080d50d5204b2013c8e311b6235401384350269009e4718125004d049e049830a823f034c47188dd01e2235401688d3023e049a0a7c117081625ec1718846824f00b446e80d311c603c44698005024e10d446c81359086235446d806b025a1a0409a87d10b6215cc40d413591aa045c205884703e201042c58299115d04b61d888e101aa07d455b412791ba034c47180f111aa00b44698125005a237406980f1000a235446988db004e2362092c0f31151009e08b88430d5a238c035840b1156009c1438295052611ac47088f112121eec340834107361c7c52d86a30a1e11a418840278dc6009c06a411f80d626e208dc8db00d103ce197897e804f210c471840b07ee177c013831d029d03760a582ff0339009e471840b07ee0c8c013868111561ab442188e307ee177c06e860881e3236c46c806881bb1ffc2d881e302960bfc2b989b7107604dc12d40d381a6236405488da81b707ac18f853e81a7236406e80d301b6237446d82cd11c20c5c3e885f1114a16aa06ec8d9005a001446e88d311b6036c06980dd0e06228435687d10be21a0442181e30fda14ec0b789cd07d20fbc19285730cee0294304814b0339037603587d1040e035448488d9114605bc04182b881a7236406d88dd0bfe) (q (ReplayFast.packedGroup 6 0x4ca052c3250076238c46e88db11aa00143de88df01d6014204bca690dda0c9459f83b715e2105c072801911aa00ec471809716fe2a6426988e111b6062407a805318de0bfc46e86410c62316464c80eb183e0df44ac816b11c20c9400c88d50076238c04b88db01d603d417f88dd11b222ac002858714da04d40528951024e1f842e940a591b2161c4718325000a237405287e10ba505ae58285e50e3601cc4ee8855139e11340b58951086201f467e829d136a31dc4618c09110505ae3188a690dda0c9459f83b7082e03944718b7f1532236c0758c1f13ba2154269837d12b232644e7844d11ba19040528cfd053a26d463b88c31812220a0b2c32511b200143de88dd12961abc489826902ca05ac2f3891d052a0d2c11d823902a901f646e88e307b60d7403e412780d60cbc273812700910296079832f014903ae46c8681064a00140618060812f006407a82ff11b20c9400287bd11ba235c422858702f2236c331849d012e31bc62c88e10c62237407a8641003200ec0bc8c1f14d22bc420b86ed064a2cfc1db8b7f09a61ca44ac88d911ae236c331885b108a161c24e86811606179417f88ab000a1ef42b084a9101e09d4136845312e20d540758695097e140442f83090e3601b43558027061a0ea453f40979296025c123417991b2235c2c3884511c222ac19280050f7a030c44b88db0d020bc40c682790fbe2092099c8d911b6235c331885b108a161c2aa88ab064a00143de88dd103629ac098820d0aea167c355834681eb238419288d9000a237c06188db0d02018642188ab0f7a208c40d86cd0ae6018413c4041864a2cfc5348af1082e20cc37683b701ca2a6446c88dd14061a8442a89cf089a0a744da8c771186220c2eb804112e1025e35783550ab101ce5bf806d927a1cea01dc8d90076236c32585f10c6900ee46c88a31932006419280050f7a29a43768b3f076e002c46e88d515e2105c072803b18b6236c5bf85830be22a641eb88d7160a1794036801911ba00ec47082e711b60c9400287bd11b2228c2f8850b123a160c46b88ef11aa0f6c21883ed07d201d4039805312020bfc4cc809711ba0b9c19280050f7a093c0f486770e3e1eea04bc04904c609a41e686af0f6e0e6c3dd82150df901ce192800511be23743de803b00a22352036c96b1136020c43d887711e606ac054866714fe01b42f887bd0aa20ae43f3890680db237c1be864100a60bfc1b4863519fa09943dc83070a6601741668c6f04fd01862c287f480a31d7c07a403b91b20c94002870310fe063c46d401991a6006446d88d90cca192c22040278dda2cfc1db818101ca2a6464c817f0c0e29d200cc01905fa236a00cc8dd040204cc67e802711c2103c469801911b20cfc1438375060a236c162866503be01cc024402791a6006407788d88033080446a88d311b21334455813319fa0c9446e833f0076080446988d9099a22ac0998cfd064a00143de88db0cca002434085370032052c4868301085e16d44858543097e1a9435587f10a7214041868131104a20e441685970ed210aa00cc8d504020cfc1928b3f14d2234c4748a7d15e2188c50286ed076e060407288db00a206242b1800b086e0df40998cfd07920dc43188c6f183e326446e8641000a1584024801906aa23ec5bf80270f8609541888b05059a29d40bf8c59081e0a3414382e7011207d40cd82a5022e093c500898e80a3236434088d30cca22ac0998cfd064a00143de88dd11ae21142c983a9109201541bc84a904ea114c1aa84bf0d2a0ddc184403b91c2103c14388db0cca077c1e480510296243429885470076025c0d480890fe6253c158874a80a304cc67e83c911ba23841738287051a0c94207833f07b6234c46c84cd1156012424d8ab10352022403a806d055e0184218839b0b0e28040c380df00a205e20d4c089081e060c0d481bd0c2105fe4ee8855139e11344618c77136a1d0c14f83d116a605fc4cf431191b2234c33284cd0a6e00244558325000a1ef42c984bf06121abc352825f06220154298857d102219843a0876906be21c21bcc8d911ae21141d486810cca0c94002814b085e242c4df83778d56282a1b8c8d9064a00140f188da86bf189c1b8433f91a6236426688ab064a00143de884302d21ab43d1874b11b61994004876709721a9c29b86e50a861d8c4e2420191a6237c3d186ad11b20c940028169099a22ac46e8a1702f61d2c470828b11b60b9c23d852306dd04061928005105e23643de88db070e080408088208267236408d81328607199445587bd11ae0e3c424846108fe141c0a9426591563214132867e826704cc46d82fd91c6234c46c84cd064a00143328009113614dc43b87b90b5904ce1a988d511ba0b9c143835f11be0c0c1a988dd06be237c3208325167e29a446988e914fa2bc43118a050dda0edc0c080e511aa0dd446d81df0312158c60f813316fe009c3e1833b0c0631bc124800b086e0df418d88d90c6203bc64c89cf089a0a744da81f518ee093416f82cd14390ab630182490636273c226829d136a010415642df8862237419283db05ce103c536833e826723541a9837511b60d7c46e88df050e0b9c18181df11a62364332828711ba0c941ed82e7081e133445580050f7a03bc16f814b05fa10bc09985310e921a94188857f03060fec4cc88eb113d) (ReplayFast.packedGroup 6 0x235c14488450b0e198c536876d14d612742c5820d035a12a201dc8dd003a002c46d8b7f064a190464c80191126236453486ed167e0edc4698a7d11d219940c080e509a62a6445584cd001214dc0038c6f03ba046c03688d515e21c8c0138c1f0f860cec30182990492273c2268041160a0b3401d88d911ba0074005811b11aa006400f823e807733f414e804311b2046c578800711d218c401d404398b6230c50e811e80830c9408888d9000a1ef42c38a6d144607242c585970e7218bc307403b983e237432083250df2224c59f8a691812287412680f1056626d45a986de804f23644698665064a00143de8843004d001e00388d88017236403488db11c223643188043003a002c0298325000a17ac17f8c5911ba190464c8019112629a43768b3f076e2354578841716fe03942698a9918de00ec4a8843101d6307c1be895900a23164470863118de0c9400588dd00322dfc53486ed167e0edc578841701ca2a6426988db007603ac1be8959183e10c44a888d507b62364021801d00a600142f582ff0c8232640118a6d1812010446a88dd06ba100c0ba404199fa2d4c0204051960a01f42f28cfd00da277442a89cf089a0a744da8c7711863024441403b98de0c9400588dd00322dfc53486ed167e0edc578841701ca2a64269804311aa2384318800511b2236c2f5801d05fe31643208c990df2224c01d8cfd00a2307c1be816512b22c142f2806d05a21b3c5a9815680a30c9446c8681000a1ef40b789a50fc22082013c81b024a109a005c325000a236447088db0f7a235c422866310b22124455868100160e1c2e1813102a6116410480508017236445588e100320d6c46b884511b6198c42c855b003a161c021849d14d21bb41928b3f076e18040728b03000a17ac17f8c5911ba190437c88930f7a15840058af10bca1c6c2b1843718de05e460f837d12b22dfc036805d064a2cfc53486010032224c5818af10bca010c0bc8b7f00da3164470835b11ae211446c88db0cc621642ad8c6f0dda0edc072871b0ac6002c21b837d12b2307c23088ab003a161c24e80050bd60bfc46e86410df2158425482750d2a04ac256802714fe12f4283812c80bb294c4dd899112961ae425686af004e099c53f82750a5a12f4004836313520964427404391b2234c46d86650086192c220404391b200641ad801d11c2234c46d807318de18c402f8325000a17ac0218c1f14d21bb459f83b711d229f40c080e518b2237432086f91126158446a8af106a628143118b7f19fa01742b184d300ea006408e83c911b2234c33283111162130c02a872706b2097a03ac723160a256401340738296243455e890a80bf236446988db0cca2384192800511ae211442c86810606006400e88d314fa23840218c1f11b6235c58183e111b21994422885914d21bb41928b3f076e23a40c080e50016224c38d8563086e0df41ad855b000a17ac62c88dd0c821be42b08af109f2277450f8c6f16fe009a021c8d3142e236200ec01911b20c9400287bd11ba237c00a884311b6007402185771472235403580eb00be269440581f501aa2aca02fc8dd003e006c11e404391b6238407588de80772374079891d05ca0cbc08e825107b601ac088801f00461dcc16a82e30cee1dec1d7841b06ae0d9c1b581390d6606c4120823706c9007646f88d3020200641ad88d911b6237c0328535183a0c940028c0914d21bb459f800b076e234c4748a7d0302039431d872919321be4449801b0ac22bc4502862316fe01b42b187c31106180c18d800718de285c267847b18b62c14444817e8033236423e803b11b20c9400288db1346006407a809711ba0c9403988d511b2236c477801d00d60b9c143802b08a619bc18783b1097500ae044807501f6280200ecc6f11ba03d4320803b11b603ac60f8a690dda0c9459f83b715e2105c072800b000a2364604863b0e521a6400c82ff0c62025c02988d5031201cc3de80a505ce2dfc077831519fa017c54c8a7f003a2c145018a1d0bca095403688830c06093442a832918ee113414e844303ea0ec4021802b16a625c421240f5864a00ec00287bd113a237a04bc8d911ae00ec19280050f7a0c52039c07308fa2362036c71b00d901ce46e8019007601cc32088db11c21fb460f8a690dda0c9459f83b715e2105c072800b000a2364604863b0e520bfc37f863111aa025c0c480530d32152c62c87bd16fe03bc18a8a99160a280c2f286a10e3601b450f88831186182c0528cfd18de31dc3eb844d053a110c36c8a55003a25940f8834a803b2c1453f8af111aa2cfc166801d0e11029603584e701e6280409340978076236c470878511b20c9400287bd11ae10fc3b68663044a1b4442d86810dfe276413c85010fce118a039c8e111be1fb201dc8d90076081a028c8f10c7900ee6048c6f003200ec47188dd012e236453486ed064a2cfc1db8af1082e03945bf8a9900a2307c46a80f503120f6c2bb8431014a0bfc0998135160a179438d80730f86134c1be8cfd0c82326444182ad18ee093452a88dd076207d417388e307b62cfc534824f122a2d4c0da8160826b0c9420788d9000a1ef446e8a6d129626640ac405191ba0c9401d88e311aa236c00287bd01d60142099c28705ce0cbc47340f5814a006401d88e311ba025c2bb88d511b2235c14482df03de)))) (q (q (ReplayFast.packedGroup 6 0x2364331884511ba00143de88d500f2237c0e080711151024e46e894d000d024611b822a80f3021400288d9070e095c061857302a6258a016c00700320c9c46e8221050e137401683af033223541b3836b0f3221d2016c8db0c96007400c84dd0be6068c46c401d800e006446e88d7077e235446c847c8033021400280190f7e236c00e88d7108a059a00cc01d11ae236c00c88d90cc6216a00cc085000a1ef400e88d71382236c4228093050e23841488295002a024417f802d000e237411088d91156252c2c385530cc61d4c35781f300e2127419682f704ce00641c8838b072e0e5433b823b0212041c03480788127021400e801501220bfc01688d7000e237411088db000a024c47087bd108a2364455894b0b0e198c3578a7310b6127404b825f04ce247411b8394812f238437f8785010a0014094812b03e5024e042801d002a001c46e82210122235c00282e705c202ec05c856907fe07b445681e9040623642c388450f6d024600e88d711b6234c42288d9009e1ae43f44071810a00142f9892880cb0c740b8402d810a007400288d70cb2236200ec8db010a0014048802d00ca00740f188d880cb001c46e822111be028c17f8969058e114449c88d506620ccc0358a010cee0c2c235871101261dcc2f3401d8122236c46c86811156021400287bd000e237411086ad1086030c51f89a502e628c41cd833908d2286c25b806511aa04fc0a0846b063a00744394065810a0014325882f08da042c2a4851e805b236c00388dd005a237c18e82c6805b024446d88d911a61e8c042800511561a04038876700ca12043d9802d09fa1b7434a4091800e237411088e105ce0a1c04b809b11ba001c47089f1010a001414382e7044223e446a806b0122236204dc8df05c202ec05c85690e0a235423e88d8812f025c46980a911b1025e470840f050e23741738007074a07d418e8a1511960a6c1b788d90342067c08d83490b1a1bbc274409191ba235404288e1081e00ac00383ab0dde162c2bc82a0810b236c12940838f7a18f203ec8db04a501d621a87c880df2374177803d042e2882036c14b0f2e20aa030c1d3042100ce20489270066242202fc7970ea10176071803904e601ba028c0af0ea5010e22f86548083173c2e0403b91a61e7c43e40278e2e0a0424840218ae6089a00ec00701b6237200dc5d7146a01b200cc8d70b0e237400388df04320f14539400b8ff61fe41cd8922800f0c9400288dd000e1ef4362400791b20c94002800b000e268c46d400791b2002c47188a30032224c19280050f7a29a43768b3f076e237464c801b003a236c5bf85830a76226c2f880070552020c5828c5b10f621dc15b8a7f00c20394269842711e6237c54c865d0cce190417f805306fa250431a88d515e21ee41b485e5060e33f403687610a660b34637827e803b002c47188d90b06235a00dc00b05fa236a005c3250032236400287bd11ba002c00e847d062a235446b8111003600840cc8197004e22ac01d813d01be1fdc14683b105562424151403b864a00143de88d9062a11f446e801f0046235c46a8773022226340ad4027864a00143de889d11bd008600583250032007400287bd11b20c5423e88d50222235c20788dd004204f42c580910e72021404d80df03d22aca010c8dd064a236400c800b000a1ef418a847d11aa235c00f80230ee604442c5815a8037236446d88d30cca006c2f9842680370064005801d11b6236423e8325000a1ef418a88d511ae234c010840f11ba1e6c266801b19fa0a3401d819c803729a43768325167e0edc15b80e516fe2a6444980050f7a236418a8b0508fa2bc42f2806d11a630240778c5b0e1e23a453e8607028e03c4526801b1112134c3918a1f000e00840138c1f143a1b6c069844d11ba190437c8b53037100ee06f80850b160242010c325000a1ef444e88de803b002c00c889306b6236419280050f7a29a43768b3f076e23744708c5911b61a6415b80e500822bc45bf831509a62a6458285e500da1c8c02188df183e19044ee80ef0c62287c60488831186182c6378c770fae11340108325000a236c00588d900320d6c02088d50222007c011801d00761dcc02188df05fe014c3de88dd062a04741b489430952075c0ea835904e204e40db81bb0e9e0ed421681c6804333f414e84430db22d4c0104043864a00143de889c808323843c288d9064a00143de882f0c960e1c40e8a130cae14641c089d9040a1b4442082bb096605344d58283048619743b4403b91b20c9400287bd062a235a00ec8e10016236407788d280170c9400c88d9000a1ef446e801d00160a1c01d80d705fe15dc05d80b905da10c403488d502220104029813300a207d41d8890912b613841c1804303aa09bc13382630d5e2912021c00b11ba0a1c00e803b01ae010c46c806911aa00640208053027619dc0f48325026622ac08880b9017600143de83b112121384101815080a3237400e800b064a00ec2bb801911b20a1c03488d5008204cc00f80230ee6044421882ff05da0b9c00287bd147e26941cd880b027206ec0fa824e80872374192801d00162364143803b0aee01a446a8041026610c417f82ed081e00143de81ff14da252c2c586af035a09a2020c8d91156237400e800b11b60a1c01d857700d2235421882ff05da0c9420780050f7a) (q (ReplayFast.packedGroup 6 0x7446a84270abe19743648781147620f413e403b91b6235c46c86630be2109a01ac0b50321003e0078011046a131a009c0bb001a004c05a8472805300a4469403191ae05044ae839b008100be47188e10d622032015c8d9003a11f446a402981c624b200ec8db003300a4471801d11ae006446986690b7217c446c4029803a235c00c88d30cd201e401488df0076132442588d711be12143cf866902be1d7450781db084d00a6069807d038a007446b801911a619a401489490816045c2dc85f312f6193c037402981a601f40e284350032234c015801d074e102c18e80290be621a401880d30be6221c017403187ee20144608034805f0234470808101a61e1407c4029803a235c00c86c111a5006603c84a50056034c058808f11c610d40e2802900322362014c8e105d60a1c45b840f0116064401489d50d622372014c1430062104445a4019811e238c014807912e6131400e88d70cc6034c1488019005e10640158587009a0154424404d80ce11ac37b8a01028221141fc836d0f7a29ca014c08f11c60c7404788e3005e10d423a801d11ae23643318426803300bc04788e3086a007446b831d0032201423a88d90cc6109a00cc0d3011e238c03e831d003210d400e83a7022e25240178419038a020403c804d057e0a44014807513ed00be069808f11c601f40e28435010201e400e802f074e0c7408b807b01a6023c471807d005a096c107407b809a0afc148802900ea053c46e407580fa00b446b819711b206fc34b866312e6024446f404d91ae05c446c85f3122d00be069808f11c6071421a80b10102007446b88dd014e0eac177803d005e116c02680d3011e238c01b88df0d9201ea026c097009a01d420288050141025e46f865911b101ee46f8797131500de21a8075100a233a017c0d311ba0f9c01e807a805307140588037005e05740148528805f0714097802e811f007446b88d90be22342040c715010217cc38c88e3086a1bfc24488e08103007446b88d90cc6109a03cc07911c600740bb88d680f70a5c0644079803a235c46c8663121e01e418e8805003a235c46c8663086a05c42f9842680f3007446b88d90cc6034c03e81c5086a00ac04080b911b2007446b80d5012e237403c80d300fa071405882ef007a03841d5801d11ae198c21a802b050e022c36b88b70b960324281833701a2033c047878d064e019c03d81fd08b501e64708079086a233c3f688de80f3196446f8a8b00f102e61d3802d063a0e8406d80eb052202e423e88bc81d70c74205843507ee17cc25a40b9863a102c05c83a7145e045c4a4843503da07e41858a0103f605041a7864f0246048206dc435074e0c741d083cd022e102c0e288d7073a1f5451285cf0b7a170402a839b00ce050418540978102236421a801d11ae17cc06d80d5012e035406980cb11c2236400e88d70892262a06dc8df0cb213743f688e0812f1ddc46e807981a6013421a801d11ae101403c87bd012d0286050814081ab236400e88d711a61e6c2d080d503a226a206ac8d3003a1b0446b408191b2007446b8663121d019e0a180b71169018646b893b126900ae11088dc803b034c04281c5027e0184471801d022e0e9c205831d05d225d405c88df0f2e00ac033846b028a0cd2033c06111c60ba446f879700560c74069843504b621ca015c8d901a608d439089ff0f21007646c80d300ce01844718085003a1bfc470840f01a60bac38c88d9038a04fc39088dd04420eac01e802b08fa1f62033c9950a2608c200ec06111c600741df88dc803b236406a88d30f360f3c02a806111c610d40698085038a23741f3822107560bbc01e87bd0f52007446c88d30f360f3c2668665115612c4421874d02da12044d481cf0c25007646f842106620ccc37b856914021a4c040807b08fa0324033801c81ab236406981c501622374177803d01c211f406a40af815e244a030c8d90be2229406d88d3149a1e6c332806081b7237406982ef007a23642f881c50162038429280d5838a04fc46e80d5022224c206ac8dd014e05f2069c8db000a02ec4d188d8817710d400a40b9874e045c521886280e720bc03940af878614aa055c71511c5018646c8715099a0182054c7570f2a125a052c2ef0f462a8c4f040a391a6236426685a1122100d646c88d70b0e22ac46d8845075200d43db409b863a08b440388da812f20bc413409391ae164421e884b015e017a048c8d71096224405787fc80b3041402c408391c622944b5407f91c62294345407991aa0eac275402391ba3024320838d0e51007e011801f031622e2039c8d5038a0ecc4d3877480e302c4070406991aa0e9c109404391aa071446e803d075613ac047804302a900b620582fa803b237446a824b08a604440478149035d0016042800480332524055807e802b005400c88d70b06236200cc019000e23741df88d500d2236200ac0070032237411088db010a001400e8845005a2384038829505220a4c0498015077a091446a846f0c9615bc46c88ab0b0e198c3a985bb00aa0cb4478808280e300b4470801d108a237446d8007044200641938085075e0d9c1b6836b11b2161c3318071077e050400a88490b82015403980ed0fda0bfc12f407380e60bfc48e8725012209aa039c8d90b0e001c46e822111a6133c1fa825f03ca01ca038c085000e) (ReplayFast.packedGroup 6 0x19e24b832d13350196026821711bd017647e800680530f3402688df11b2005400382ef042e00a446b87bd142623544118007007a0ecc0398a6f0495013e417838713b22072026c8431549005600a88d511b211f2023c317016e00340f3809e807f22b424f4015807e234c00a88dc807f008c01f841911b2011c205803e808f2724189403f800e2374177800700fa071404388dd007a096c08b891b0f0e23642f980c90cca06143258076802b001c01e81c505de01c2004c04d0045000646c8023000214ec46d400385fe013c469400191ba211400a88df007e000402388d3004601f42c5800700522a2c45d89170be60024001814f08fa2352004c98b0045000600a88df000e027446d80010cc61104289843a8003236c3318441007e01741868001000e008c00a88df05de027446988db108a143c40d820900ca1a4c1058a2305a6198c2c38845004623c448589ef1156002435c87950a0e20043ad82a70ba2190c19788d480cb085c4c3895112660b7202ec1030ae9011e46d88450646198c2c380070d820c5423c85ed0f9a0d0c47e830d0b8a139201fc25711b500560038015007e23f446e403f91b6198c42d82f11156008c00a88d50b0e211412b850f0b92225c46e803f1352030c38088a703ee1bca01fc92904f6204c18b840b022e0d0200ac01511ba1b1c00385950d9a03f401f88db0b0e21140118a1711561ab446980b112de21bc287827902a628c444b8119073100fe364803f11b6198c26c85450f9a110430a85a5143100fe00388d5038a1b2451984d90a8a143c02383b31432045c01f40478d92211440d87cf11b628cc1788a2c80532a2c4d040038f2e1e6c0a5804700ba09cc0718003042e02c4133826311b2036401481630d5e0f3445581d9094a17544c1402391b6001c03288d900461b540ca40658b222372011c02311b9018e46e88e103de02b43374061938e02ac04188d880b710d400d82c1086a006c143840f001e0232025c01b005610d446e822105de004c02588d300b60b5c05b8569005e285c46c405b8056012c469805502f62362025c4350036012c21e809d00ca006202cc435013500ce019800480770c7c46b403594be271a00cc019003500c601a801a804b032c00d4023923e006e05d8006802b00542418574802b212c3e6881a801b003414888db094e00540338004802b003414888db094e0a1447080550ec90036006828700aa065446d400d801a01540ca88da801b238403782cb059e0ad41648063057a015446d8015016202dc34988d306a205ec4f788df11ba006c2b4800d058e235401880608037237400a80b111a605ec46f88e113de22ac46d86650d260d4405b8b7f004a234c0bd88df0036037c03e81c511ba00f448483b1021a1f543d285b30c36016a00dca7d078201f459f83b718de3164470863111a605ec60f88df0046256446e8641181227bc46a8aef06fe039454c8a030d42215404b803b1186220c5a988330bae006c4af86bb00b22c12012c8d700c2161c42286b90f9a1aac400885b0ef6009406e4097939e111446e80d30ac2035467e877b012e02fa030c8d7019e161c42287c7135100c646d817b11be0b1c26680a913de22ac35580310a0e23c43d3875b00c208c2067c66511ae18642c388450752170442d830d03ca12ba05fc07d021e102c0678557083a02fc0d380bd0f4a06ec1d68406817f02fc0e181cb0f15037603e8097002a043c20580cf08260d042ab841d0ada0e141b985b3132606cc0e5890280df0b2c0378291002a065c349406f80aa065446d4067953a236a032c19708d5015614a86d4806322ac24c400d801a1f4446d80310e0e003411082ef003a2824469866500ca1bdc033822f00aa2122032c7d100de25aa018c8e1050e0a2c037896a801b003438288d704c200f41d58221038a045c032829108d60a4c40283a312a60f34018406584420bbc00e8a0911a61c1446b88db094e16ba006c01d05de0884006801100ce02dc1d1825d05b1009e01388e3086a019200cc0270031036e0138064809b0134471402f804e00ba06ac02705f1034e013832081a3160c47140cf804e1af205cc8f311c5029e01381ec81431a14471409f804e21ca04bc0270699024622388e2811f009c201408d804e2752040c02707fd01ee01383ae80f3009c27b4075804e0fe2037c8a511c501b62fd88e280a31efc47140438bf2238a00cc8d911c610d446d806d0032004c0e2803d11be0bbc03788d3016227c421e80e111c22014028804280df238c21a8a1702f6238414a880d001e15a2036c8d911aa237c471843504420144470828f101a0a1c47c83310666131a028c6ad11c610d402b88db04420bbc0158a1710de004c46980b1087a0b6414a8051052a22ac42186ad009615a423583510ae603740b4840b074a25340878a5b068901463d5805080cb0194471405191ae2144455805080af1e8c02b806c809b009c29d88d88083027c002402791ba236c01385f111b1009e0138007008223f4292404191ae160c46c403b98de18c45334027804e234c46c88db0cca17c42134027804e00ec46d896905d22352013c8dd0176009c058803b086a012c009843d0ad211cc1f98881129a237c42187cb07ca0e6c4d8402791be1e5c38a88d911b617c445280ff004e1ab414084930e2e24dc2c4830d0b0a))) (q (ReplayFast.packedGroup 5 0x6c00788fd0002235a007c11b11b1000e00188d7001e012c46f400f8006235c02c40038022004c46a801d0006234c00d809d11b9000e46d80030032003a009c8db11b2198c3258440801f236426686b9002d000e00884350036237400188dd11b610d4007801911b2198c00d8013003e015400689ef014a005448587f10075004e46e801111b2234c00d803708fa2352001c8d5003a233c0098805000608ca00fc6c1086a17cc06d400f886a2384143800f115a01e2007c8e1002208b4143801b086a00944698a4f11b2236c2c3800f03a2028a00cc0590021003e143843511b6006c007805b010222b40c1401191be004447088db11b2198c21a801b0096214446e80190be61ab446c88ab00ae1d2450b88d310b221b440c805f00aa10f200bc8d70cd2236425a83431351000e00185f3004d005622e89d68023236c46e803511b2005c46d88dd00520a1c00d801f0162035c00088d71086005401182eb00221fac0a586ad115625dc4db886f0e9215cc2528137006200ac01e803280571ef450d401f802e234c0118a1711b1005e46d88dd086a0a1c00d8221002e0a1c46c804b11ae007446a801b086a1eac4558093102d005e4f8805b0026003c30f85f30ad200bc0a5802c80230a1c00d8017005610d4193800f005e0b1c00880a6802f00e401482870036007c01f884c802307ac46f8331043e005c00882ef086a00ac235891d145601ec46986af115a127c46c403980520054011801b0116103c14382ef03ea0c5c00f861d109a0b740668431085a00f4495847101ee20d401c88ec807f10d400d80350132185c46a403d91b20a1c00d82f5006a1afc27f8360806b236400d807d043a088c500888711aa192c118402d91a623642668665121622ac3d886a503c2039c3da401f802a007c003802d000e02c405b80b50632008c01a8008805b104c46f401f8ada001c05888d30046007c50b88d8803f00b446f803d022a047400f803f03d608a4004403f822a237c10b80070162234c05b80b506320bbc04280091402236403a808f008e199420e842d088209bc0e680bd0f4900f646f8217000e02dc05a8319002a012416182bd03ce027c004403591a6102c46c87670cca109c2f985ef0bda01d44f4803e805b102c0044029801201340148015000e01f401681c5022e102c00088d711ba00f448283b101be044c4ba830f03e22adc01a833d124202cc10d88de809b235423e88d880532374014800111ad00a6014804d11be2364011805d105e01943de804f0cae284c38685ef1082014c02e88d9009e09da029c8d300a622ac265896d00ce1cac3ab875b0e5e190c34789250c7d) (q (ReplayFast.packedGroup 4 0x30401b82f300121994469802d005e007c00b841905b6136c0d280e90325002646c88db002a109a003c02b11b1001646d89688007000c46a800f11b1000e003800911a6003446b88db00062364013839f000a004401d803311ba0884057800b001a001c001800911a60e7c46d88d9002a0014008803b0726011446e8221006a2384173801900c61e2404489d080171f8c005400f91b600544a0400380062374003800911a6003446b803511c20b9c11088d507560074035891d08ae003c19587da801f235400388dd0442007401488df1086002446988db000a004401d803511c20b9c48e8017004a006c3ee80230061000e003800911a62374110803511c20b9c01c891d002e00c400188df11b6003c00980051086008201cc03911b5000e00188d880532364001c00911a60bfc00388db006a238446e8221000a00a4001400d80562362004c00d11b1000600080088077000424740398002018201bc00100c100d600080408067000403f402180020084471403180021672017c0010a7500b600081948057000406840298002268a013c0010171009600086e680470004050401f8002226a00dc0010121006600089ec802f000436a40158002129a009c00100d900460008050801f0004021400d80020252001c989001a13c2000c8dd0006) (ReplayFast.packedGroup 1 0x6001c00288d511ae02140e288d911b6000409f8069018e03141d381170d36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000801000000004002400000000000020084000000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000801000000004002400000000000020084000000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000801000000004002400000000000020084000000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 86, 91, 101, 154, 157, 170, 204, 215, 231, 235, 250] 0x400088000801000000004002400000000000020084000000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
