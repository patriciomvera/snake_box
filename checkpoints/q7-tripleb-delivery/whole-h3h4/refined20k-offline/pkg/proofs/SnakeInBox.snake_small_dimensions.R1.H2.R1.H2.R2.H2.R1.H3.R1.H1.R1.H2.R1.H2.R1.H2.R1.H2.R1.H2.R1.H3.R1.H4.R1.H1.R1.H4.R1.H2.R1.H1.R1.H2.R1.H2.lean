import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16ced229c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xbe1642b817) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c4b857)) (.fork (leaf 0x15623c45883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x87)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2e85b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1181e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1776e72a2)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd618c2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1121a1) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xce19431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d42a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b3)) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xee1a433827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea35462855)) (.fork (leaf 0x14622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c23817) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844e891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842f85d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x72064)) (.fork (leaf 0x1da2b45582d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1568fc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746689d)) (.fork (leaf 0x16625449883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1181f7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e636c698c3)) (.fork (leaf 0x104a07) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee5da)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x10e1b9)) (.fork (leaf 0x10815d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc48831) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 57 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xae14c23817) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c63857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19a31461845)) (.fork (leaf 0xe21a433849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5b036)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61742d81b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a228448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x179eec2a4)) (leaf 0x1ea2d452895)) (.fork (leaf 0xb215c2a819) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16629451883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c234466891)) (.fork (leaf 0xea1942a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5582f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bb)) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2023045f8a1)) (.fork (leaf 0xce18c23827) (leaf 0x122814))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 57 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1518f2)) (leaf 0x1762dc59833)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e324638c3)) (.fork (leaf 0xde1b43584b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842c821) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc2a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1578fe)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622a453889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc34867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235462895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xee19c1b827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17def45e6)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b21842c855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f637c6d85b)) (.fork (leaf 0x11518f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846f8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45582b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3646b857)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x1822c456831) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 58 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x16e2d459893)) (.fork (leaf 0xee1642b817) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15626c45883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32829) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x5602c)) (.fork (leaf 0x10d1ab) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15587a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2581b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x152874)) (leaf 0x1722d452895)) (.fork (leaf 0xb215c2a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14e29451883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2b7)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x118a2f)) (.fork (leaf 0xee1bc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1aa33462845)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227448821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1021842e851) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc32835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x79072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2bc53827) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1a433863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3345686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e634c49853)) (.fork (leaf 0x1021f43683d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1538f6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63746d85b)) (.fork (leaf 0x11018f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1171b9)) (.fork (leaf 0xc217c2d81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1141df)) (.fork (leaf 0x10e195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021c428831) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0x124818))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da39471865)) (.fork (leaf 0x117197) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x6704e)) (.fork (leaf 0x1da2b45588d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da334658c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed5d8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629c51883) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1a233448851)) (.fork (leaf 0x1ea1d432835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x107151) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2bf)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023045c8a1)) (.fork (leaf 0xee1bc33827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x112a23) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822c457831) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 57 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x176ee62a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x10e1a1) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da39452865)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c234467851)) (.fork (leaf 0xf21d432855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18c7112ae)) (leaf 0x1822e45b839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3646a895)) (.fork (leaf 0x20220438861) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21e42c855) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x14224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x19e3346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2d45689d)) (.fork (leaf 0xea1b434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1b635469893)) (.fork (leaf 0xee1cc2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b448831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14f86e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb215c23817) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c63897)) (.fork (leaf 0x19623c45883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x4e01c)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61742d853) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1d436865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635469853)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1776e75cc)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1131c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1141a1) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xce19431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ca31452865)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2b5)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1d22a452889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1161bf)) (.fork (leaf 0xd219c23827) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1aa3144a855)) (.fork (leaf 0x18622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae15c23817) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842e859) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1887092ac)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2844e895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43685d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba15429815) (leaf 0xea1941a825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x153876)) (leaf 0x17e2e45b837)) (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1111d9)) (.fork (leaf 0x10d18f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1c61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c45782f) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1111b9)) (.fork (leaf 0xc217c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de37c678cb)) (.fork (leaf 0x108a0f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b45582b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c69897)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 27 1 2 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1762d459893)) (.fork (leaf 0xee15c29817) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744688b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d2394718a5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x5d03a)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1857032aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2581b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635c698c3)) (.fork (leaf 0x106a0b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x12222408809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bd)) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023045c8b1)) (.fork (leaf 0xee1bc33847) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2844f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10ea1b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1766e52a2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3184b) (leaf 0x12581a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d439835) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18bf102ae)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a453889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235462855)) (.fork (leaf 0x2022043c871) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 56 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b21642a849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1541a815)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c63857)) (.fork (leaf 0x11e23445883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c4b857)) (.fork (leaf 0x1962ac45883) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xbe15c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x5702e)) (.fork (leaf 0x10f1ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61742d84b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10d19b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b635c69893)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1528f4)) (leaf 0x1722d452835)) (.fork (leaf 0xf21642b855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629451883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc558a7) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b9)) (leaf 0x1f22e45b839)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22c454889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023045f8b9)) (.fork (leaf 0xee19c31827) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2444680d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844e821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1021842e821) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2f45682d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15787e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e4748d9)) (.fork (leaf 0x15229c52889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219c31847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xde19c17827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17def42a6)) (leaf 0x16e2cc53837)) (.fork (leaf 0xc21642a819) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x11318f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d893) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2c45782f) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x116a2b)) (.fork (leaf 0x10f195) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c631461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19426845)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae15c29817) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10aa13) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x6a054)) (.fork (leaf 0x15a2ac4682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15687c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x19a32c6288d)) (.fork (leaf 0x10616d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16e2a4538a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2744d895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e635c69853)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16629c51883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d88b) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5382f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x63e)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x10615d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762bc568ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x202304588a1)) (.fork (leaf 0xde19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457891) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(finish h)⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x176ee65ca)) (leaf 0x1e62dc59833)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19e31c61847)) (.fork (leaf 0xde1ac2582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a1) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e234467851)) (.fork (leaf 0xf21d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2644a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622a452889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xee1a433847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544a855)) (.fork (leaf 0x12622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1548f8)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xbe1742d84b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b43584d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xda1a432845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x202384688a1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b857)) (.fork (leaf 0x15623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c456831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x293422c42678f3631243cc4265899a2fe4267426395aa08e460e852484c3295452e8b8f0772115a12fcb83116608ea11ccacd15aa08e45c8425d92262c94553425b988a096a107c20f171d096e39f814f04b324e4483895484af274c40e86ad0cb5093e27b8bfd09f10936468889e849727440a74249971a091c5fd8382848f0e1c5c6413982721d2c5c8424584762e0c07c84590d4e297436f4243927208f6482895484772e0c52686b30dbd08e624e8528846f0d241a1813e84672e340aa82251236261a118cb9109921344039850302a508b630a87df0f4508ae0ad880f0e7a1cd2114c14d09e1089e214842502a508964c8898b02a9088e24f858c84431b8c5c1421f895a08662dc8580842f297c5348ba0841b283c1064215879a0f3c09f420f823a27ac106ca1302a9082e3738b82841316e42dd884683ff2fc441541fd96762cac2c441fb8b7a16020fbc58103e70f2c1e4813e83e32e2413a8bd904e107be4c28b8c823b2e3c4f3811d13d507b61dd83b7027d07ae1c6839302a507a682f906e82ff05fc75041e782fe3a7a0f1c17f1d39077e0bf8e9a83b305fc74c416982d236aa0ebc1691b5107560b48da683a705a46d241d182d2368a0b7c16f1b39073e0b78d98839b05bc6cb41c782de36520e1c16f1b2505d60ba8d78838305d46bb41bf82ea35d20dec1751ae506ee0ba8d708373063468b41b7831a34520dac18d1a2506ce0c68d10836302e46784185830a33820d6c18519bd06260c48cd28327062466841779986064c0bb8cb48357064c65841a996fa19ca031cb7f00c5069e595866f1055069605481a3890e03d20d0c3470a5906763eb8c310fa9065e1e2813e832b2e342af818b865a0dfa0c1c7db0e861e820bfce9500023a5a017c0f5005e03ea0bdcce919d60236338808d171d05d66b6815b1add05be6c78d9102a31d540a88b8882d735ec5e88d7c82d3367c0af8da081af1ad45c540bb81ae350a005c00b1aa6350c06d800b02fa06346a980bb1a0e345c694800b1aaa34c469e40db9a362f2468e40bb9a8633e45e08cfa8017065405d818d1a3205f4685818b19ee061467380db02d605bc0ba817b02d2002c836906b18ed002e0058c8482d305a4649417b82fe32720bac17b195505be0ba8cba82d705ac66540db8306336205dc18d02fa02e40c281891a5a34bc68d8d1d1a2e341c6848cf919e6338466980db02ee05bc6598cb5195e328c05d8ca081b7330c06d8cbc832b34c46a041938326327c0ab8ca0832705bc651418d9a1a0574687417d8172062c67a40b9831a064c0be817702de33146638cbf196632d46578ca3017232820c9c18919a906360c28ce28317062c0c4818319ad062e0c28ce4831333340018cce830b336c0ac8cdc830705ac0be8cc882d705d40b58cb882eb05ec0ba8ca882f705fc0bd8c9a82ff05fc0c1906b20d231d20c1c00b190505fe0b48c9082fb05ac0bb8cb682d705d40b58ca682eb05ec0ba8c9882f705ec0be906920ce31ca0bec00b190105ee0b48c8e82ef05ac0b78ca482d705d40b58c9682eb05d40bb906720ca31c20bbc00b18fd05d60b48c8c82df05ac64a816f02ea418c8308c6c82eb002c63d416f82d232220b5c16b02de41948318c6e82df002c63e416b991605a65bf8c8680172dec63c40098012309c00541678012309400541658012308c005416380123084005416180123054005400780122fd40054005800a2ec4003415f800a2ebc003415d800a2eb40034003800a2eac003400180022ea4001415b80022e9c001415980022e94001415780022e8c001415597022df45ce415396fe2dec5cd414f96fa2e045cc413f96f62dfc5cb413d80162de4004413b96ea002a09bcb6f001504be53e800a824f24d400341259266001a091c931000d047e4978006823b24b4003411b9256001a08cc8fd0005045e47d8002822b23dc001411391ea000a088c8ef0015043e474800a81e71d9400340f18ec6001a077c761000d03b63af800681d71d6c00340e98e66000a073c72b00050396394800281c71c9400140e18d42001a06fc69f000d037634e800681b31a6c00340d38d32001a068c697000d033e3498006819b192400340c98c8e001a063c645000d030e3208006817f18f400340bd8c76001a05dc5fd000502e62fd8002816f001c2fc8004816b001c2fb80048167001c2fa80048163001c2f98004815f001c2f88004815b001c2f780048137000c2f480008133000c2f38000812f000c2f28000812b000c2f180008127000c2f080008123000c2ef8000811f0cec002408786720012042c3370009020619a800480ff0cc4002407d85f6000203dc2f7000101e617a800080ef0bc4000407585da0022039c163000901c60ae800480df056c002406d823e0002035c11b000101a608c800080cf0454000405f817a0012027c0bb0009012e05a8004809302cc0024047815e0012022c07f000100e603b8004806f01d4002403580e60012019c06f000900c60368004805f01a4002402d806e0002015c035000100a60188000804f00bc0004025805a0002011c02b000100860028029000d007e0028027000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6d60da8d4a85370a6c8174413853640aa208c1b51a9905ee0bd8cec877f0efc67e440f82f206040cb440d971202a4170826a8817244c4f743959e260e5478a43ad82b20eec1d644099c76215c71e4407972614ec2b1849d0a5510167b18a151ec9100e017815283f31fc40fc8155000a054a200ce7b02fa39e21ffce491c9638ec71e8e2f17e6389a1fecf1313263c521fbca2517410fce4208b8887e3053427c43eb972612c41f3c56106a50d2e112834b02a90f960a58b8911950e965918b1d17410e1622d8c0108a90d4e2958c030a450ab65c883110b52132210cca11141a2e820dbc9b3136e06c610c8b94831b2e441868503099905f65c588d482eb0ab45ca416f887628545c7416b870a2e320b4cb91094a14e426440d58ad60d4a05dc1570c1102e678983a51e29002e0b583e502d205bc0c28d8d02ea06dc0d8800b017205f40c68d691aae35ac68d8d31017634746ac8ceb0d922e0a05dccf11a1202ec68d8d5701aa33e205dcd171a0634546958d3d0176353a0d8c1b11a4a34c469d41b79a6206dc69e8d51001635aa1f2c3d31b7105ae6e78dcd07ca36ec0b543e5830a36240e781d703830f4c6db418583820f940da8d51030a06dc69f43e59ace06d46a58d431aca35645e58d56836b06146988d3a831305dc690418582ee06c46934177836a0f941f3818503120f8c0bb43e782f633ba1f2c3bf19fd0f8e65e8061197d001e74380071d110f8676680051d9d0f5e76d83d71db60d7476e43d7971a24fc76e436f9f26122c7c8433f867e2e447fd8acf1ff10cfe7fc83011ff50a6e14d9027067e409214dcb910536409c1b7902485370a6c5ca43d5a09e059c82841b9a0ae002482c41b7836234ac0dc83bf02fa341a0d8c1b707aa05ec0d843d5877e340a0bdc17b17050f4e6d68b8b0ef236ba1e7cebb065e3ae2135c26b17110f365c8849d04610efe67c80ab19f50ef66ab8d590e2a1c3c0aa43ad8112020a1d5c60b0dbd0ea64a18a4d0c1a25521d3c4a70612134a1d1c32706ae0bf21d0c91113dd0e7e30887a2869724344ae430780020d2c18382fc873319a441543979382199432d43879fba14347ef4383971e0e0463289ec870327945c7437b971217141bd837d971201bc050815286f72e240a2831486f33d8c7b282cb145a2e3a1bacb951616319458941978782065a13ac275171106865c9855f03410dbe2cb8361867e2e42040c4150102106a1a9c32d09e10d265c6848700b20dfa1a1c77917150cfe594859b17290cf637d815486770804101813e86732e4c2a181790a490cde0a5826a866b080c0414333972214ec25384c88663140c2828152864312ec25c813e863f14d42a08b9e863b269c4d6815486372e3c4898a4713762c9418cc9e7171d0c5e5538b90862b09ec139406f84d609c4037831384fa054a181ca29145e0552097c111025e2e82180c53d172504c6098826485ff0c9428184fb17ae13d217dca6114da2e82030c0610c5e2e3217cc3250862105a14bc5bd052d0bde38b871917410bd633286de85e31fec3fb8ba08497274c12542d397161dd4410889c854725040a7403d971622cc01e429ba04a409c14d8b2d171d09e62af82f081cb2e2c466881711410106459889c807f287c50d8154807b2e2c3b786a711a20a3201ac5a907e500a64318ba0804b08944ab4023804611f40148035004a0922019cdeb1c01009e71d82811c7900960208025004600cc072847d01fa00a45c1803f04d2009c01e82d304f2000c0ab826305462e2a179ca6f14850bc6196838a85df2e2c3b788a485db2e4c25682eb8abe0b5a174c9ef171d0abe24f82ae85c72e4c25682df8ac20b5a143cb3f050d03765c180dd01a61b7216ec77505b71cfc39a42d99726148c60c852685572e4c2af82aa85af148c5c942d5a01a058c80742d391662e2a131c26317250b46252858a85973d8c2158f6481cb00d40148023177e039412442b782aa24344f740e5804a2efc0148027007e00f40ab80030082039415b826317250b2659f8b4305050b1e5878c5516290ade5c582a3970609a4459876f056e03b45c782a305631164605845481cb03945c542479e6e3d320b0cf9d02c23e7a122d037056103be4898b9081cb00940118029004e0104019803f007a2efc12280350006055c12f845501562ef4077825f08aa11646058b8f170609a445986df0d5623540728263172503be204824681cb2e2413380ef0486053c3a980e510950b161e18454858712b42c042bd981a162215dc84b17110ae62528582856f22cc14a8243121a19ac332814f02aa1dd407642b597161acc5b488a085672e342b3838285270a4c82142b185264102150c2a1171d0abe2c9858a855b162c5f5858085530c4c15442ab893a148a154c917172103b63ce80ed0f350a9e351865a854b1664102858685471acc49d86e112ae034411242a187ee2fe41fc429f8fba1f845d0429d9fba141c7ef429ba04a16ac8134299931230c44c34297840a163214ac95518be254a149d03d02ca40fa122c24517050a464118821029d09fe4e6827e851b227c62a88a48513263c5638956850f2d0c5d0427984f22e0a142cc0f08ad09865268260848b2e2c459824484ff272c0a740ef97061b7413380dd01de089413f4283931a263c5d0427f82aa24344a942798dbe30f436e426994ba)) (q (ReplayFast.packedGroup 6 0xd8c1b2813e8b772a0c542814e85070a0c42c82248b6b2a0c48e85088b673db47b782cb1eae3cec7a245b197161dbc456846c8b5f2e2c3be86c3031116ae29c8b93093a06822d1c5010b6213ea2d0c5c5029613c22cecfc11fa1077e7d88f8903bd15567b38f768a9b3d047ac454b9e823d4a2a3cf191e5d001e0038f028a8b3bb478143d79dda3c220ecc1d907ad14fe7208e568a7b390472e448f847238aa200ce151c550f8670a8e30846f08dc70041bb837637721eacdc11bb90f4e0dd8dd6879f37046eb41c7835a100478d41ad800e0f847824007879e06b40e380071d550f3e1e78eee835b0f4c0d6854d1cdd0f4e19f854b1cb10cfe16e85471c850b7611c85451c5908e611c853f1c2d08e611b853d1c0508de0e883d31bd907460dd81d11bb106ee0e181bb1b8500ee007800d02ae016411b803a83f308e45c941f58fd207d40fc42a7939a198c0ac88110d0a0a9a16ac15b150a208416e4167917e059c5298ad3166e2dc20c9cb6d0e3d0196247806482ef05dc6a3819307aa357a0e1c17703860cfc6a4429b85aa0a6a1f1c3e30aa9166e7ec8fea8b2f3f6c7f445919fb23fa22c7cfb91f99162e7dc8fca8b133e040f345879ec23dca2c2cf5f1ee5160e7b08f708b033d7c7b8457d9e6e3d3a2bbcf0f1e4915d67888f248ae73c44793457183aa3be20bfce6302fd15be732817e8adb38e472645699c6e39322b2ce391c9d156e7068e208017002c6fc4559801637da0bbc55902ee348a2accd1f1a7106e682381b883af41140dc41cfa08e412a0e0d0452095036e06d8de08357036c6ef400b81b6002c6f141858356371206dc5590382075c0e780db030a362a2acc1ab1b95155e0d58dc6837341240dc4293a0760a4a14dd02305351556810829a8827407c209454fa03a104a16acff705a90f8e7fa82d4877f3fc41f1436f9fde0efa0f3cf8f03cd078e7c681e282c33e2c0b0836f1f2d05860b08fa288033c041f0c3cf1dd5075675a81d483a73ac40e941cd9d5a07321ebcea9038d0f3e00383d707c23a9c1e78ebc87c30f8476843d787ae3b7a0bfce7502fd06f673981bc836739c40d941d99cda06b2003c54d03b2001c73584011cf9001e0038e8a8a9b39542a5ce3f0a8f38a42a2ce130a7f37fc29ecde907a737540e8c1bb1b7d070e6ae819283770f541e981d1038635fc6ad81ba87a70f4c6d843d59a8a0cfe68f8d3482f732bc0bd41e9995a05ea0dcc1e903720f5482a41b9837241720f4c1e9067e0f54829433f8372416a16ac2d520160cfc80042d585aa40521f1c3e320120cfc7ff43e385aa404a1dfc3bf200e0cfc7fe43bf85aa40420f3c1e706de3e6a0f3c1611f51078e0f1836f1f31078e0b08fa483bf077c1b78f9483bf05847d041d583aa077c1e78ec883bf0f8476c41d587ae3b9a0e9c1d303aa0f3c76241d587c23b5a0e9c3d71dc907360e681d3079e3b020e9c3e11da907361eb8ee2838f071c0e683cf1d7d07361f08ed2838f0f5c770417f82fe071c2008e84838f001c74941bd83ce06f42008e82837b001c74841b383c606cc2008e808367001c74741ad83be06b42008e7e835b001c74641ab8356075406d8d85039906ae1e98db48327064c0e981c7037a36020c9c3d31b6505ee0d983bf02f606b40c981ab07c514d630d8b828a67400c2b190048a5b2a143a0880f091901be0378b8883ef2e542db81f6866b056405183348243056c0c3814702410fde7b18f6506f20fda1d0cb8f14420e82295c3c708fa0e121d1c001074514a60ad84a3025604821cfc7df073d0e5e0ac83968a4f0564351839685a32e542c982d085b7056c16d41319722141409843159712050418a42f597061aac17a4229968a2d1c1148b8884af056412b421f843e2e521a9c3531725107620d8bfd0839106620f8bbf083114965c186e1186a082a291c589172909961328b9085330a645c6428d851a2e2a060c15d018114862c48b948a3f16045ca451b8b162e5228cc849171114364228b888a17211c5c44509800223fa0b1c16315c5140e5548b9089fb05945ad44ed92fe2e32274c1670bad139e36f8b8289cb1b745c144e38dc22e0a270c8a11715136644e8b8a89af27b45c744d593d22e3a17ec00105f9134e4f58b8e89a3000c32644cf93122e32266c983171913262648b908997056c09043f587ea2e3a1fdc3fb171d0fe61fc8b8e8107056404144c782ae00ea1a0c005068113162688b908987131c5c844ab899a2e4224dc4cb172112662678b90892f14ac5c944958a4a2e4a249c529172512462938b92891b056c39a426f84de2e22138c271171109b61368b8884e709cc5c444858a5a2e4a23fcaad172111ee5578b9088ef059c5b8438987122e321bfc37f171911ce5878b9488e32c4c5ca446f96162e52236c8a31715113658a8b9488972c445ca4449961a2e52223c583172910460ac865a837f22945c541b5913e2e2a0c4c89b1715002600485d881b706fc5c180db1ac234c46ab8d591ac61c046a18d471a6e062468d80d71a39036e20881b51a8634c469b80db031100fe7b1803f1ec911165c5889d189a2282169cb8b11660b4a1afc35706be04fa06ac5c5029a0352221c0cb018a04fa220cb83115e19bc110443f96d2115221ecde50fc6379a12ec25d172110ee254813e887300e40a9442f8a562e4a1f1c3e31981) (q (ReplayFast.packedGroup 6 0x29404147559eda3f947be8fd503c61d2e37a8fc68e8f19ac0aa47378ac213e2361cb8b0d861cc239ac30f02a501065c585e900811cc604a80910e622e2a281c50317211cce457866f09cd16be2d78b8a8e6322b42f484d88a07140c622847a8e5f0524278472d8996137424c472b971e242c59282e88e532a0c394426f971209cc5de826e8e5325042ef47278686124a391c17d11961c8c5c44725971605f417086d50be51a765c8814f0b761a72390c72117151c8e054826a84bf2e0c30c825e8b5f232c2d74721919616c238fc0f9008e03d238ecb8d07fa3c72063c95d018e048c0aa470d94aa29745c783af08bd1c2624387078152105219ec6f9067917461d8832b0ba11c1629c8b910e922b443cd42b9972a164c15c4703972214e4156404b809e012c128424d8d7e0932380c15f02a91ade5c180d7037d1ad60df86b5170518ee5c78b2b0d29189e5c7869109a916265c586b316d211122abc6a7037d07a60f486268a671adc2c441df8c761adc0ef436f83d20dba0b0c6b702c10cfe299855683b318840ec41cd8c4207320bdc53302f60cfc72e41d38c42074a2b8c6210ae106ae29981aa830b14cc0c241bb82f614cc0dd40db8a66036a0d6c5330c4205ec0d6400782f614cc3108006891f14cc0bd848e85bb14cc0bd82dc838f05ec2998621038e3cba1e9c17b0a660f4a37fc17b0a660cfc72b42378a6605ec11b41d18a6605ec0e841c38a6605ec0e141778a6605ec0bb42398a6605ec11c8e308ab7002c2ad43e383d20f8a14dc1e905350efe0f483be8b1f18ec2c7458b8c76162a0f1c6b703c5079e35b8f8303cd1bf631d8fb28deb18ec7da46f38d561abc0a745c194b611da154c91505522e3a241c5c10aba120c17280088de3052c26546ef827e065c19584148dd72e3c0a786e3120a0c62374c0271c911b7e1cf86110fbe1b7a373c47908a91b9626a8c5709a51b8e4df89c1029d1b863d186df988a1e7236ecb930ace063c16b469394921a4a36cce3b051e38f236bcb95102e2d1423746d5902e2e22369cd590e02355a329cb8f1e7a0b2c32946d1971217140a6826c8d932e2c40b8b8b01ca2334625889a8d8f22f43cd46c59fba1a7c7ef46c182f614cc0e8803308790e4624a8c1d09210e3e1c78391173d1af64a386bb94ce290a35ccb930a8605cc24946a3927224f40a74285850a11622acc479075e10520f2c48b14ce0ac2005c5330ab21ae46e881e50d46002a35cc1ab001507960f28dba8c772e4c7d684b31f5d14ce6bd81391af907a62998b9282f705ec5c1861d03d11886310863b171d1ade7c38f850d4b29745c146a3830a036a124c225063a0922350cb950b6e0aba34fcabd1576055220cc325084a106234ec907062d1a6e1968479083d18263048b888d332d145a6851a8d2f2d142e3841e8d2b2e3c48a86938cde0c62348cc3505d11a3e091811b09a914be2b0852e8d1b2b3c342468b959a1d24133468586022e42341c3090cf119f64ab811b12a919e619482fc849f0cc412746758a761252339c7db0ea21f5a338c7db0ea2067231cc2250c71199e1128155121e257231bc63712b918f64c8863c87370e6c0a946618fb61d0c0c18c2d0f4514c62988b9e8cbf1f6c0aa465b853a3f9232ccfd31fc1195e0a18505049d195671d88611c79194e7a28f571ed105de69881768ca337943fa8de68c9f22f40d3464d9fba2af47ef41e59bca07946f3464b9ec610d47b244f589ea2fec27c4649815203d2323c1c103ad19166f287f11bcd190e7088e188c8316542c643039c76219471e40e19ec60c0c7b240d381c2034c2694509826a126206cc2e901b20c62266c9050a110d6e1ad8355027d07be5c684cd18ba07ba31fc623099918f630a8ad50c2d18ee75182a91d49188675189151d49140628086208c7305541a5890d0c6f30b44ad4635891a053a319c155041a246c50546319eb63db2317c55f0909133e5c6822502aa246c26746299faa3f920b7c16f02a5189e1f183bf0526153c0e0824503ad188627f8b9e8c3f214c0aa461b8eda1dc40a745d38ba62e4a30bc95718ae2562304c8530d02142a303c663082103c618b80f108f518165c4875110a21462063c955018e257215bcb8f041e083433682b68c072e3c4898b390631180630c8acd12a917d65c18a550c322e0c33788bd09cd16b645985f486c316b41b0440d971217140a6840c8bff033406384e28bfb267c4ce8ba08bf722b417745f984de2f54138421d843a086c2e145f78b6e171c23745f58ede229a16fc17305bd13b62b1855f09d90a0e112885f050517ce0c48c4b09c117c610982110b85175630680ba82832e2413d81410ba917be3be877b029d17b63bf84948bd705e409f45e98eee1dd40a745e78c1e02ea251c4a3094204fa2f2c1290292132a2f1cb8904fa028413745cb8886172a2f0c77505b511fe35f8b83149219ac37c88b30441047e23f811f062d177e48385088bbb22b41a181be8bb714e42e945d9868601022ebc4b3093a12b45c88b27089102360468b828bab2e241398bc304e9174e24a8be1090910ee253843a8a932e4409a854906220ab460b84c28ba30c1417e45cf86560bf2157c2af17290a961528b948b9b2e542de851f043a086c09f44b586120bf20a3c1470995078625b84b5027d07760ee81e102a5172e23e84608b87) (ReplayFast.packedGroup 6 0x16dc2e286d5172921ce77e85551dfd21c681985c720690ffe71a83fe90df089418e8b8d0abe0d6419684790711082e1108c2b04150a3e06b848105610a2e147828b02a521b65c789af1492134a40ccb8f121a0e02374cdfb040e37f2369cb891c4e38cc3744207971620641038b8885732e541dc82b88a431b4c29044ab898a2f4c255486b806e054a405c5bd101521a63a58fd48d6325144a3814e8bd706042f545538a7e07621c7c347071e2e7c2a9838881771ac44a380ba90cf1a34248484f8d66213a1e8c3d108a904860968120838721940e18b8290cb346c06b8d1c90c7386c71786cc90bf1ca47854381971e295433783808a132e4429d8508854b16f41d982a490bb04fc0538414901712941e1864090132024405814e90b3129429046d390322e2a12ac13304a9070e0e181770da6350a42bcb8f148e0ba2427c8b3036921362a184908e5f0784196872e9097061c0c782148e6b06040bc82148e032e44186818d17a61312187c43114521c0212bc0ab0152095c5c442319722054c18782308e0f171438343418e6a089c1a081528e130cb42e28708813f10a404f841c90932e2c457844486830cc41a0484797162034222484586760cda421c0a9107121060d98e451cb520fe1d98418907310546048416906b194c0b04419844e106420d809f02a504ae09584c88c432e3c33788348a53052c29441b38c4206ca0ecc62103b106f631081bc8adf18842b7417f8c4205fa0d6c6210359001e3108006838f18840e3483788fa0ebc054841d005e089a261cb910b5204d42618c17099120d65c78b2b06311d9e06c8154874b0e9422446a98d521d9a380c70102a5015e0658057098d14b63a9852c89272e4c24e841f8a76124a024c41f00921052230c467075e1182419c68d0cfa1862418cb8314aa1864273482f972a2cac4d9847290531a8c30b482586b2159c16c4499972204cc28284988c8739241ff84090c85094e2d482528ffb14442898152896712cc5c9478d8c4a1e32367cde50ffa379a366c0271c890e6e36786cd0dc102e67898f1501720e6a40fcb930c5e2f7c17647a18f4630b43d047d18c4a1f7c3e847478e8e2e3a038c07109f501ce03984c48e8f1d1c10747c9971e283c3e4481d8126025c3b6873f0ea61fda409c04f04e10b6e54282da90232e2413d814504dd05ae5c68389176e05aa407c8a9118e11b2403cf13063a3c523ffcb8d0ad601741bf4705815211f420a46219cd21c1473340db8c42036c3fd8dda81b7036c6f947fb9bca379c5f28dd08ff33cac1e38f288bab1abc2ea47f78b7618d23fac5ed17151fce4658b8a8fdb03240aa46f1840212c437841899716232c3bf81888c5f12b431747eb971a0174240837e8fbb199420847d988fa00ba3ebc3af08f21f1e1a287c68fa71a9c45347cf9ed23dac2028f510a951f363ed87450f411f2648886268f8f119c22f47c5920e18022b6c9bb0ad90fee71d828b1c790fe65c783f917760fea2b6cb250b1514865ca85950a4115962b685651c7638f47198e2717e638923d6ca471376290a068c4e301a2139a37ac361164a148a2c7c011002e065c19384790829162e5ca844918a61132201c19708fa0204201430186022e420f3c1e70b1d07360f3858a836706cc0e641ab835637ca310c0db1be9163e37a858e83ab1bd47e441d383a618840ea8efa8f2f074c77b472983a63bd20f1cf7f03c51c164618b828d070d541db86828dcb29543d64067838a019a348c5430e09155e5c588d10aad1a3e5c98adb093a12122fdc479068a117203cc07900ee0f6420f42df85be2e4a2f2c5fb171516d64e585b482db05b42f245db89420cac25a45d197260d3c2ed43f18b720fc21abc3570f2d143e1a684af0ba1129e4e88728870f3f747ef83870a1d0e8e25383b106120e8a091c6e5171d046e08d8b8f02461a44347430789420f0419583068be717cc5c545ab8b562e4a0d4c08d03510f5619f83d48f830ec421047bf813a03ea34dc3af0d351ef6595844a8f772d1422547b9895e12c409f47b7901a11223d6c66f0f591ebe309895a8f5b244c59c89f08f4f1acc3cfc8cb102e16b23cbc4af0cf11e4e7be81e28f2318644aa478f8cfa05523c6c7df0fa503f602c80fc8f17032405f87d68603126c262813906021e6a06bc0d717051e2648986008f0f03ec5da80fc8a6714cc2c540ff81f62edc07f46fd9ed2058637e8f7902c11e1645987788bf3007c00c8b89062602742fc465f8fbe197a3c1c8151026053a3c0cd59020a355a3bcc1b518a213623b9c3fd171915567898c071e29077e2aa81de8ee32e2c3b788cb08d91dae5c581b509b205f462882708547250c1514521972a111c60885208ed32e2c46288ab09c11d9e5378a49148514365c58189187e11b2285c50b188e14323b2c8050d0e181a1e6c6ad0cc620141e6435d86ba24fc5c64763971238942048e2f1c891b1e30c86c68d271a4c5c7431384f60c4a3b0c3b909f316642c6408589e2021427c431797221d1418b475f8fb61d443ea4523972a16e41028522879b271c343841083332e442d4830f0799019e033802b033114c629b853087ff392c1ff8e251c5d1d765c188bd0eb11d6e25785ce817718ac3b8860b0175195632a830302a9143e2878b9e8eb32e0c526861909c50cde5c485c5066d09361268b8a8eaf)))) (q (q (ReplayFast.packedGroup 6 0x6e2490cb6905e51d562c88f4503d23d743aa48c587da1322302cb891196200430248b186ba12523b0c2050ec11d5e4628d588c5718ac2ea466d8cda22c2063c0d9018e0ba235fc3630eae170a179c6bf05e5078e7b481e28a7f14fc0f148518f2e3c2a3a8cf6b03c518165c4875110a2181248fcb8d044a133c31281ee8c6b17bc31a42bb98760aea26bc66b09ad246e6ac82f71aad24663358a1313e104a60bc8128922f166414bc3b3052d0c7618e8952922b200430f882a83af0d845928446838307040eb491197162034457858890ff2e2c40088cb037d1f9e332831883ef16dc43f81f68c0b0aec61d86048ec71d8c46447e58fca1f9c5d04909970629543068732920722bc2ab490182ee0f3a47acf0b11db3c8444a48e9877223962338884917f0f0c45f41b1842a06c22cecfc51fa63f9c1df829b038216740eb48bf8b6e147a2cec24506de3f847f1829d1f7a167244bcee90a890f867088e1907c223a2447cf5d1ed9207623e80a90f0d15161eb88e3112e0ff477f85448a472e242dc82050a460904137472f9c220b742a987fd02e11bc605980ad0e8d1a1e355868683eb07d46f242c59bca1bc46f3401388f20b12007c013001e1cba386ca4d0e1915be04d881b1039074e2b781d282ff05fc0e945718ade15c2149c17f0ae1073e14981ce83830a4c0e0457d911e15f2453c88f1e9522564478f48835706ac44a40db81b622520dece61037922466f88890871f0e3c5c6430191ea0c0244fc6b3078623b2443c6b311d921e64728b8a9067035c4434825913e2e3a405c8a717051f3e45f8b8e851f1acc14742a5854a2e52341c205101518be3178b9281df150c346853b01de0a52301c539106515b64128b92833315b45ca401d803e00740cc452f893a05cc29d852e8bb7180c5c7420b84162e0a250c4a10d050ec61d885da836706cc43c453f8f9e194a0ecc53f03b123fe52386ba8dff16542234517814603d2021c35100850cd6044833482e31bfc0ec404382e2010a28ac5170a2a054a431c17d0a191fa6722853c83671fa4431417b82f606ca399c733170518a62c8862889af284c26b48fd80660f8229fc48f004e14fa3e3c3b90f8d191e1df836f0c8d225e78f889691f705f423648f1919614323f4c8f11c890be617c87e891f30ebc233845c80930cb402448f79ab204246ab43cb890e0f2a47acb91098a2f3c24d48f3921a262c4ad48c59aae042c46248f18812389a38ec71d03b1001e1de80068d9b1b345c448ef83aa3f52476c0d708fa0e1238ec8d90a7d030e06184e68aab225c2aa871c91d73c1c47148e990f2009c722489b972a16dc44d48e78886071a21ace5f03790c3e21a830e91cb232c3c1850c90bb37bc4484415832e21721e5c3cb082907d60fa8de691c73c7444b48e185c2069246fc211042604fa20ac0a508290d2e52a834a84db2f9c13648dd88fa110c1c2475788861d5a46acf210b02223c2998f490b223d6c46a48db8066386a46cc0330801104e7b18f650c960c3a122c41304890c3e517830e91af10042a9489f964a227a423c8af108d21e670d887891ab1d540f448799c4a1d8c71788789193396c0d948c5821a2e7a193c32705f9012602481ea9187031405280f48c5318a40f4434b844a0d2a460c61312ad19c64658670917f244c59280d891773f740ae8fde916f05f4465872317122f9c054826c8ff30f243ad47cf9e8e3d5c3e787f91ed1151e4658b88800f001c0d68547072a3ba2402c5450a8d200e4018805029d22c650981228dd31ba45c848a98562048a451cb8b102e1dc222bc457181e228a265c12d099517f678985fd1e29229e30886fb0a49228640d848d8ea61232255c4ab17211fce3f9828c83f70f0c0fd4815867a1492343c8150d0d11963ef86110f3908866e888a08187030c110445988ea119422c48a58fb201be040806e88af297452484568d0f1a1c3ee48a187a62282443c6b3110d228e52e8a4908b1180e33786028c8f0a6c20986468863192c0a98f6308623d92450c0330879227e48983188fe31f243a347e9886a054a378c7e90fe20552094c1290de122762e485b908990a2e71d828b1c79226e1e181748c2f242c404434b8c2e184c1a546e9826a1ba244cc19708a91b9e1e389bb0dcd21c608e80d302a9013652a86ea8047008c0264865800e151a05fc0bf09c91fe61658f3a8c8f0a4c12286468a9f153c12246e986c22c94264406380c2018a360c6e910ca1b020f4c87103d1151e3fc854682f72194374817a8afb1fe42be42478ff2091a0ddc8650375001e43286e9000d123e43286e9091d0b7643286e905b90f4e43283d28dff219437486fe846f2194374823683a321940e8417790ca05da019c6e9006508e637488650471156e374855a80171ba40058e0d1c450a4e4388292848b21c412248978ff23cca44ac6e91c1122463748e04911f1fe479a460394aa180a446c6f30ec9013602684c691132e5428d8bef088d08ee273823b01ae1152443c48108a9221622b8bc708bd187e428861e89c3035c27040438086015a3dfc2cd02021efa441c44308a9071e23e82c4835b1ba43fc8865035a151c43981c68ffb009c712415d8ffa057434f488187ca1c8a43fcb9502ea08440f948799c8e3844200453d8a7a06ca3dbcb95164e1eda42bc91310ad094e09a825290eb) (ReplayFast.packedGroup 6 0x120402e8b95164a01f42b389b30f762e240a682e100b612cc25884af0892227410385f9062a21ac0f583230715016e5ca8b25136601f4459805b15062a14379876f088a2be4047405b8f762e24170814d00ba22cc5ca85670892113444e8207045202142fc826b062a0ca40ee80a310d61864497814703b604e43b787e30f45012623c82e7172a2e4459280e5096601f4024844d0b162e242e484491046081c5c182750ace0cb425884af029a13cc2f1805b0f7a17a448585030a22144c49f405b8bc62e240a0826b03d6029c1c5805b027d01260728b830d4e0b9c5ca827500fa0f1c4d989c1137e17a423b8b8907e21ef40a084790ace0cb425884af0b8a1054024805b071511de46688170fa503965c186a711660b9c5ca807d01aa2e2407243f1840e01021b6c0a504d50dae1488448864f0f041934369840a3892173c4ad04ea121c02e80550ace003c19687f907160f0c242836d0b950ace53386b114850026173800884eb2e444898acd1706295430c829500ba121c0ca41dd82e607740ed41998e7e0a8a0aec8b508ed04964d78b2f1422215a03fc65f0f3901f6092807d0ada063c0c3819680fb2e0c03f8b95024a2da41ac85671722066403e84b108f20f140cb832d125e016c1bf8acd0922110c02b828508ae14d41bb815c833304941ac85670dba0b5c0c3819682bb244c14a4125824a0d6403f8b9516d2015425883571105049603f8b9506b2159c16b818716d2015433c8882810f2cac15b407f80fe2da4426407f86b201541e18013018a032c190832708f501ee52a878880ef1a34242406d852a0c74159406997061a9c45980ed170622cc40a405586b2159c02a848700ba021c03b807b09660fc45ca80690ace121c02e807700f60fc45ca8b6900fe01b41b5832d071501b615483f1172a0dc45c188b314aa186417a882880d312745c88b2500d200dc2c583c70332121c03d832d09620e2c22183690bf501a65ca8b91164a12cc0348b9513822e441b886e3065a183a034c58b0892081c2064037890e01742b38b8901520b8447080f70a2e110c034806d04ea076c01b831280ff12a42b6892d1105015602a849d00ed015623c8055171201dc25983f1172a0aa42b38b91164a140c5c188b30d4e202c09285c5065a0534279807f0a26057400c893e80ab23341f88b95102e01dc259849d17222c944b083f1172a01dc24e8b91164a12c41968479119a205c03d84b30552159c5b4894508e62e0c45986a7101604943eb862706d60e2c02a805b061e065c34b4961928a11221b5c36b06d212444ad845e824b2e0c09286190a4925164e089bf0bd22e0c4a2407781aa01da18ec0ed063904861008120925b063c0cb447f827e0cec09040778ace11fc03b47eb94aa186414a4077925a2e243f5807692b70f1449749479166251a03bc05d0ace121c196838b010e0fc45ca881700ee25245c88657170622cc21cc50d09b205f406b843892932e5440b8b8311662522496c3f100ee2e245ca8817119a1f4c5c147eb87e22e545c4881700ee1faa414c05d08f2159c1968195125a1a8c31b47eb878e2e0c459871f9066136221cc71f087203e23e9c8b30fa5183e3f58acd0c1e24b4414437197222b3439f8a8504b901de1f88b950552159c5b486dd05ae121423c81870d1a065c22f8b8306e2297430c829500ed252e1708b888f772e5440b87ba8d531ac43544737829a1cda435c2e100ba159c24084430a2e03e438f886b03b525265ca8b2508922a1454189478de61362047cb95164a2e0c4598567089a112c35c8a8515061bcc14881b50c161b843d9407f811e01fa3dec17d128911de529847680ff01fc2794317972a20343de41258c3229545c88b25159a140c18b8953024a0cf223bcb5f164211da47dc8fb01e9251645986a7051924fe0a981eb00aa0e2a20fc173083d19667e7829d0cb113f627e8ba0926f0d0c16c4935970619bc12f4933868615b2498c68d090924be0c7892e82db08440b640778ace12043f5845500ee031423d460185461802426c4ad11350fc625683f11135212e10381be8d7b3d6c21a88f48d3f05cc42644f58422084c1af44cb915a202426c4149830e08440a484ca801f16dc007408780fe021c1c541438286141427a447f86860b5a23dc5670dba24bc16b43f1895a2e0c42586b3149226ec5b488b306b2159c16b8485030e0d0c2ec828d160e2bc440b817d17121a7c3468b830d6622cc154847f101624c45c883f108f51a7e34f848100ba145c000807705221af43f5469f80ba16f447080a90b1e110a28bc18f030e04fc221851687e31a7c1f8484b895a2e0c1ac82a90ace0b5c242818710961a34240888508aa29741b8844300ee186414a87ea910712044414931919a1a0c5c4492f830e04fa496c05d09021fac4c9838a9257129424249298d6613623abce45037914566ac8d5702121e0428a875691eb1ca447a474f8e9e1cec3fb490997061abc484435583860d522b1c56317250e066308380924b3c842be472f8aa61024397448f8e5e123c204855286ab0f5442e432786aa0c9a36ccb8d1dfa0ff4402430386061b640fa460d94aa183414a4747924a1d1a1cacb8d1dfe0e54475492783da23923f7c20d0fde0862492c90d0c4d1ba659286e8839f0c644f883af039d248e52a8620839f10ac20e41b9839e)) (q (ReplayFast.packedGroup 6 0x14ae5c98b8b170619bc40687490c9e27044df85e9115a26cc4dd83c708fa1cb41a7852b110e221435b86a50e66182c37187f702b620b4221841117111cb65c1807b10620d7421d4727972614e449547258c321a2a048c0910546179a38fcb9306be0b5a0b7c03f000605ba383c47d11f10f061b183c108751bfe396842e8de316ec3db4055972a26cc02a402386ca008a36fc0a50fb111d606b847d0561118e23a846308b5004e1ac80128c7f2e544dd80548b172e34243832d0ffd161e5c689910c7d093e24e824e899b2e4c1ac881e84db1a8c26641e99e8a3d742c385330b22162c0f4426b84da09aa2f3c7770bcd011e02381528dbb2e0c30c893b17061acc45982750bd22e0c52a80d101da1e7411285250db324344af46d58bd21e6a364c8cb05dd149629280d10fd91ae65c980368d632e4c25882d68d3f2e54256889a83b70b8402e81da82632e4429d81308bf317e44ae460f81ae11f422d445d88fa11722d0c32d0b41065630781948d2f0cb41904687972212645fb806c8d0b1bfc5ca4461832e23720d5c47d08c106160d58de501b606146dd8be31bcd01fe4a6890d129e01fa325cb8f14aa1d1a291c52317290b3e256864a846f24bc1674033846e00ca1f8c3f1171519ee4a38b8a83ef07dc5ca425d894a2e4a0f9c53b04b904f609e81f286670ccc5c9406d80da2e420eec6a703b9016e02d8b8a829312dc0a4462b8efa18aa336c9031715173634f8b9289af135c5c7451f8cda2e3a285c8bf172912a64918b8e88e302d437842bd972a0af428f4453972a11c46338448889f142c5c442c7858e2e5215dcb89057614620aecad302b904960928b8e824312a409044258ef22e2a20bc9b50d0d05be0b78f6287f30d3c47443218b8a105a185cb8f061610941fc42f393a6181a10ec2e10cb90236197891d0e0d020e5c9836506c6113c2298b8b01062e4c1b283630676113c2e2867b17260d645c68b8b0d0a26ec1ae8b6911fe1c141928a4705e6114c34b876f015206d43b5817d0cba0c4a041cb950b9a087419080a70106023412f4697971622cc5c1468597260d941b1867b17162da419d876f171e17142278453066a170c44081b511662e0a33dcb8b0d662e0a1bfc80f171500c61c4803106fd197605487d8828319740a0467997260b5c5ef84848bb322cc2ec42eb9726112425982ea8c6b24bc171453d8f1605521b5c36b172913ee1ae853c89972e2c2f484ca86131d3439d863480bf2e442d48b910612017a27bc4fb17b213da13ec46908c61402128c27d04a1192e2dc876082df3d94325816e8c8722cc30c879a8c1f0d645c645fb8e7a1b1a132cb91093a14041324251811609422fccc2b12b117ce184849a88bb035c359845c8b9317245ca45e391661dbc36f45d98ede1f3208fcb910e922c9c08f45cb97162da440686c3099517263dd8c6b0dad0f8659283e08b63121c07b4195971a11e40ca458b9fca3f543a5879305963db22b6cad10d0914f634684948a6b05f41708b8b0daa1432294cb8b0d4e2122278c77f171501c603884f08a232e2c40685b0806700cc46444f3811a097a272cf6b02c111fe0208b8284ef0534170827688f717ac294412b972214ec0958b9088ef20340a785bb0e8218d220dc8c711a60862199c5610d71017e5c881350665011e02f80470835111e70c86d31c6a190a21dc0d708a910e62e28420883f065c383441581261d3a16dc8c3125d08e63c088f702a506ce16d89468067070c19f8ddb10ba386c11c81b300650976346825c88230cac38343f18bde23c21f0cb9516d226ec224438d88860cd2191c76f0cc10c5630c8acd0f490bfe5c984af05bd0b9e4c887ae82e3389c0b842cf827e170c02b42759706295417a427397221274198850883f315840fc4229887611fa0f9c85b050507ae5c9849d0ac2125a0bdcee90db1051e5c1866b00f9050633d8410826702240414107971204fc19d814b04e503e61d785ca80a30cc42808051059e041c07c40d586b20a3a019c1c3067e376c42e83cf00660f8470882dd02f61ff429e40858c2a1b8201bc359006d01f65c18a550c321392036c1330a0a126a02acb95164a051a01bc0370ace24dc06a814100fa00dc042849d170622cc240805d172a0154418861914aa19ac292806d0e4a120402e88c30ace0c9c497842e80db1a3429c853b01da1e740648155121a01b20a1c6651061035601b849d01aa050a0eec8d10b59050e0a08085172a01f45c486c8828300dc24e80d7028201744708141010a2e545c488170902017406b803700fa01542b3841f170622cc0a18727085e23ec19380a5125d050e35588b3010a2e5440b805d006e01f42b3868d0a72186452a811906ea171c0a182ff032a0cb4121838b0bd210e208cca550c320774482811883bb1aac45985e90de6039c3cd4119823225520a3c5bb089105063538b8281cb29744424085806e15b40c3818f03e600dc0428595040e129422388170d062e22039c0730991023e3a18914810b00dc03e8933170622cc1e1871e80b722cc49440498d66176201bcb9104ea0b9c5c1804900b6120402e8b95164a01f42b3832d07160e3401b88b300fa0f1c4e089bf0e1217a45c488870ef100de04284b3095e162c01b4085972a2c9403e80d51712205c2c5894908962a0c54285e90de617cc41e87dc80b7) (q (ReplayFast.packedGroup 6 0x13de34681ea8417082c5c1402581a200921d6c0a5075912fe52686ba897b2e2c40685e481f3119c07c44a3920e16d2216ca5510490ed63f78b8a817302e43b9439d971a0d642c5438b924a04cc2be4327865a1714243884285cb2e4409f84a3025a0ab212ac27b04a906964768803026721cc783402f815200ba07bc0590349029e05383b5026502865c789c10fcd00e61ac85c500722e5424e832d09ee146c25e862e80730cb424e84f701420cc42af85a3064e121c02980a906b20e2c01c839d01ee0b341728776864f00f45c140fd840e1daa050c0a10b8a157c196849d0b4613dc2d0835908f21cb4241832708f210b4081842101fa065a193c7770f7e110c19384bf09091dde29884848e5b0d642e2849d0abe0cb427b8485097a146c01e8b8281fb032c07e467b91b610f2296cacd0e590d6e3bd852c85c72e4c2e182e2812f025c04c88230cf5005e5ca8205102900565c68017002a0d6c3bb48019722127425546d1971202a42068be70da11fee43188c28387070c42e88910ff60f3a390c8010e41216e47e88410ac620a6013882890b305840b78f6889ef157c27b435f971a0d7c2c544d5971e2ce426a47ef91660bba1e5c5b7065a0f2a3f2ca110fca1fba42bc3b30b6e237c3fb43ab8de622cc1d5484d88021b4a41fc2a90b9d1c9645e8724905b0f3c46c41a380ba068a414ce2511b1177e35185de90372e247138027101f38bc3ab457b88fa1042026c04d171d05de0bb885d11221fec480455b901e1e221c0c381171d0d566dd843d06a90e064898b390702176a0bfc55b0af503ce1ea84010aca1b4c0bf40dd81e603720ddc80f0375200e79188948f4f3c8c453457d9e4615f23cbcf21114d15ce3cb85728e531e5c78646c18e5215ca0dece470379158e72388c8830b061470f400b830a002a06dc0db1c39100606d8e1e87ab036c005433f8d821002180c6c11c35070e0e183d483c3070c19f417782ee0f520e2c68d0ac61212033c01503c101961808b9280c70714015806700ca018a246c80309190ba61748b8e84db026c136460f8d66183a20ac81b08291cc63988b8a8edb2da43d346cf8a721b3a1cac395172508ae3b6822a8a3314645c941fb83f62e52249c49317250f861f08b94902b21645ca40918126024219ac0c506690c2654283088047032c011462b927a18aa334c76f0cbe19a235dc93b0d751cc635787308ecb27343b2457b8aca15ea0bfc43502fd15ee2bd817e86a32e2471380270ad1015e1a88056901f05dc19f44379712389c013843689232e247128409086d07860f085ce88ff1544242437189222c2458089bb138226fc5c9847f038e0dc42f8859504451fb62f88595044511fe06b847e89232c2458089c1137e2e2c2f4867b170505c616e8170866b0eec19a40dd80fa03743f643018a86124205fc619060102f605e80be90172bc4575850c82e31cbc0b847ff8d4a28dc22d46cf8d1a186414a46398e2a1c3c31c46518ca21b3c31c45f38be62e42185cb8f075e0c2a3fecb8b0bde19b22e6cb930ac217323fccb9513662d14163461581ae0a32116c65f0ede22b433081550c2a08b42aac79d02721a3426442238786088a0dfc46d188606fa1cac53b02e610ba068cb830c320342078c3950aaa238a063c0f1018d1dfe4448b888a372e541e1851a8a33158428c419b8efe10ba032c065033512360a7873d09191fde2cc87dd895a16323e9cb8f136618ea3decb95139a172201acb8f011200d22d3c907029d0e361b1838d0b8513a62d382c108d213a23c2cb8b0d661e121d8c3630761062e3e88c470f1901862b1806112fa062a3dbc47d01f508ae3a9822a850321841408b888dd33d8c5128f6489f30ecc27c4317972a26cc18b434797260d1c40f430d861a054a0c5cb8d08f2062a104c62d04110db62e38b4506d90e0e5c7838309a60aa437447af96362e823bbcb8d09021dda248c5eb09211e266e8843d0f1115ee223843481a70474069865e8aa315442ae8b9e8443088420045758966171c2bd82c6896f22ac45c8ba082db12dc0b645738ae615d44398f0a8def16dc41f43699c920da471943cf83860f3a27ac4f5103d0a0e344820994e21bda09ec20902e900a64c7898d027a00a4141479986c60d9446f470587861c12333c2251182199a3c5c7290aee3c2c12388d48d9b1b34464461b85ce2644309861a8f13376c42e434d886a3942184c093012e026c410830885fb0d3417e456b92762482249c1810925003e2b5800e886f38cc72440c1820610dc060477d8442235a3bccb8d1dfa0ff447546a1972a0ecc35045c181520cda19ec8b916be1702105c33d04151c361ac870c89f316dc27c42c385862e5215ecb950b6e0af2105c8af04151dde5c683290ffd1d365c9855f0e991d3e5c9835905d91d361ac82d68e8f18643cc41b183622e523a1c745062919a63a487a4847b295411e420b8cd2082a39dc5e90e672b343a486c687e72e2419b83f289cf198c273470d88f21c322fdc7750bf51cb630c879a80d32e0c459861904ea29543f58243121a17a4034468b915a1a2a377c14f0d4618aa1a1c34305ad01260248b8a8c3731644ab448d8c3612322e5c9d113a62e2c2f485ca8a33127421743f38b8a1bba174c0d905d2289c0aa42238b6e088a161c5b70585033e28c80cf07e5182e09c813504cd) (ReplayFast.packedGroup 6 0x6ec42e40739dd201ca0f5c587099d07a65ca8b45062d06d61ae893b1109068e77887791e890646526866682cf188c37d828282c32e247128409101d04ee5c683fd1dfa217c4928fcf17220a747df90191de21de409981e9080a0f2c3508f3a825f18641308956823f1a3424b41158d1a14ec363400b80160d42089cee9171a3bf41fe88f480e73bc43bc404985521d6a004c4890011003e5c1800f009200f2007c049170601cc5c8800f171e19bc295842c801f024400783af00e62e443a48049164e2e4c1ce847d101a2e0c457872110c22b3408980d70d5e1aac449860f0ffe11d42dd869d021e0d7408f84150c360e62089cb83115e012440686c8821f297423389390f8902464a586d080e72e4c1ce8561009220345c188af093a044c26083950c3204bc69881e117261274007856102260e546dd81c308022e0c2608619073a0ff47748fed0cae3f3c14e8f7507aa22bc7288f5105960ebc0878efd00e6224c0da84750cf63cf47df811508fa07841ea81c3080215941498d431ea21bdc21e88f703a2024208ad017027501ce089810f1dfa0b2c6988b93093a003c2b08049072a36ec0e1839d09820ff47748fed1f9e0a747ba81e1170639447a885f500e63cf416c8365022a405c0b08b830092203445786c882c32e2430f85c503d63efa097cb8f0cde2cac48482750bea2954026886b11261cf447981a701ba1e8208acb930762215a089cb8302c21aac024880d0e622e4c24e8561115e18641ca812f172612742b083951706058406b8657073a11f4024880d075e027c3078a5d022611f42b081910eee14d405287fb0dbe068c031824e8227146434686cf0bf61bcc08a81130bee02d410e8b890e4104be5c7866f1656059c52a807d0dd61dd439e85fb0a1a14d40d387a1158e1b44467885501ba04bc40c41b597260ebc3078a5d093a15841ca839d08fa0f7c20e80a50eee146434685fb04861bca0b0c049101a2e0c457844480e72e4c1d883af093a11f440688af030e17744218777088605f405286df087e116c20e82270a3a0f641ed8072827715941498577048e160429986290e961e4c0908f6d09221af2087c00f075e2e4c2b383590746220c0c382d881232e3c1658f3d1eea236c1ff84350d82091c2c085330b22217c4768f5b1eda1e4c3a58fd51fca0efc14d81c1048a0dbc7f08fd31f86058432988e31e0e3bc425c876280931a7c5c9400f9706082c40688af056a05f4368800f04162da440686c317061acc2e588af056a01245938671089620f4179404997061acc1058b69101a02445c985cb0bae01242b08b910a7210ba048c00f1726082c4068b6917061acc2e585d7115e0ad43e586c305a601242b08091149a1d7430c84e71722043c4a0839d085e290c14486cf0276298408a83a4801f082c5b4880d0d862e0c3598b93009222bc00783e7036a29342738b910b2a1682105cb93172a12b42db8935171e0ecc0ba41b597061acc457825f149a24ec33187c5099617a42f387cb036902465c186b304be293404886630b4e1802059cb830d4e02cc10545b39ea216cc0998f5a8f4f3d442c285811eb60b2c79d87e682671e5c09987a68e2b356438a8d56875b03141d648899ab2355c47b87150825201e77e8b8d10a22222078cef31e0e03c2140c3fd10c902d61d7847d0831008671e82811c75007e010801f017102b605680af100d006e05a80b7100d006600c801b0171130624e85d083d707ac24e84c10e6d22261fe88ec910f16ec3fc487d9726158424e839490f7236c3b18e50818f16ec06343d79dd2225c1eb87a68eab21f443d8a4286d310041b4834c8797091c3f385830a661d521afc64d01c1003e5c683cb001e0d7a439c3d30915023e05780b7011d21ae5c9835d12721a8c2e985e90e7a1a3429d86c690c72cac4d989f0824304841c64861869e1daa42cc47909770d6415844b9922e12ec25c83b3071a239a126c8fd0499210e27881730cf5082e05a820a8f172b1c3ce448b9c4e122c5c4461f909a03cc21a878a8733187c1cc482591b6206a114c33504510e661cc8154902729444c689569007297401243318d660cc2043cb8f1366021a198cb6906611e3e151878e8fdf035c26c47e79de206923e6c8db0879122e46d848a80932da402447918b8610ea0d2c7290349139e30c84e709951dde1d8892e8ee72e4c3dc83328ed70ebc47241e9971e3cf40f4472d8b5208c238ec0ed00490f9e5c984ad07cd19ee3a4852c8ceb2e4c25286748ad71d2418a44bf949a092c2b544a39272128a1d5c3970cca27f44f84331938a12fa04acb9106622002049c093012a0eaa2adcdd10ab60f4c33d46f186ea0dc458b46bb9712389c013871c893321647e1448b9c5e0936013884081eb2e2c2788b9516d203d402d8b82810b2b343e6865f010a055207acb8b01ea1acc5c140f582ae2e545c58291128227445b4849911462e24278824d005a00ac146817d01ea2da42458a43149a2e0a07ac0a901e912665c588b3170508c624c8230810f021c5c7427182fa232c1384421844e0ebc21046718de22e5231ac4911c22111a2dac0d705dd03fe0be88cb102603fa2d1c5950b43088c2f8868304462e245c580010422239c3b68b828afb14ec2be42a185421a943c88b828b1705242e186348afb06041c8451b8ede19c2191c8ad0645))))) (q (q (q (ReplayFast.packedGroup 6 0x1664256829685df2e240548b8f0a1e119c18582e797122da4459876f007a09b42c4817d040e0cdc1bd82e588861972012cb8b04be2e0c3b640039716097c5c186b300062e34526893b170622cc3b78619159a0344012867d0cbe1d0a104c67f0df20822156c43d0d750a0640b85c913961ef41f8425f971e21845c78b8b00062e345c1825f04cb2e242e2862b075e11f412a820102522204459876f0c3214b414680d70d561ffc12d42638252095202fcfc503aa017a12fcb8b102e232c5c78b8d00062e0c3b78619159a146c2b7825d91660ebc23e86b70562116c1ae810f0de60e4212ac5c5075e11f4054838d05622214221832b0eb60f643e040c18dfa0302128c03d1a85030606088ef1f7a0a7425c424d919622cc2b786f305dd03067e181d5018212642444227863e154424b41a9887a36ec6e88d31170603d41de87450fb62b343a341938606093421e40f59dfa0a045c640c19f9e166a02fcfcf0b2d00d61de833e80072e4c5c78b9100be081c15c8003006a03045c74035971a017c5c581931706000c5c980bb05222e0c3b78b8f172212743818139000214e41888467069e168c01a864305ca03d4131419397262e4424e8b9100062e3c29c82ad025a0d3c02f8b8b170620844118b8d0dde0004221870681832e442d485488007017c5c588231706030452686b31166034412f81a90cee064c40b8b8917222e3c2d4820709e609543ac876f171a0cc43158821049631543518a4314c20ebc25f847d0b8a106400181090e36231c13640c180be2e2c5c98817171203045c7819f89060072060cb8d17162e0c02f882310422e4c3778b910b463dd479e8e111a62175c70c81e101b6111c40b881b02260e940e9851d048e389c7178b89004e31546e88dbb087a0f3c46c8fed0fd201cc7a28fbf17223f3c14e85de814f2e54459825d06021dfa02fcb9100be2e2c5c180d711660c045c98b8f01960ed40be809d97120cd41d880a9108a04fa02fc05f172500d65c783bb0069017e02f8b8f069e06aa02fc05f171e0a945c88b9300be2e542528b8f17062e245c583b311661dbc4658685037e17c40e3405f833e0b9c5c98b8f014e13fa00ec227172214ec00e812900be04d42d483350bd604fc0118273062602740458251057e030413244ff80be04a409f8b910b860ad2173cf3d1ba234c46dd83cf1c22175c70c843d11fa067c01381e101b6111c5c987571716394442080731e8a2e3c1678113170622cc2c48f75171a2e4414e8d311e7a0ff477e8ee903c2384406d83a50bae111c2b88577048e2e3c7df8fed1f9e1772129c5830bcd067e5c9819f17122e0c5c588cb0ede1864459830117262e3c5c885a9171a127412987d1132218943ef8465073e13442b681c502721b2c264835d05cd094e5c58b89170622cc7088d310bae3864728843d1ba236ec1e7885b0eda0c045c6851b1fda078406d8447086a2e4c79e83fd1dfa3ba41d285710aee091c7e78b91053a127479e80731e8a3dd40898fbf171e094c7ba8b91053a12747df8b8f007e17ec2b342538bf6169a0cfcb8917162e345c18e511c4a34c401e851b0eda1dbc6a18f751e7a374470885d71c3238bc5c78b910a76007421e860100e63d1424e8131053a017c0f080db088e10d40898fed171a0ff477e8ee9074a15c42bb82471f7e3f3c27f85eb033e022412982130b4e05bc2b344ff9f9e2e3c113843d172216a424e850909fe0a7402f853b1e7a078470880db0bae111c21a81131fda2e341fe8efd1dd20e942b88577048e3efc70c8dd1092a125c20383650aba062c28a83d310b601cc7a2861b1f9e2e4414e849d1f7e2e3c01f85f70acd186e42b85a68c03216c42083d311ee0a2a173c2a905cd17ee23a85f78be213e22f3c1cd03c613022efc56b171d17761658566860738947178b8910820c0c42d45d783c21e22246c0bb09190c9619281528b972e545a2882e830b061436944c19f9e2e447df829d098107ae5c68a7103d5169e77e8ee910be01cc2d043418b06238c299834089cf17142808736868316447a2839d111e139a192c325068110b67e181c103aa196c21645a19de21e9c2d984ca8b3b078c0e684c089cf06e43c984e689d33ba47a88b8d00e63bc42c2838b0b660f5427445978b3616722c3c4130c6116161fe87968a270ff449244999f9e3f947f38fdd1fbe19347e9851309310c5e5ca8b3d062d15f639e87a08ad70b2c2b4c583111e13a60e684e88acf160c44784ca8acb0f542a581cd0ea2130225cc59b097112261ce848889cf21a4273454f8d561d922a0c29d0829147677e8b8d07fa15da0d1cee9034513a62c88793073a21a40dc84e79fca10b2267c631099714cc3c984c18b2221a425cc39d1fca12260e0842d877e0e620eac1d51fad10563a5859687c71d2c7eb43df9eba3dba1eacf5b0b090f2e7ad8f6e87930f542b443a587aa15921ced01707c50e6680b854e872b1a9451a845a8723119c40140ff91a203fa1b7c8ad0cd1026604c85de86a328343f243018d922e2a179c1770f99023e456808e856b15f45c9429b917a15aa141c42d171d09b64278b8a812f025c5c540678792019a135c09904d9024e0498b82837f06fc5c5426184d62e22053c203014d093e1c88b92848b1c845c542278a8213a210ec1c30601082e3f1879c82cf233435381668377) (ReplayFast.packedGroup 6 0x34c42eb8e1903c2036c223881b1712009c7138e2f1ba20f3c21e88d90fd21dbc45986b7047d0ab603985851f9e09862b38f4702f6154c728423f9f9e06ae5c98b83171a000c1a78b91136610147ba8efd10a234c40f08e1101b6175c22383a503a61474289843d053a3efc7f68dd1057e06ac2b38f3b1e8a394401e838c80df2e0c5c582391eea3bf47088d310bae38640f080db088e206c5c480271c4e38bc6e883cf087a23643f48851074a074c28e8b8d0a262e4414e8fbf1fda08fc5c18b8d00062e2c77e8e111a62175c70c81e101b6111c40d8b89004e389c7178dd1079e10f446c87e910a20e940e9851d0a262e4c3b78fbf17220d3c29c868f00de1f445b48e51007a350c7e782ac847f3f3c2d342398d662da42d641a997062e340018b8b17122e4c2418d3103c2384406d85d7088e0e9470c881b03a614747138e2f004e00747288f3b1082091c40381a9047e2e245c98b83171604a40238238847f01cc1988f45080a223c7ba87930b063efc2998fed098108e65c9834f17221dbc15a850d16d2077e18384608353384469885d71c32078406d84471036389c7178b89004e2e0c5c58b931ca221041d281d30a3a120c00e8f3b048e2e4429d849d053a3efc0238fcf01062e245c18b8b172604a402380ac81073fb42d38f7516d2020c3fa850c815b0be43b78b690a1901be459876f08d9011e5c18003171602b40238b93171208141b88b2511a205f423e80a9078616f413882cf0fba2204037823f0d7e06a45b4843f11ce032c033832b055210e450a862683530dc459286f113fe244c3134047815a000c5c583e1164a2e245c98b830b8a22dc1f28255008e26cc23989ff1226189a023ce111a62175c70c8e271c5e2e240138b8b17062e3400180ad164a171445b83e5008e394442081e101b6111c40d8b9307c2095479d8807074a074c28e824710ee05140a88f7511a2350c7f68efd1ba23d441ea81a900062e2c5c68b830c22178452a891313222b3417a826083533f3c0d48b8917062e3400182f9004906a66dd843d004a0f3c35d80f11e8a017c2a581a901ea001411c405f9eae0f7c3c981e709ca017c47781df06be12e217cc47d17260d3c2a1824f081e104446e42618d46257a056cb8b1a62000c056826116d20be2139cefd1c22175c70c81e101b6111c40d8e271c5e2e24013884110a22e346e8827285f32e4414e8efd1c22175c70c81e101b6111c40d8e271c5e2e240138e51108221441d281d30a3a2e342898f751f7e23446a18fed1726374434182bf0b8a22dc1f2814504aa3cec17c84051f9e159c7a2807301e20c343be42f997262e24341829d1ca2350c7e782ac857f3bf44288b8d100e161479d886100e50ab67ba8fed17263bf47088f510b4e218479d880707aa132c31883cb08263d5c21e88f71e8a0f4c35d80f084e7201c2c28f3b00e6097c15680f084c302b45c88b8b118e234c0be8d3103c2384406d85d7088e0e9470c881b03a614747138e2f17122e4c5c18b8d000602a41ba868304c20f940a2804706c22c6c59085fd057e3f3c5c18b8b11663bf47088d310bae38640f080db088e206c7138e2f1712009c728884110a20e940e9851d171a144c001840517220a745c18b8b1726120c34180a91f7e23446a18c4d02fa3fb46e887ef0b121edc32e8f75009636ec21e83cf0d763bcc78388e30b0a15a47a3827306410afe0be8b89015209845c98b910d063efc01388b31dfa2e34728884110a2144c7a88145053a3134468817d1fda13642c480d71eea197441b84131e76160440385330c621e4c20a839d03720e641df8fe51f9e21a2139c30d02f5012e5c8849d026a142413982bf009502b65c582f916d22d7c7288b8d1dfa384469885d71c32078406d844710362e240138e271c5e2e2c4688d4317061c5411087e910a202b43228dd107a61aec7798f0711c616147ba83a503a614742898fbf1722231c4698fed1726000c34184d115ae3f3c1fb829d0b8a159c45b8f4507ca12fa268cb8d17162e24626878d02a2171445b42f9971a0be43d88ad717122e2c5c186251722231c4698b9300060dd434188b707ca011c58d8b2117421c4c4cd861309a10c865c480271c4e384419044bf84aa3cea244cf510b660f5426543219e8a3d1c79d848910c90be65c68b89171631340be800301520dd413081510f190b065c485c5015211f4408832110720be431342bf857e0b021bac5c70b7a0dd2037cb89015211f4208806e88a7035c379870706121fc2037c2e500dd011e468817d08a611241e3847d015222dc2088081028a110c32e80470f6d0b965c480a9066e0b9224cc2a90c4d023623e832f011a107c207802285830b0408185008913067c6dd447f9eae1672187c71511ee0c3a20cc9bb0d51094e7df825286cf2e4429c849d1dfa384407881711ab2355c3c088f7061a043408580950d0e167c2d2836708fd0c7e6a18d31170618c41e58f571e8a0c7c078438d9a862e4424e8efd1c2234c45c180f102e21c54186815f0d0e0d84181430d972214e43c088f7061a025218fc88902e10c4e47b841286233f3c7df854d07be15947a8840504a50c2e11286d902a90c0e106864a85df187414a425f972212742d483cf07a636ec3c088f70a7608c2012c913159a1faa001cb930d3e2e4c01280031716097c1778b82852f)) (q (ReplayFast.packedGroup 6 0x2e4c7138b89004e02b47748ef100e63efc77e85d71c32078406d8447103621441d281d30a3a144c62a82071fda37447a887a70b6613a443a81cd1eea20442c88419073a350c0dc8399077e3f94434853f02f603d45c48483004e389c708801d1ca23cec2a98f4504423d5c47b843103c503d66dd843d079e1aec72840ad8bae386471788411ca101be6dd843d1059018e377891d04d5011e5c18b8d00062e2c0178821104631545c48047080a26cc025806317260d3c5c882b50252077a031cdbb087a2e0c728803d1a8634c45c68b9304e63bf45c480271c22175c70c8e271c5e37441e788d90fd21aec07881e101b6111c40d8851074a074c28e851317220a747ba834f1f7e3fb43b58f3b1e8a3f3c2b3404b8d6629241594047971a2e4c5c18b8b1f7e00bc1038d3103c2384406d85d7088e0e9470c881b03a614747138e2f1712009c7f68efd1ba23d4421e887510220c340238dbb079e23643f488510a26394401e86bb1a863bcc07880f504e616cc29f83d5039a1302023cb91060e2e4c24e8b89015214e409a82ad031a0b9a017cb8917062e340018b8b008e12cc0178aef00962a1454185b90ec2295448980a10ddd012e5c9802f17121a0c5c8402f971a2e2c025802f06622e0a017cb8b1706000c5c68b93005e018c0258025069e1dbc45989b317062e340128b250ed61f24024404b97122e0c5c680031716018c0548047150a2a0c23e804a80c73bf47088d310bae38640f080db088e206c5c480271c4e38bc6e8802f1b760f3c21e88d90fd221441d281d30a3a2e342898b831716000c5c88fbf00c610140568b831716018c7088d310bae38640f080db088e206c5c480271c4e38bc6e8802f1b760f3c21e88d90fd21dbc4598103008e12cc031802f1b763f3c037410384721adc11f40ad80e60cc42c28fcf01070a747ba80271fda0982037cb8b17262e0c1a78b910a7212145c480271c2234c42eb8e191c4e38bc6e883cf087a23643f481e101b6111c40d80a90b8a0c1c45b83e509ba110c38081ab05cd018e7df8b911dfa384469885d71c32078406d844710362e240138e271c5e37440178dbb079e10f446c87e910a20e940e9851d171a144c5c58fed01062e240548b8b08fa2e440178dbb0ede2e4c1a7853900de1714183817d11a222dc1f284430c921f64031824e810701cc7e7829d17063ba445985a11eea1622017c04717062e340018b8b005e2c945428a830de618ac52a89130dde1b8c332839713e202ac500805f88fa073a017cefd1c2234c42eb8e1903c2036c223881b1c4e38bc5c4802717062e340018b8b172639444208851074a074c28e85131fda020c02f8b8317162e4c02384b3069e2e4429d802f06721dbc24a850d03022da40ef405f80e60cc42c28f750906007479d8f4500bd020e0568b93172214ec7df802f1dfa384469885d71c32078406d84471036389c7178b89004e2e0c5c68b8b1ca2210442883a503a61474289804709660a747e78082815b2e4c5c18b8b069e00bc5c4804709660ce4056402f8206011c0178a83150a000c5928b8b17062e345c982530006040c5c18047005e2e2c5c68b89172612cc1a78543092a06a433c425394aa244c377833104ca02820d4c34f136604a4592847d0152171420788b709de10e450a833110c2237441f862682072e24023802f17062a145c58a83171a000c23e80a900972c943158a5512261bbc3718665039d00be77e8e111a62175c70c81e101b6111c40d8e271c5e2e240138b83171a000c5c58b931ca2210442883a503a614742898fed005e01cc2c28483003a3cec7a2804b06623dd402f404b97122e4c5c680031716120c00e8f3b1dfa384469885d71c32078406d84471036389c71780271ca2210442880730b0a3ba477888d1074a074c28e85130b66171445b81450bae38647178e51108201cc7a28f511eae2e4414e8d431fda0c44129817b0862012c2a9405f880a223c3c985831f7e0734260404b91ee0882017cb9317160d3c5c8853b026a23440be804709662e2423e80a9090604a40c685c5060e22dc2218145005e1edc1be81530096040c19d87bf0b3e16942a88492809329543e78084808f2e0c0018b8b008e012402f8b8d08fa0f0c459876f004a08e435b838480bf2e4c0248b890d062e42024cb83171a000c0d4802500be000c0d48b25136611cc5c18b8b008e0f8417c8b931706000c1a789b3164a2e240948543049e0d3c0c0892713fe103c23080490c4d0be62f18b93069e1dbc45986b713662c944ff886108ae1cac22983b480bf2e0c0018b8d035200945c1800317162e4c02381a907c23dd45c484831c2234c42eb8e191c4e38bc01381e101b6111c40d8dd1069e218479d82ad1b76178c21e88b30ede0f3c46c86b70fd20a1422c82bf08d63f3c01e805f11760e1c166865c80bf3d4469881e11c22036c2eb8447074a386440d81d30a3a091c1ea8b89004e389c7178dd1079e10f446c87e91fda000c77e8b831ca200f435d8d43063e03c43c98f4503ce3d5c02f84b90a9623bc07a83130df90ab65c9812905f106a60238d3103c2384406d85d7088e0e9470c881b03a614747138e2f1712009c7f68b83171a000c5c58efd1ba22e447df829d035236ec21e83cf11b21fa4428851304723dd40378405055a011c0d48dbb00de2e0c5c582391c22) (q (ReplayFast.packedGroup 6 0xaea0b3c017171a01740ca8b9282bf38446dd81c31c320744708885b0879022e5c7815f011610a41d782a90541057e5c785a9011610a41d783f4804338446a181771c3238bc69880211082158c002828b006b23dc19f402182ee38646988b831c5e21042b180210069050e5b48481097503f606d83a4815b1acc45980fd00b5014e029839304f102762aa87a0802f005c5c886a100062e2c5c88b93093a1dbc2af8b83002e03541ac80ad11661864498846501da182c38181031706000c5c98017171603545c8876f11660a34465835902fa120415880cb0139040e5c18619171622cc5b48a4d012e0b4c068878e815b02e45c8401b8902110c158401980a604242d8401797262e4400c8b95094a2e0c5c588b300361acc0568017172102b65c485210601006e5c18b8b11661dbc00c8b931722000c0568b891196006a056c0191726005c5c8401b972a205400980d71095006600c8b911726000c5c1801b015a1db45c540ad8d062e2200dc0130d062e2c5c4876f1166232c30a4019970600f45c1801900361db45c5401b971e040c4d984051eea2e4c001855f172212741ac83431fda350c79d8d3103c2384406d85d7088e0e9421e8dd11706006405c8dbb079e386447e80ad03a6006c77486c1048e24c430c829d1f7e2e2c72888b302ba216c23280ed0f3a228c77887e706061f845b28b1b12360b7439788971e8a3f3c2b341039eea3d445c980030abe2e4424e835906863fb479d8d3103c2384406d85d7088e0e9421e8dd1170602e46dd83cf1c3223f405681d300363ba43608247126218645c78fbf17163944459885b08ca03b43f387a701c214cc31887930981006e00185ab172100665c48b93172200e400140079c2234c45c188050032006c0af83fb000d03d65c186ad028503667a88f450b6611fa067c29f0f162e8205cc49d0abe0d6433c408d89020cb420f4083878e26cc384406392f625c4521401f94be29a43598217096e231c14640199c22201400f801901720a2c031406f9ba201ba031c7810359018633980610ebd011e20984ce805f1614244400380061a7c5c9401d971205f4468847d0152110c452400380062e345c18b8b003a00bc0418047004a2e3420b862b102e232c5c98b910b4617bc3778753033a146c3ef86190ea62d144d98a55101621e41818aff059e22840678795011a197a023cb83171a2e2c00e808300062d144d988cb008e1a9c0b3868914e20824319851a808f000c5c5801d171a2e0c3158083082e011c03140ad8eae20a40de4063971a00bc1fe8efd1a62078470880db0bae111c1d28ee90ae215dc728843510be24945c18b8b003a020c0018b91053a3efc6a183311eea101452a881711963fb45c98e191ba203647288b831716007440b88cb076a2e4c5c8853b17062e340018b8b003a020c23e802f07fa3bf469881e11c22036c2eb8447074a3ba42b88577086a217c4928d43066229547f68e191ba2018c1ae80ad172214ec1d780990c1d02b679d8113015a01cc0c983d31ab2355c28d863881b336ec21e851b0c320ed41e7885b00e60afc7e785671e8a3d1c79d817b08ea05c41ae88f3077902b65c8829d1f7e0cc47ba84051e763d147e7856681330fa426140839706000c5c58083005e00743b78b8d08fa0f0c5c98817119614345b48025076a2e443f6843a811b243414a4083971600740418b83171a000c01780251f7e1db47ba8dd11a6236ec1e7843d07fa3bf40f08e1101b6175c22383a51dd215c42bb8fed1c32394421a885b10be144c0398ef10f4e16cc29987930981020e5c6802f1706000c0128b83007a2e4c5c8853b1f7e2e3401783fd1dfa34c40f08e1101b6175c22383a51dd215c42bb8e51086a217c4928b83000629545c5801d102e232c7f68e191ba2350c23e851b0eda18641da8f75053a018c1ae88f3077a0f4c0c98fcf0b4d018e5c9843b081e093a023cb25110d00be5c18b8b005e227c00e881711960ed2017c003005e2c945c98b83171a2e2c1a7801d102e232c0238b83171611f45c9834f003a205c4658543049e13c40c08179081e143421f8b69018a110c44287b906e6173a023c5e311661dbc28d824d0eda0ed445186b7137e242c3b58b6516be115c18c80d905d20e6c32f83a1053d00be0178b83007900be7e78b9317062e340018b8b17221dbc29c834f0d1e350c14e83071f7e007440b88cb1fda384469885d71c32078406d84471ba23944286817f086a2da428e8f750ed63cec123802f1b7610f428d818b079e216c1b380e1100e3d142b3402f9726127415a833908c100765c48b83171a000c5c5802f1046208400e8371160e1bbc031826b0b720cbc382401d803a2e0c5c68b8b005e011c410882300bf128c3774047803a2e0c5c6800317162e240178821104602a402385e3164a18ac52a8913159a1a8c30c86e300be1764335830a808f00bc1038b8b003a2e0c5c68003172620844118b8902522c9431589130dde16ec3718099065e0234160401d9dfa384469885d71c32078406d844710362e0c5c6800317162e4c7138b89004e00bc0568851074a074c28e85131042208c62a8fed1ba22e447df804700e618ac2c286e31f9e0a7400e840500963dd42b48f451e76067c6dd843d079e2364041401d97222e0c5c68003171600bc023829d104620847e78d311c22) (ReplayFast.packedGroup 6 0x3b40aa412187b60f64262411f971e1b8c2ed411b91da0d02082c47906b2216422a83c70bb503365c785f4817b2e0c5c780870cde295406140b3816607aa03fcb830c3222f45c784a9010e147c3378a5500fa033438880bd08ca01fc0918137020903b6337820d01d904662f4814f0d461752064cb83115e2e3c043866f14aa2424595807d0dd603242be411189461cea080c4a30c560d6c13f888d0ddd00be1e185b7172612b40888b83005e04042db8b9307861fdc04e41118c822e42084cb890d02214c2274105971a0a240f78ad90431021e5c78a55010d02765c7866f013904061e182c3172503d65c8872481e313c428640ed921a218a072cd310bae2e0c2ad88db1ab2355c3c0870f03e9031e165888e814b0b2c2c1402f972600bc266800302e605b41718159095a0b7c1b28215002e158408f887d06ba2e345c180a5172612b427c40a5971e244c52a860d03ae226c5c7891306e2031a04fc0e50ccd02765c78371050502262e180890d7d022e3ed87450ede0c52034c7db0e850146566829504b6241c36a4035970622cc03d8034805f2e4c01784ad0a1500d65668b830c3203d40cc8266805f005c5668b830c322e2c459802f171e0dc44898a55164a1f3c4a9811b0ede0212017cb93095a13e200bcb91002e12745c94017802e00242e88b9080533bcc078802e8013059c00b8b91001200a443e8b8b172a127c3508b8f00d215b45c985610292125c0c781f6805300245c1803c801b2e24465862b02e100265c9869f002e2e4443e8b8b002e2e0c4598091102e1dc400b8561172212740288b8b16d23dd45b2800d1ea23fb40b383fd006a005c01b8efd1dd234c40f08e1101fa036c6dd81c3088e15c42bb80091e76091c5c1861914aa22cc17a815d1a862e4414e8fbf0d1a1b3c121890d0bd2062c076879d01ae0ef4728815f086a3bc43d3807310a214cc2d98f450f263d5c20a8029073a07041cc83bf1fca0f8c7e186fd0dd20de417880e080a314642428363033d00a62ca81c70be2088a006cfed002e2e4400680510a3213c4014801717220034028849d0b2a174c2f88222805302445c58035002e00dc0048f3b1a62078470880db1b76070c2238e51086a044c0288b8302ce0cc47ba840513660ff477e8ee901fa15c42bb824702ba22cc6a18b91053a3efc40b86d7084a143408c88cf1f9e2b1c014817f0acd01465c18b8b02ce00d400b861914aa22cc17a8b910d1a090c2f4818b0f3a1abc148850d0f65003600b8561172212740288b8b16ca2e0c0b38035002e002430c8a5511660bd40ae85611722127434682430bd2062c07680d70de6056c006835d05ae063c0cb847d0319014628c848506c6005c0cf40299ab2355c4d9810502121c5c17b809504322c6c24c400d93662e0c30c8a55051218f4409834b0606051c38587ae80132e442d48b8302ce2e2c01a849d002e00245c18619171600d452a88b305ea059c00b8561172212740288c55001a0edc1dd892f085e0b6427b8365048608a42f4809c801b005c0488b8b1706059c1988b910b5200d400b849d168a00a40c384f1011600345c8408b81c6174c1b185c308860292028c01701222e0c5c588b3114500261d883af08fa027c02883af17220ec42d48b69001214640c3892f08860292028c0511706186452a868d0012090c36e40518a3208c404584f1125e035c29a86de80130ebc23e809f00122e0c30c8a5511660bd45c8849d0d1a14dc36782430daa0aa44f181391062126c06b846300a102962318b9108fa0024052845b0f0e0fa423488010a02040402840e3970622cc30c8a550d1a1b3c0c589e102321fe204ecb830c32295445982f50d1a1b3c0c586d50f3a24344f186f31116037407182ba80532d945c1861914aa22cc17a815d0ac22e4424e82d7085e13dc1ae86cf047a1b54409895705120aa44f089e313b617a409c8029013a126c03e8507022213f201acb91002e2e3c01a8b950286005c5c18b8b17222e3c01a849d172a0ecc2d485610c3222cc15c82130be20abc49b89310f3604e4090858a82870ae42f8852e82432e4425a84df0be500d65c8801710fa2e2c00b8091170622cc01a88a2801315842df8008806b3cf47748d3103c2384407e80db1b76070c22385711722005c5c780351ca210d436082471fda2e2c048881708fa0ebc1658f51053a3efc5b4800d1eea065421f8143022604842c186311c4a14cc3c98021082a01cc1ce88350859022e2788097031e22cc5c882d3084a2e2411480010ddd01b62b0814d0ede082c0ed40359fda3cf47748d3103c2384407e80db1b76070c22385711ca210d4360824717062e2c0b383311eea18645c88b8f0b52005c2b0849d1a860a741fe8fbf01220ec416583af08fa205c0068193032a216422d82b11dfa044c09085831c4a14cc01080731e8a223c3c98415073a07041cc83bf1fca0f8c7e186fd0a9a20140cf8a5d085e13dc30186cf0116255c1548991132601b432a8325006a154a0cfc47d125e072c0e488c2832b005c0488b83171622cc06b830083270d740c682d7030e110a006c3b110ae00342c540d99e7a3d145ca80d90ace2da47ba418d86ba24ec22a418b9706295434686cf01da1e74486852481b33cf47a28583171e03641988f750ad505fe0af81a282ef2e0c30c871c82e32e240a787830ea6)))) (q (q (ReplayFast.packedGroup 6 0x47428f82c500fe14ec43e8dd10bae061400585710aee091c728809b086a350c08985671e8a01cc24583d30f0223dc04a40c59ea2003c6e885d7030a002c728815f0ae210d46a185770226091c1ea85a7099618c47b18f65087a122c18783d280ff2e3c0178b9513662cac5c583230ede01fa04bcb8904c6025a059c0c508f6110a04dc80d054e29c4316866d0ffa066c48e893909d9025e7138b89000a2e4414e8fcf005e2e545c58fed00da2e341fe8efd001220345c188af1f7e3dd47748d3103c236ec19183550c3210f43b78401109a0e942b885771ca219b421a8d4310be249423e840d075e37441e7848b1de201cc15f80b90bba29543378f47047601f40bd835d03b2013e31c8d56809b01b40178b8b000a00240918097009a2e0c5ca8b89115e228a026c47d171a2e0c3158b95101a22bc05485c5009a232c2708081119603c45c8853b093a0ebc41c842f083a116c26d8120809b2e0c5ca804d0b8a2e4424e8131016a02a423e83af083a108c21383b109061274406852910920b94307817d059a11a40788226809b2e0c5c7866f172a2cac2e280a908fa2e34315880d115e14a442480d70d560f04026809b0ef614340be872304e20b940274081971e19bc595880d10921434355877b0099013e07d814503fe013c073815306d60f1c0404097800a2e44091853b093a0a747e78d3103c2037c2eb8401074a01b45c683fd1dfa00bc5ca8b8b001220345c18fbf1eea3ba404b8b890c0a18d40f488cb0ae22e3c79e80f10aee04c41238407116205bc7f680b31a8603940b0885f02363c1c77887631ca105761f488c4812f00145c881230a7612745c5806d171a2e0c315802f172a002440688af0ede14441bf809702fe228c0368b8d07fa3bf47748d3103c2037c2eb8401074a37440c285710aee00bc5ca8b8b000a00245c18123115e20343b787ef1ca210d442f89251fda1444469817d03ba350c30c8b91053a3f3c7df81711de201cc05c847d01520ebc52a866f062e05743db818d05120bdc03e417f91a61dbc30c88af171e2954595866f136605741c186eb08360d4439e8ac70f4905c671380e51c5e1b32091c12300da2e341fe8efd1dd234c40f080df0bae10041d2843d1ba236ec1e788db07fe15c42bb8b83005e2e545c5800500122e4414e8fcf115e3efc7ba88a3087a2e341fe8efd1dd2209442f8925087a39442458fed0b4d048e5c18b8b000a0024457802f172a05fc5c18b8b000a0024457802f172a228c0178b9500da2e345c58b83000a3efc00480df1ba234c42eb8fcf17220a740918fed06461dbc06483fd1dfa3ba40f08401074a10f46dd83cf11b60ffc2b88577104a217c49281711ca21444245817d1de201cc05c80a9075e11d4307833707de1afa0bfcb89114505c60178b9517162e0c0028009101a2122091cb83005e2e545c5876f012d037e5c1802f172a2e2c0028009115e103445140b982662e3c16580d880db00145c8802f172a2e2c004806d090202e401bc8cb06b220345c188af064618643b785b5056211541348b8f078e2cac3378909006e09d4091811d00fa013406f87530a79057e4848b830cde2cac52a880d0d4e19b4220877b0dda149c375414786b20e8c00d406d800a2e2401c8b9080bb12041ac82e100ba145c0fc806c8253157c24e867881432e3c5928b8314aa244c050866f12120d6c02640d1865a157c1ac8679095e12c42218883028e103c02c834910ce0bbc26340cb963e2b2419e402397121c241938129065a0f1c2078197171e008c5928913058102ae05485c504ed02962a680a481132e541ac855f018219e45c784b3164a1fe2042c5c3093a0ad429d81350b5219e409f81ed096a136c1d34005970602145c68025171e0ebc23e8b8b159a186400280d70ffe09640444005970602145c68025171e0ebc002847d17161dbc459808b159a00bc5ca815f018a032c146817d11962e2405483f2810b2e0c0428b8f14aa2b3430c891312a600bc5ca8b8b11660d6404580ab01ae1b9c3e7886e81572e0c0428b8f14aa2b3430c891312a62e2c459808b01a221ba042cb83005e2e545c583af000a1dbc45980d5051a232c3848b88800b2e0c5c588b301162b3430c802f172a02140028b8d0c56128c1488089049a02aa042cb83171e29540424089875e11d4379815b011105b67de856680332e24054835908fa0cb42af85c500622044210400597161dbc5c188b301162b3430c802f172a1c3404280d50fe62e240548b830e1a00bc5ca8b8b02ce1dbc459861901aa0a3427180d102fa00640608004810b2e2c0178b9517062e3c0638275164a244c4d98953029217fc4ff86af0b760b1a002c17d010a00141bd40ab97122e0c5c6862b172a128c148876f11661864146817d02da05c4593874905361eac16a847704fe181c33180ab03fe07c20b8c003066a04a40b985c3049e0bfc0d7823682db1a2c37087b30005030624083590abe03020b3cb830079057e30c845b031a0e42063cb8f13662c9418140c1856219e406280cb0f71029606380a50f26079c0604041972a205c3de80408223153c088415998d6112a0a7c3b706ad05265c78b250815051e23c889882872e3405d88bd14ce24ec1e68661044a247c14c8c31123a08cc0a7848d01ce0e7a072cd311ba2039209bc6030e59039612f80e481db) (ReplayFast.packedGroup 6 0xb2456181630bf22a2454a8448804b001c0488002800f006400b8005040e2e4c0038b8b006a0d6440f8b9306b20f84259855f0cf1001e5c18b8b00322da43598005040e00ac00380171726121c5c7832d0abe0c9c5c488cb031216bc28680250ef6092c1ac8009069200c42e38839008a1ee403880b4805700645c58b83002e2e3c003800516d21acc1038445115618ac49d80cb17262934196855f064e2e2446581890a1a00943bd824b00121d5403185c7167e0b2417d84a70ab22b0c1f889570db6095a012c211042615fc38f4023919610ec1da401997262e2c0038017000a081c5c1869f00462e3423c832d0abe0d641c4802514aa244c1a480190402023200ccb8901a2232c4898a5506b218644598acd00f609343b789530032045c4d38048804b008c0038b8d06b22e2c002820717062e3c1938b8911960062011cb8b0046000c048869f002e00141038b830c3222cc5668025171e232c3b7856f01160972011c0071716005c0028b8306b2081c0128b8f00320c9c2a34007800a001c5c58b8300462e2446582070d660ed2013c4f51725008e5c18007171600141028b95040e16244594021972612b40028213042224ec2b08b830d66293417185f102e613c403b88b302ed001e0028007172617c400b8021171e244c5c18a55040a2e245c588cb0422081c30c88b3159a022c01283b512a62e3406b883305da12041e882150056135c1244021800a001c1028b891716232c1038b83172617c40108007172612b400285f1077208145c48b8b1196005c1038b830c56221452e801900060b7c30c88b3076a1aac0284021971a0a3c1da4019851e0ed2003cb831716005c0038019171a00141038b950946093200fc20104a900665ca800717062e2c00b8005040e232c5c980890bc622cc04583b501aa031a003c0070122000a003c007002e00645c980c1000d00665c78913170629540688b92802b2e5452a89b3164a244c02a80090d560eaa003cd3103c2384407e8ee91ca20a4c06d8437086a1b045ca8b8b1726005c0b38e271b760084778872907162b345c186191166099c39f8d430bc6022c01f80c70ede1b8421e8481000a2e2410082030b863fb40138f75040e3f3c2af8007116618643d9805d0f6a0ed400080150d560462003cdd100de154c2a283d7000e22cc045803f172a031c7ba84a30c56017c01286f304fe050479e801b0d8a3d14250816c800f3bfc0038f47014a3cf452a89b3164a244c4a98919063a09240b5805906520cea004cb9502b211ba002cb93005e2e2c00c8009000a2e0c5ca8b690d662034424401997062e2c002802f00321acc5ca8b69101a212200ccb83000a2e2c0178b950eda01b40198b83005e2e545c580050032007c011406d881a000a00fcb95149a2e3c4dd81490636199459286b316d201b45b48b8f0d660c6c332882105461eb452689bb0292244c065812513ea129c14885ef07522b0c00f406d8c7e112c4a1804d93ee1eb200cc01917062e2c002802f172a00cc198802280672e0c0178b951716001435985e311662b34045876f0205002e00485f4800b00bc5ca8b8b009a01b45c6800500122e44005807f000a2e4414e8fcf005e2e545c58fed00da2e341fe8efd00123efc7ba8ee91a6207845c18033001e175c20083a5010a025431a85710aee394421a885f124a169c3b180e504a1021669881e1000a00245c58033001e175c20083a51ba20ebc23e800b11962e4414e8fcf005e2e547f6806d171a0ff477e880d170622bc7df8f751dd236ec21e876f0b6a0f3c22d88db07fe15c42bb808502c2217c49285a70ec6394203fc07f10fa026a03fcb83171e19bc0178b95165629545c588cb171a18ac40688af00fe18643b7800f012d02ae1e388191452107204dcb83171e19bc5958a55119618ac40688af0c321dbc04bc2750dd61d4c115873d033a2bf406981a6812b0ebc5c883b108fa127405480b3083a0ac422d83dd07b60f6409586be810b0ebc23e8b91093a120c054841d07b60f6405f850504fa0b3441b803c806700145c8849d006614ec1d881350b520eb404285eb0dfd00ce0178b9500162d145c588cb000a2e4424e829d1f9e3fb40368b8d07fa3bf4004880d170622bc7df8ee91a6207846dd832306aa186421e876f0b6a10041d280330c6a04242b882250aee394443f803d086a217c492847d07620ebc3ff818d08b6255c31b82a900ea37441e788db0ec63bc403980b911e60fb4116407589ee07240e582da806734c40f0835508020e940178b9517160014004880d17222e0c457800b119616d43b7843d064636ec24e829d1f9e01347f68b5f16ca01b45c683fd1dfa3efc77484831ca221fc01e82931a8615dc04a843510be249423e83af08ea1ffc231818d08b611a40198483093a02ac40e807509cd00ce6e880971a622e4424e8b8300661e0447b81370779025e77880730172038c1f783e907da1afc09684c8812b34c40f0835508022e0c30c8dbb172212741ff821d1ab2355c3c088f70b52043408587170e3208c42988165019d002e0028b91053a3f3c0178b9517163fb40368b8d07fa3bf40048fbf1eea3ba46988b83012e2e3c79d80c5000a00245c18097171e19bc0178b951656295479d8b91093a0a747e78b8b009a3fb40368b8d07fa3bf47df8f751dd234c420289b30fa6)) (q (ReplayFast.packedGroup 6 0x6d452e8c5f09f6006c058861306dd006e0aa890f12a61862009c009171a004400280130a76006c3cc868e803700245c6800717122e0c00282071716002c0088013095a0ecc2c986990212181429d88cb115e247c2f885ed0d6e0792009c011095a2e2c5c48b8300122e3400588cb000e18141d988af000a081c5c88101003217c45c680130d1a07142f686b503ca247a00cc8530d0204f2009c013013d00465c4800b1706001c5c58005040e2e5400d8b93000a081c003800b17122e545a28109171618142048d3103c238941e48009171a0ff477e8ee917063944149857700321a9c6a18011048e249479e885f004210d438a8645092206ec200401197062e2c00c86a701ae2e245ca8e5100122e3400580070c0a00141038b45021208940808b9111963bf47748d3103c200445c18b8b00321a9c6a18b89172a3fb47288fcf00122e34005800702022e4424e829d1f7e18142048e251dfa3ba469881e10a7621f409880e50bae05bc7178763080218d43ab8ef100e6217c09980d9075e183c09a815c80230d5430c8245080218d421a885f002237441d7847d07620e5403a818d12ad006e5c7838114aa19bc2e58909082e2cac5c88b930fa612cc37580e901ce045411a822f099100660038b89172a2e2c46584bc8023001c0058b89172a2d1400282070c122e2c5c18009171a04447df8b911b760a747e78009000e34c41e78b8317161a9c6a182f30ec601cc7748ef10266002c5c48fed01ae2e345ca83311eea389445785dd1e8e0ebc23e80b902f61ffc0c6866f00fa2cac328848f011e013a005c011000a08140038b8b000a00445c188af040e2e2446585b50036004400c8d31000e2e2c00785d703c21004005843d1ba236ec1e788db07fe0d340048b8d07fa3bf477483a50ae215dc42f892510f61e9c5c187251f7e3bc403985b3039a2e445c48f510eda3dd47f68793003e00440038b93000a17d42f88474803f20d47e181d50cb6150432c864680372e3c49a8b930be2071a008cb8b000e002c3b78b830c320c8c0048b8d0c5622bc0028207172a004400d8b8f14aa19bc59582750dd61cf423e80a9073e193c3d188710156037200dc0111726001400f8b95000e2e0c4884011800e2e2c0078009171a2e545c1862b1712232c00d80071716003c5c18b9500162e243b68f7500122e343928fbf1fda0ff477e8ee91a6207842eb8401074a10f46e88dbb079e236c1ff85710aee058442f89251ea20b2c2c0853300223bc403985b30f26130200dc09b0101004621e85d71ba236ec1e788db0ec63942005c00b17060014003801100361a7c5c9401b971e29542bc857f013a0dc45c8863b026a132429d8b928023002c0088019876616dc5c984ad02e90046002800b17060ecc0038911172611f42db85f10422239c442801100f2019a005c019016e02bc5ca8b8b00122e345c180070c5622bc002800b000e00645ca8b8312222e4c1318009171a001c5c5800f1712146a005cb8f14aa19bc5958235045e006c5c88911172614ec24e84c90c760f1c371815b0e7224545c4800b08fa080c3c8401b8612047a00ccfcf00122e341fe8efd1a6207840038b8b001e175c20083a51dd239441498577172a2e0c4888f751ba23d4400280191726006c012801880372e3c79d8247004e2e447df829d00362e0c0038009171a2e2c007862b1196020404d401b830a10d408983d500361a9c6a18fed0b4e132c31880e1087a1c54439401b800e2e0c3378a55172a2e2c4888f751ea222bc0618fed0035009e5c7862b0bb6047c1018201078e2a143a085c303e6093c2bd85ea804b001c5ca8b9317062444131401980122e340038b8b001e2e545c1862b1712232c23e80271ea200245c683fd1dfa34c40f080071716003c2eb8401074a3ba472882930aee18d421a885f124a0b2c2c08b95170624441d780251fda2e4c7e78f7508b600640128b95000e2e0c5c5891100122e345c483af08b60d6c01586f3021d00ae0038b8b1712232c00282070bc900665c88fbf0a760a7426580190226026479e40278102026a012c007171600141038b891196035c2f2402194aa03b200ac53b093a1322009c93b0321002600480070bea035c00a8b8b126a004c5c94015800e00545c1802101ea00e45c940218012001c5ca801517122e4c5c58935090200da00ac015004e001200ac01517260d640944015801200845ca8007171624245c18005040e2e441c0801517262da4060402180422e4c1ac881e80432e4c010803900122e44489802517262e0c52a80d0804300945c9835917162e240948009000e2e545958909170622bc5c8802106b6028406b86e310fe1b94278842b0e9a15d434d4025800e2e0c48884cd172900860038b83172204145c9401b81c2133a004cb9300122e3c00d8b83000e2e2c4578005040e035401083011712086c0a34021971e002400d8b83171603542c98007000a081c1dc8b8b1222029a00dc01b172200245c180070e6613c43a7401b899a002200ccf51059618c2004c01900122e441ac8b8f000a1284155806b003500665ca800717062442004c009172a001c5c1891080132e3c5c1800701821c92003cb930d3e2e2c01288cb000e2e345c1862b002e00645b480cb0d6624ec0018a4d000a081c3b4850d0ef61f0c3d4824b148629840108009050e) (q (ReplayFast.packedGroup 6 0x2e3c3378b890b721a5425584dd04de07fc09c859502d10046562841a801f2e0c5c7866f0632024c30b400b80022e241028001172612b45c485b91706001c5c68b8f000607f40db80050a8619bc1a7876f0cf20ce412787350302087c2c68911110a295c238811d0d2a197c120826f002613bc17e4007800a001c2d58b9080132e3c37a81b70fe1001e0008b89040a001c5c185e3090200141a28b8f172618bc256868d0dea06dc2ec87f114ba29241e1845e800f00041a3800480032e2c5ca800b000a00240038b8300022e2c00b8b95171e2c944d9800f000e2e545c5800b16d200145c9834f0b9a000c2af8014801f2e3c2f188b30ede01a4181400b8016001c5ca8017171e2c940008b8b1366003c5c1876f0f9222cc024400f800e2e5400b800b171e2c9400089b3001e2e4c0028011171a150c25981a0801f11242268207001e002c0038b95002e2e3c0008b8b104620845c18a490d662e3c4d9814905460132008c007000a2e4c1a7801109660ccc2a181a1000500460038b95002e002c5c78b2500022e2c4d98b830892113410388211046012c007c00100162e3c0038b95002e2c945c589b30f7600145c98b89001e000c2af8014801f2e4c1a7814d05c2010c1b6877280172e4c00780070016000c00b8b8b00022e0c0488b95102e17243de89cb0bd206cc41d850c801f001c0008b951716005c5c485c9000a0d3c23383c713962e0c22e80408017002c3eb800480172e545c5800f0ede2e0c4598589040e09b40be800500160d3c5c485c101f1003e0038017171600045ca8b830501001e5c58b95000200445c7876f000e0014007801917222e4c24e834f056a0ce40ef4019802200041c08b8280272e2419d813f04de028c0a88271033900460028b93001e0d3c3b5400f97062e54488400d971e19bc0c18465041d001e5c188bd165626cc52a8661056e001c232400b860a053a000c0011725001e0028b8312a212a2000ce511716003479d80111ea23f3c5ca80051a6207845c1800117223efc00b829d1222203400788af1eea37442eb876f0aae350c7f685ab171a3bf4003800500022e445c18b95002e2e2c3b785ab171a2034007800d1196143404d40079712389c0c280f3000e10d46dd851d087a0f3c123848b100e214401483d503b2132c38a88f70b0d0006008800d172a00640008013172a0044006801900022e240028b8312221c94003c34f08fa150c127818102f2103c2088460800300141a7847d17162e0c40b8007000609343b680010016256c01140079716205c4658005069e2e0c457824d0a561dbc48586b7000d0066002834f08fa00440068fed1ca22e2c79d8f511f9e2e5469881e11706157c2d586b91f7a37442eb801b000a2e2c35c85ab0abe0d3c23e8b95164a2e0c4658817003200542f18023049a22cc3b78061078e2a0c48586b70a06189c22b81270ecd006e5c4818501e617140548709086a163c34b83c500ca36ec2f1843d007a0f3c2458573048e006c5c5876f116600f438480a90b8a2da42c4826d08a202b4103817d110203fc07b827b0805006e7ba801f000a0d3c2af80650ede2e0c45985e31712020c24186b9065a11f4592866f101a1d240ff864f003600840be82cd0d6e115c1428459115221c4069846b086603ac0ce838e80432e242e28107005a03da00fce110d763bcc0d283d500a622ec023401b8abe00141a78b830e9a093c35887b90d22110c30e803a80332e545c5881713761acc5b4818905d500561a785430cf2093c25884af081e2372009c091000500365ca800517062e2c004800d08ce0ebc1a7845d108e000c048879e80232e3c0028b95002200245c5401180222e545c18013000602445c58817119614343b74013971e2e540028b831716211c48880d70e0e0d3c5c94011971e2e54002801100122e2a008cb8f172a2e2c006c3271712232c40b8b830a1a1dba005cb93069e158412783eb06a612bc230844300ae0ddc142400996d221845c9400788ae1882002c005001a08145c98b950022002c5c58007000a2e0c1918009171e0e0452a8b910fa608d41178014801300445c58007064600245c68b8300162e541988263001900460068005040a2e4c0058b83000e2e2c4578009171a00145ca862b00222e4c5c18b8b00122e340058b9506620034002820104a900465c78381010e02f452a866f16562e4430986ab0fa61bac24e877b019204d40778235099100360068b83171600440038b89115e00144658b93040e1e642da81c6801b2e0c003800d17161acc066400d97262e2c5c48b830012002c00888cb000e0ecc4578005040e0034392876f17221adc2c984a50d3204240a1801306ba071a009c76f1712081c3928b91094a0ecc2c986990212181445788cb0d6e1e645c6822503ca04bc0e2891e801b00245c680131fda24ec7ba893906ba2e2c5c48b83001600444658007081234c40f08e25079222bc00282071dd212b416f86790bae100431a83690ae21b0400c853b0cea0ad42f680f11ca219b443f8d430d561bcc006801b095a0ecc1ae810105a213ac25a88de803703943b1813b15fe209c450401980122e340038b8900260d745c18b8b0022001449d88cb115e081c00c84f10d6a071a00cc011170600245c68b8b0016001c3028b891196004c00284ad1722040410383b30032) (ReplayFast.packedGroup 4 0x600045c98b89052e001a001c0050002001c001800b00122e0c5c5881716d21dbc02d400b89021f1a001c00117260024003800507f22e0c00580031221002e0008007000a2e4c1fc800917060f9c2788b8b16d21e12004c00700120a945c440099716001c000800517260fe45c188b311961dbc25681bf040e0af2003cb8b17060014000889f000e232c5c9869f102e0ed2003cb8b00022e24003800b0002001c5c98b83115e001444f8b89040a16e438283c30d3e1dbc19580090519002e048800307861c22004c8810039001e0488b89000e08140004007972600141a78007000212b45c18b8f000622bc5c485b9036e07f40098001172612b45c485b91706001c5c68b8f000607f40db8005069e002c33788af0e92003c5c781b70f921d242f1876f0cde22bc52480bb0d2621b4238800d0012242c32f8ac515960714404841b105603ac3ea400f802a2e245c781b717061f242f1866f115e20340078a590a4620345c781b70ede05440a581b102ae202448584d51426083432f81830022067200ac1ff105609bc0a8801514ba0f0c44240158ede2e3c33788af09a600340698ac51596106c0ce401397221c9c0098001095a2e2440681fa8027004c52e8a4907862212009c005172214e400084ad1706))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000020000000a0000000000004000080088000000420000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000020000000a0000000000004000080088000000420000090000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000020000000a0000000000004000080088000000420000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 58, 87, 91, 103, 122, 173, 175, 205, 230, 234] 0x440000020000000a0000000000004000080088000000420000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
