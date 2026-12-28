import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1656c3584)) (leaf 0x1c22844f899)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xfa1b43284d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1742d855) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15623445883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17aeee2a4)) (leaf 0x1722a452889)) (.fork (leaf 0xb615c29843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a22c448889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee2dc53897)) (.fork (leaf 0xf21642b849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da39471865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x4e01c)) (.fork (leaf 0x17a2744a81d) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 51 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16f6d729e)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1a214426849) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da374688cd)) (.fork (leaf 0xde1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1887092ac)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1aa1742a845) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc32835) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822e45b899)) (.fork (leaf 0xf61742d853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1696cb594)) (leaf 0x1822844e821)) (.fork (leaf 0x1a214427849) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e635469853)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xba1542681d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xee17c2b847) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19e3346584b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x181efc2a8)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa1742a853) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19631c61883)) (.fork (leaf 0xe619431843) (leaf 0x12581a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21642a849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021f43683d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d21e434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x79072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x151872)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xb615c2a853) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021c437831) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x19e27c4780f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2b5)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23646b899)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca19431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba1340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1686c929a)) (leaf 0x1822844f821)) (.fork (leaf 0xa213c26811) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b42682d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ba1742d84d) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae15c29847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422644a889) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1762b4558a3)) (.fork (leaf 0xe615c29843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023045f8b9)) (.fork (leaf 0xce19431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a626c49883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ea39462865)) (.fork (leaf 0x1021f43d86d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x6604c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1508f0)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1a21c42884d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c16f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea2d44a835)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1141df)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da3346288d)) (.fork (leaf 0xde19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x11719b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18bf102ae)) (leaf 0x1da2b45288d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ca354668c5)) (.fork (leaf 0xea19431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f22e45b899)) (.fork (leaf 0xf616c2984b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16c6d129c)) (leaf 0x15629c51883)) (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d857) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43b839) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13e2744d88b) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1857032aa)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xea1642a815) (leaf 0x20238440861))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d439835) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2744c895) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1722dc5a899)) (.fork (leaf 0x105159) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1021fc3d85f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f88f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1776e75cc)) (leaf 0x15229c52889)) (.fork (leaf 0xb615429843) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea35462895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842f851) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14224447889) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x5)) (.fork (leaf 0x1422744681d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bd)) (leaf 0x1622b448831)) (.fork (leaf 0xee17c2c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc33857) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x10d1c7)) (.fork (leaf 0xda1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x10e1b9)) (.fork (leaf 0xc21742d855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d638c658ab)) (.fork (leaf 0x19226444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f89d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 56 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x165ec4586)) (leaf 0x1c22844f891)) (.fork (leaf 0xc21442784d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1762d459893)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10e1d9)) (.fork (leaf 0xfe1dc33857) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d234464889)) (.fork (leaf 0xea1b432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1538f6)) (leaf 0x1d22c454889)) (.fork (leaf 0xb615c29813) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc31833) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63dc798e3)) (.fork (leaf 0x12e25449883) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21642b819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x102a03) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5702e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 51 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1706d929e)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1a21842884d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1aa34c62855)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfe17c2d857) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x11218d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722d44a835)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da3446688d)) (.fork (leaf 0xee1bc33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15787e)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc2a835) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ca334648c5)) (.fork (leaf 0xda19431845) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2984b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3b47586b)) (.fork (leaf 0x12622c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4781f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 54 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14e8ec)) (leaf 0x14e29451883)) (.fork (leaf 0x1a21842884f) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2744688b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43b869) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1558fa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a25449815) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21e42c855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239464869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d88f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x176ee65ca)) (leaf 0x10d1a7)) (.fork (leaf 0xe615c2a853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235462855)) (.fork (leaf 0x1021c434831) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4748d1)) (.fork (leaf 0x11318f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf21642b855) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2844e88d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b9)) (leaf 0x1822c4568a9)) (.fork (leaf 0xee1642b853) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1b434865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19224444809) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x168eca592)) (leaf 0x1422744c821)) (.fork (leaf 0xc214427849) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23746689d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1b22644a889) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1762b45588b)) (.fork (leaf 0xe616c29843) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235c69857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2644a893) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21642a819) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43a83d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 52 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1736df2a0)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x2a03403005109c13024010) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c437869) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xce18c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18ff1862e)) (leaf 0x17a2b44682d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ca1d432863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f22e45b839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de3ac718ab)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14f86e)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xc214426849) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235469895)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xee15c23817) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021e43a839) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da344668c5)) (.fork (leaf 0xd219c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d893) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15687c)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x1aa1642a815) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d439835) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1722dc5a839)) (.fork (leaf 0xf617c2e85b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10e1e9)) (.fork (leaf 0x1021fc3783f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1528f4)) (leaf 0x1722a453889)) (.fork (leaf 0xb615429813) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c821) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de344678c7)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x7)) (.fork (leaf 0x17a2844e81d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x63e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39857) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19231c62889)) (.fork (leaf 0xea1a432845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x114197) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f62f45d89b)) (.fork (leaf 0xc21742d81d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f63ac658ab)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e234466891)) (.fork (leaf 0xe21b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(finish h)⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x165ec4298)) (leaf 0x14227c4c821)) (.fork (leaf 0xa213c26849) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x10e1d1)) (.fork (leaf 0xfa1b43282d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19623445883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xee1cc2b837) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b234464889)) (.fork (leaf 0xd219422825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x153876)) (leaf 0x1722c454889)) (.fork (leaf 0xe616c2b853) (leaf 0x1ae31c2b847))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c32863) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc69873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b21642b849) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239462865)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x4f01e)) (.fork (leaf 0x17a2744681d) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 51 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 43, 99, 107] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16fed829e)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xc214426811) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba35469855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1a433827) (leaf 0x129822))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x188f0a2ac)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa15422815) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1aa334648c5)) (.fork (leaf 0xea1b432863) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822e45b839)) (.fork (leaf 0xf61742d84b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x2022043f879) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e86c)) (leaf 0x1c22844e821)) (.fork (leaf 0xc214427811) (leaf 0xda19416825))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe15c23817) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ba3546685d)) (.fork (leaf 0x106a0b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d6334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15587a)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1aa15429815) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x1021f42e83d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x176ee62a2)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0xae15429843) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235462895)) (.fork (leaf 0x1021c436851) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722dc53897)) (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744a81d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b7)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xb215c29847) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca19431825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 56 6 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca29a)) (leaf 0x1c22844f821)) (.fork (leaf 0x1a21442784d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ae35469853)) (.fork (leaf 0x1da1b42682d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c29817) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x112a23)) (.fork (leaf 0x1722644a889) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe615c29813) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023045e8b9)) (.fork (leaf 0xe61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21642a849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43a86d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21c434867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x172ede2a0)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x1a214426811) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x116a2b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x19a3144684d)) (.fork (leaf 0xee19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x13a26c4681d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18c7112ae)) (leaf 0x1da2b45282d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1aa33462845)) (.fork (leaf 0xea19431825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1722dc4c839)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63b47586b)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16ced229c)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x1a214427811) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b2354698c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d633c6584b)) (.fork (leaf 0xde1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x185703604)) (leaf 0x1622b45582d)) (.fork (leaf 0x1aa1d42c855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d439865) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe1742d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x1021fc3785f) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e26c4781f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 53 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x152874)) (leaf 0x1622a453889)) (.fork (leaf 0xe616c2a853) (leaf 0xda19426845))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e821) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14224446889) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21642b849) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be344678c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10114b) (leaf 0x85)) (.fork (leaf 0x1ba2f45089d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bf)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xbe1642b817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33837) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1131c7)) (.fork (leaf 0x1ca1b434865) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d638c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14d86a)) (leaf 0x14227c48821)) (.fork (leaf 0xe21442784d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xba16c2681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c45883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xae14c23817) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1181d9)) (.fork (leaf 0xfe1dc33837) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17def42a6)) (leaf 0x1d22e454889)) (.fork (leaf 0x1a616c2b853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x118a2f)) (.fork (leaf 0xce19431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a625c49883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b21e42c857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x10a139) (leaf 0x1da39452865)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 58 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x150870)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xe214426811) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea35469855)) (.fork (leaf 0x10a16f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c31847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x11519b) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1578fe)) (leaf 0x1da2c45682d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1722dc54839)) (.fork (leaf 0xf617c2d84b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16bed029c)) (leaf 0x15629451883)) (.fork (leaf 0xe214427811) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e635c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e62ec598a3)) (.fork (leaf 0xee17c2b817) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43b859) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e2744d893) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x184f022aa)) (leaf 0x1622b4558a5)) (.fork (leaf 0xb215422815) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19a324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa25449815) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4b88f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 60 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1776e72a2)) (leaf 0x1161a7)) (.fork (leaf 0xae15429813) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c428831) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x12223c46889) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee2e45b897)) (.fork (leaf 0xb215c2a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f460881)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2bb)) (leaf 0x1622b454831)) (.fork (leaf 0xbe1642b847) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xda1a432845) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 56 7 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb29a)) (leaf 0x14227448821)) (.fork (leaf 0xe214427849) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3384f) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2444688b) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722844c889) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1816fb2a8)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe616c29813) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x18e31461883)) (.fork (leaf 0xd619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e638c698b3)) (.fork (leaf 0x16a2744a893) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21842c855) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43685d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x6d05a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x173ee02a0)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x102151) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b3)) (leaf 0x1da2f45682d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10e1c5)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18628c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 55 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(bitC h 39 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f8ee)) (leaf 0x16a2a4528a3)) (.fork (leaf 0xe214426849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba354698c5)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1722d452895)) (.fork (leaf 0x1ae15c23817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434839) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1a23346284d)) (.fork (leaf 0xee1bc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762744d88b) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1568fc)) (leaf 0x15a2ac5288d)) (.fork (leaf 0xba15422815) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a31461845)) (.fork (leaf 0x1c61cc33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2984b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1111e9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a6ed2a4)) (leaf 0x1d22a453889)) (.fork (leaf 0x1a616c2a853) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10218428821) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1a228448889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21842c857) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x87)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae1642b847) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc33857) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xea1a432825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x117197) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f62f45d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43282d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f899) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x7b2161cd33016e34d2160cf311e8a3d1c79b8f391e563134790408b811601fa15fc001074a0af61b0835a85772c2c64d8b0485731e64389870a856f283c3a8874a856b10a44f78bc8855f10ac21080da855b2f1c345829300df2f1c037829f8156036a149cbc702ae09fa148cbd116a6327c5ad412f888204ba147c29f178d0a363278bd085170e142d7428995662ad406c42198432086c06b4287843601fa142c99713320362141c5c10b86036a140ca41179909fe152829c80df0a5414d806f04f70a9c06d427396422c941b583dc84db025406f426b9632264c58242698c0e2c8c5e44267828a076a132c5c3028a164a131c37d0b8209862dc8c1b0b65097e408881317b909763a887c8841340ec81e820916e62f3212acc1903d5094e70c8e2e84a339941558e66849f2f140f08c1b038903d681380f52051093661682e684973e2425c8f8a84932f3c2778c5109d5091e7ad8f7084833f0c0798fc4847f411c11f423184622f2207bc0f720a108fe07b904e842b08545e6423d954a14c45e5423b8ca630ac324423985d230a41724231939627144d842298f2e1d2a113c4ed179d08562358c3d08d9083e5848ca7160d08367fc85c51ff5082681d8673207903de82580f72099081e35e8bce84072c844c6884f160d07c644c889701b1079650a81e483df2e7c5d941e998a613b20f2ca1301b107860f78bc483bf13ac5e741dd89de2f3a0edc593187a16520eccbcb13ba325c4ed41d78b6a31042db41d3931a2c1a0e7c0f70d4501ce2c7859700e6170406d41cd978a057c30b811c8397057c2d741c997a222245b88b54838f12dc25980da838b07a45e241b593da279c06e41b38f9a2f020d6c7d1178106a60588294834b30cc45541a393c22f2a0d0c43d0872035a0cfc4030812036a0ced06d20f904ae0958ec8833704ac763419982563b120cbc12b1d8503f607e8dda831f03f46ec418b81fa375a0c4c0fd1ba9061607e8dd28217042c6e641758216372a0b9c10b1b9105c60858dc682df042c6e24111822236ba0b6c1111b5905ae0888daa82d304446d441678222369a0b2c00b1b3d045608a8d4c82c704546a54161822a35220a7c1151a8d041e0838d2c821b043468e414d821a346a087c10f1a1d040e0878d0c81ff33fc07f810319e104de07f8cec826b2efc399405f977a017a099c509179d04c65b8875f115504be22280d6825b0e141fa412b9d7a000475f411d83ca2f1208dcabb157a036208ccbc907ba01141f241179a4a349c04dc76101362f3205bc0b7178d04466d180ed1b49042e6e08dc3021305845e241059b6230546d941019bba062c6ef40fd9b9e03c46e840fb9b1e36346b18c0d1ac9002e0058d891af1002e08b8119022a353c0898d41022234c40868d23021603f40808105021203ec005907b20f232ca005c00b198103ee07d8cce8213042466c4105820a339a080c10119ed03f607e8d068217042c68a41199aa2358208bc1150226041c6ba8d771ac635946a88d5d1a9a34fc6968d251802349a07fc0ff19b603a466e40ff81fe337a08acd4301de3512089c107022234ba083c113022a041c08180ff1a02340c67d8cef19e233ac66f80c519b904560878d108227043468f41118222043c0858d1282230434690410f9a12000c685410d9a2e03ac68c410b81fa041c68240fd820203f467a4101820a040467241058212041466b41098212042c83c90771961042e0058cbe821303ec666410781fa040c67940fd820203f46714101820a040466a4105820a041c83b9075195d041e0058cbc820b03ec665410381fa03fc67040fd820203f466941018202040c83a90731959040e0058cba820303ec66440ff81fa334407f810120e241bc6544101801632da07fc0fb198903f607e80ff20e641c465540ff801632e207eccc701f72ef4661400b977232d2004c00918d2002a07cc00918ce002a07bc00918ca002a07ac00918c6002a079c00918b2002a003c009186e002a002c00517da001a078c00517d6001a077c00517d2001a001c00517ce001a000c00117ca000a076c00117c6000a075c00117c2000a074c00117be000a06ecbbf17762f6206dcbbd17722f5a06ccbbb177e2f5206bcbb9177a2f4a06acbb10015034e3c4800681a31e0c00340cf8e8a000a065c739000d03263838002818f1c1400140c58dfa000a061c0030dda0002060c0030dd2000205fc0030dca000205ec6dd001102ee36d800881731b4400440b58d360022059c631001102be3178008815b18b400440a98c560022053c39b000902861cc8004813f0e54002409d8726001204cc391000902461c5800481030e24002407d868e002203dc33f001101e619e800880ef05cc002407582e20012039c16f000901c60b5800480df059c002406d81960012035c0c9000901a6063800480cf0314002406581860012031c0c10009016e05f800480b302f4002405781760012029c0b90009014603c8000809b01d4002404b80e20012022c06f000900be0368004805b01ac002402b80d20012014c0670009009e0328004804b018c0024023805a0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x3d2a1fbc1891e39001e745800687eb3a3400343ef9cc239da1f5ce631cf10fa671c8e4c8017002c71343e7801638921f2cd7f02cd03fe1f280ff1aad0f966a98d6a822b415408a418fa0a604520bad05520b105b68299058821b04347064137821a382a005c10d00163842087c1371be504361f2816d031e05d4087810d1b790f9609b8df687c704dc6fa4115a0ae045207bd04901ed082681c820887c340dc10442c3a06a0b0a195d033058503d680880f485ab403c07a419ba016066a0ccd0090331065e7da819683173ecc0c542419f62090416a8fbc848309047e441899dba06220b9ced902e505c676a817082573b4409540079d3e001a0b4ce9d02d1053e74c814e829b3a540a642e59cd20b7672982d79c7a0b4e71682c99c2e0616700816f820237b20b3cd93022d040613c8101030a05bc6da8d9102cd04060808de084f335f40cecd531acd040e675810282c733a40814115833a04540b19062822b0454835419d833a09e40b1906084f3045483440f581ea4094169901a81eb03d4817419b8336408c1699018833703d48164199833240841699016833303d48154197832e0b547e0419784823f320c5c18b05aa3efa0c5c2411f9506260c4818b05923bb20c5c2dd1df5062616b8f0882e705cc0c482c91dd5062616e8ef882e70b5c783417182e205cc1648ee882e70b7477b417185ae3c12095c12b02e20b24773417185ba3bd2095c2d71e05001e095800706563ab2003c0071d7505a60cd816906563aaa0b4c0071d71053e0cc814f06563aa20a7c0071d6d05360cb814d06563a9a0a6c0071d6904de09b818b021e36e40b941378202379208bc117031205c40b48db6822f04046f14103829e09e408b814d020604dc17241339f5a04cc7d5423d847a2f0a15cc28b050a036439682b8857b00044c6899b057a2f221efc2f7029209da07cc0f917322eb21eec0eb010e01fa1edcb2103a50f6615d8b0b0c422f2a09cc0ed0a9204fc09c430196de0c0215bc0eb056d0f560758797056d0f4e07482b887a303ac058807e850f03ac14342678b86099a13fcbc702a609fa0f7c0ed031a056c09c4009801207ba12ecbc10f3a09721e7c0eb04510f362548c410955019e0338053094d01ae02b806b094d05de07885c302aa07cc0a28176879706ec60881bc81df2f443288c570c99033607780cc879319445e843c38c922f421e0c65317a10efe2338bcc877b00044aa43bb93b62f2a1dcc0f90da9038e0718bc0875f13d45e743a389e62f3a1cfc4f1179d0e763e48bc087371f2c5e0439994862f321adc00106b50e5e05b8bbf0ef10e565228bcc8007000c3a1439393c62f2a1c8c9df17950e3e0768138871b11945e6438b88d22f321c4c46b17990dfe2378bcc81e703cc2a0437788da2f321bac0eb00fd039e0738bc081bf037c5e040e181c22f02072c0e517810dce1ee8bc8806303a401841eb83d62f121b6c3db17910016002839c86bf03c40bb41e783ce2f121aec0ed10350a6614c8bc685370a6c5e34297852e2f1a14ec29d178d0d661f18bc886af0f7c5e44355935e2f221a9c0f917590d461ff8bca869f0fd45e5434d96ae2f421a5cb5b17a10d265ae8bd0868f2d645e8434596aa2f421a1c64b17a10d06075874a867f1fbc5e1416b8fd62f0a0b0c0090dc1043e0b581611b2e366407d8d791afe35a46a8810e82c3058419f834102c235440878d6b1aa6053c13c8117029a040c172813719d22fcc675434182c235946b48d51021d0cfe6b18d691aa2043a19ec68b02be042a19dcbc112361d7c0d94339978a054c0f981e0866f10c40e38470866b2c2c64c8b0285cb0b9467e420984124102161c209207d05860b08d84822f045c6944279858634da13ac275182e09e2199c96914910cc679b840b1e71022e075843d01150cb67c48a6f1f1502665e483dd01320f7a195cea304763a82194ce751cb23942193cf3713de3ce2192c3e117910c8e0af85b686430dac233431d978e1a2c055829486371cc45e1431996360aea188cbcd086213fc23741ed83da2f12187c15b17890c0e3a987550e9e2f345e0850301bd0c065b88b75179a0dac2c742fd89e2311c27542fb86d619c42c742f586ce17042c942f19782039c5f880e285d71a2c14a428b9096214406c423b86462f1a0b2c23b17a1044e01a81b88223214c42a80d88217187c145410781d21c2a082c4b509622f6a07ecf3708363ce2005c10505d603f4085810d1b7e04440058d51020e35640b280fb1ad9002e0b280fb022635c46c3800b1b410bae0808de8820b37ec6fc82eb020a37aa175c10d1b7605d40c7816d8202379a086c16d05d605846c3810d022635ca175cd9d02c2360c6bc4161821a35bc6a8810f81fe3552086c0ff020e356a07fc16105d60bc4086810f05ca03fa178c1171a550bae1618d3885cb0b945e18cf90e6233ea172cbcb178a33ec02e8cf8800f3abc0038eb085bb3bbc0028ef085af3bf416b8efd1dfe0eac5e742d797920b5c77e8bcf07663bfa16bcbcb13223bfa16acbc31f6e08f47dc42d3a02609a480a4209841240f4331903a841308245e84163a0ba03e482f4115a0ca00248334113820e357c08a82c3022634f2083c16305a6045c08342d3858634ea08bcd25022e2f0404b8d2685933b8c1c38ee0852b0a545e342c78a8601ca162c15503e6) (ReplayFast.packedGroup 6 0xb1e01b8372842719c41b482c6842308441098bda8a6b0dc47f1438b979a0da45e6837f17fe0e2a299c36901b5026e48d875f0739025e04b809a80f301e4082402d809600b40de431b81be018c0704071837201c40dd415182a20e3a053c0a701b5017602e831b179514c67f5841305aa03dc0b18ff11ffe066c195823f174a13da297c3670b1914b60a48479807211de0c381b888c303ec6bc44098cc2137a1c6c7a3109a1cb423041eb979a02541c68671189e0efa0a5cbc502aa07cc0f540dd81e20372087c14b1bfe2f146f584d3021e381c70e416382c611da099c133081106660b18198848304cc12043e382960f8a095c475025505c623a817082e711d40b943f788ea0fda09bc14b026d06160a5810e821b052c08641038296040c0c241018206052c08042298296040c114416f8296040c0b741678296040c0b340fb8296040c07d43e980160fa216ac16305a903d60b180f487c3058c1f0419b82c6066a207c479081d102e23c840a831704cc0c5419782663ea40cb452b88f23f521b8c4791fad0d4e54b835286df0dbc1b88bcc8a4f1e743cf811a8a4305741c7451f837200bc0df418d831a064406b451d84a239ca1cccb11162e2f72072c0e517de038a1cac399191e0e5225eca0d141e036204ec4bd013a036a228c0410612114228bcbcd0862071c10a44c59782141c01b80de897b12f42628bda8a2b0e941d480d6871b2f3404a867107190bf617e8bce8a27363c3fe8d8c81ff2f347b0824b01fd0d465e3868b02be0a5a0cfc19f06f60d42286cbc5063e14260af81ec896319c425844d99e462f2c7a28f4706630cc47958f0b1e29122607b832b047e13da243c111160511f6590847c83d307a40ee43e796322c32005c14b07ce002c2698dfc801704dc00544799f9e0e4c7e8414b9b62052c6d9416388f22f12081c487020613645e0872102c5121e5e48163008e040a23ac47509122f32099cfad1f5614240998487179114262748bc089ef416c08a44f5829206e2277c18709dd13ce3118617160d11660f9845880d7135423580da80cf019c03580e689e3188c30b8b0c89df00d401844ed8ff21fec5ee40338066012401844eb8c2e17ba1b1c36306b50e065e28055178a187c0af819102390d6e1c0835a89d313a454c8513179113a654a8bcc89cf00e401840778b5e16dc1be807701b5104620880da89cb19ec5ed44df8d021952004cb81001113761d483a5092912c604a84b089b705542e181d6822f180c5ed40ff9ed23df47c840fb81fe03ec08b43c787520e9424843c5878a0f1c0dc44d982c6010c08144d782f61332098c92b026113565e6808f096e0852269ce1303f63852267cf8909923e2a266c0db089a00ec23641298d1e1a0409444b98b6630fc2db44b58d1a19fc09444b1829209c224fcabb093d12be0a4859480132cbc00444a596422c12250c3830b5d127e4ad83bc893b188c5e244998cf216fc2d9449787620eb406b4495845608b406b4491843e088406b448d97960e4464a81a289171cac1c844779fd608342098ff11ffe11da244cecb06e23b32243cfab08663eb223acecb06de3b321a6c5bf08e904a61a38ca70699048e6c78d8d024604a406d448587060982240cf811f2911fe7ca8fa2815b02b45ed447d85162c1223cd01d0c46407a23bc2d5033603dc195816d047e063a23ac5bd17b511ce2de86110b6d0d063a78340873f2f3c281839e85371dc41a042998532306414d4471845e1122237cb2d16262c3222ec65f08b911b60dd8c13038111ae5e6836909660dfa234c715020d119e5e382a502a60952232c31f05dd118638b810688bf15242a380d684db00d41364393957e157c5e8435982b60e3a143c445050d0cf60af868b067a0e4c1c883870c4616ba1abc35718760d62147cbc7054e02ac14c42019232213c48841fd83fa08040e3409b81362f0212acbc7053a302c14741c5978a09540e2445d8ce60d12136cbc1061209b217dc1490c0a0dac17d8c5b0b19116e1c1835a88b305140df4457979200e4225445583e607dc0e3415982b20e3a229c55d0ab6035a228c6050292113e0db8c1f037111360f981f701b5112e5e4836b0c0a0dca190c84f16420aea0d0cbcd0ce62f340d084ff0641112618f82ff02f60bba143c0b1010e0a1a21fc03f03ee06f218cc84f063110ee5e88b6d15620d1221ac7a1068110ce28b8a9317990ed61da83b701ad10be55b8ab901b110b64ba83bc86df0dbc4b58bc888573e547cb824b1efa3d7c7b444299782039c5ff80e088433d947bf43e59eca3de2172cf3d1ea505367888f268257053409542dd9cd63a120c2c1851ca90b5e71f8e5485a738fc72d416f82de38ba164cdef1c1104060808e0284f337bc701422984520b94740422984520b747364229830a0b5c72b4185830a0b4c720418582de0b24718416f82ce061470d4167820205bc702410182ce04046f8407f81d60224116807e841328543a780eb11161dc4114419d96621cd2030c53700c103fe07f83e4822f03fc6bf811704f236520b3c0ff02ce06746c040f581ea08221f0c0f507c10b5616a83e088373fd480244179fee400a209cff52005103e7ec8fe888173f647f344099f4e065a203cf871f3510167c28f9a88073e1c7cc44019f0a3e621ffcf5b1ee50ff67998f4887f73cd47a443f99e6a))) (q (ReplayFast.packedGroup 6 0xa5a16ec4d31bd60b746ff85b48bdb094c72243df842e0f7a2f5c25305ad157621881c7014d03767c48f8b099e02ce54080dc815302a405981be87af18141eb81b88a5b0bdc0bd818686f30bdc296429f9eea3dbc2ae40a7895a12a41bc829e80b712b402d80a68b6b358c5e08bc31af2144c081455d9f02101c21581330a9a104c29a8ff11ffe066c244404583ee01141e542298cee1964146412b845204aa017c149005d07a60f48bce87cb3dac7be83e50b6a3e420ddc3070375041e2ae80d90e5a041a2a7c23302b10b963b883d0829b053417243739792141c1b944e997a22dc42a742b39cca0acc73341dd89d2314c0ee42b981d20ae2274c4e9044d077627481dc885b25842164355952225a41aa45e9899e036c261cf8909863e2a1a4c6910d020d222f3c13d071d059622181648bcb055c1af43e982920fa22f1c0b707a9178639684688bbf2f2401c803107da0c922dac24b1ebd0cae195823e8acf195c32d8bda87d319d45b6858e865b0fa4196453d8b6a354429e453187d214c20b1c3e902c50b962b382e487ff159c1ff42478ace091a081cd510b6a040a080cd51020108a66a885b5045105be6a885b502dd059e6a8816681f7354407d42538b6a094a005c5b5001638dc72640f787d203da11fc3e9047d17762b38f568bb316d471a43af8b6a38ca102c5671eb102965e7820517b614641d74083814a020c1ba45d58b26175401745d78cea19841a245d58b460a3a182c30503ea06fa1e0cbd10cae19dc1e040b597a20f046178342815b164c056858f016a164a244c3e907c212222e9c4950891174616e814e8b9f09a458245cd97a22dbc2a745cb8c0a06e2025cb1915622c12013c0270096093a2e4cbc702be09522e3cbc90c0a0db2208c149082117163458bc688333c8420c8f2287d3410c3469044865316d471a83e883ff397c19441fd83fa07fc08245bb836631b40d642b385662f1a1cec223073916e60c08bc482b304fc0ac45b59c520894715451d978e394472e851c88a72f44221868307872f4422983c28b2f165c60b8592886710cc5e445af8096036a21bc5351fe10b1e28882c680ff02c421b807e895712ac60584ac8b5b0dac2c641eb8a2207aa230cd5108c10aa67228e59055116ae21c8f2e895f17dc25745a99326265406c459d81ae02c4251445398ba0a320f7c45303dd166601f8029037916560158025064907ae5e6836b03d513ee1b382f5182e165a102c4fb040911de01a847681bb130c53d80dc80e7036c1b480728a6714cc0e380db050600122c5c23d07210abe79b82af1e71162603a80da8b0f085c1764581828a170c2c6452f85ee05241ef851f037e136403a82830a5e036a186cbcd0ebe16020aec15d0271053e186814e82570c340954169861a05a21fac30d07e9001e18680068b0b19c40a4858d18b6163a2c0cbcd16e20a022bdc0d7027e15ea2bec68b0156129a06ec0dd01b515ee22f828303b510a65e0803b0851016e256805b094515e617b846485833cc416044f78f36246c4884147828e170c2ca432d9ed23e0c203813308260b5407b84f7047e0cac0cd8fff1fe214d42a68f9508560cb47ba45758cc219fc22182230ca9104633882708553094473740fd9e6e3ce407e841085470aa41518bda8ae3187c5e54569978a0c7c0c981cc861b3a441868e8e821b04346ff8e068acf3d3c1e98f4c8acb1e7c23445618cea18ec1a5426f984e09ba2afc681039515763d087a301b1156e0fc81f517b515665868c811605042e085861f070a316c2d84119979213fc1b5811885d337ac1648e1d1c3e134c6fe8278849b0934174447585ee12441734465842e11921f5c79b12210f967c88f93065a3dd41f243d3888e2f3a145c0c1051508162828bda83ff07fc10281c685170a2c1e943c9979a0ddc601837e873b2f4433083c887370fac72e8e5081a70e6c069839c881f1e843d1811a881705040f743719af2354407d402f8b2606fc0dc802f0505065e0cb837082e3065c205414f829e05c209bc1371c4104360868e2286e30dc4207418986e23f920b9c17308ea062478f455782e63c6a21cc1731e31062e7d2818a877b030c1de43ad8d7a0be40c9846483432dc40d04363875a10e41b1455588862f3a2a8cbcf0a460e841d1449f9326127a238c79b12721fe40b544358d7211c21e8c8850ea610d2191c68106450e561ca8bcc857f08b422283d080132a7c00440a18a8e11041c182be8123024405085b086af0d5c5e442c987c60b221a3cb71068d153e44383448a9b3e8c0c541c997a22af40e4454b8c120ee22a0cab116da0d221aec82706b914fe5e886b905190f3e3a883ce89bf08bc26f41338266102a20acf0d1e290ad620a82b517b514f60b3816f04a6134c6fe405d80ba2f12295cf91048314ac7d0824085330a645e3447f803a006c0918bc10a262f0a212cf8108fe062a15acf37056a3ce21dec28912c20ef220acf391e6e1054212853b97960c9c5e444199e6e313479c42b5856a10645e543c997a20d0c62a83c887671aec5e743ab931a09a4586418783822fd40df41838306061c06b40e581ca2f02093c3b307562f2c4c88bc882430d34090812705051366138806504ed0b0616084d8858b0b145e24539807614de0fb81c284f70a9413d426d9782140c1368bc081df2f44340821d01dd) (q (ReplayFast.packedGroup 6 0x1c5404d434398be0d0a1b1cab306c50fa607d827887cf3cbc1f2cf4507390f1e020850701bd0f0e09381e885b325d418b42379f063e5207acffd01e903be2a2866101dd07be151842305b1039e0738bc0802308dc00881ee877b263c3cc85e0875f152410f840a82e70fd40b9417587ea0fda07bc0f702e905b607b816c840b08141ff43ad840a3dba1cec2051ed904de09b85d8821b04342ec41699d1205a21c6ce1f075d0dc64c685fa86c7281421642c7858e2f2205ec54501790a2e05f828a86b703041de4213803a006410943538a8605fc2fb84ea86a3085c1d641878aa6061a114c6a5045109262dd8bc0804708f401182488653151c1b14325931e0e3218bca0d093d0aa62388bc285430aa45e340ff87ca03fa12dc25b054108ce11982350a290c560bd857885db05f40bc80d6819b024c06642e9978e087412b829c85cf0a5402c829c85bb39bc2e842a99ca20aa216cc41d04f5026e04d8bc085a70bdc2c3425384a60b4a073cbc7089230b42e9824d06a200d4034806501cd0b0e16d82e105290b0630f8bcb131a044408389a509e50ad60df8bef0379043e08783ae853f2f4408d821882c714d40b142938726151410c428f82f62f0417f803508da075422684ef09c60c6a136cbcf086213fc1d1426597322c744978352849b0bfc0bd8263099908fe06b81998a2a139a05dc4011f0202ea07ac0f5033203dc1618175047e0452121c51917b5068e1c380f1036a068a114c6030cb6142c18983b882b305e40ac421997a22e8c274420b8d861ae41a28b7117a106ee27685ba830f05e42a7416597a208bc35c83c2826b07d40dd405b83123fc2018c05d026900be17f8210800f001c0bd8bc4800f2f1c10b8031000e00bc0578bc7029212745d1805b066a0e4c34582f70baa09a4583898d1796187c5e240bd8d7215d202dc031000e00bc02d80bc829f3cac2ee40bd978a187c5e58c1b10aa16e4057814917462f1c345849d05ee085c484831f051e17545e18293052a0eac05b811b04c60f542668bc080b7001c0188bc50c3e2f2c01780af174612741c98545075624241f4402f979e2f442a286b902c9001e003817b1789001e018822904862f3c5e382f7093a001c1c983350d860932003c0070d860932003cbc7042e14841288deb030a04341948e5107de39ec00385d905ee0dc417483af1c921474743816902e60bb418a80bd1af22f0c345849d066a2af45588fdb0432016c106814905ce3c2c05485d504161ae421c802f04d20ad45ed9031160e0fec28c898d024e16a47ce8bcb1e4603ac1ad8f2f029e144c0c34243978e16e417b821705da0c7c5e2414f8a321ae481886ab041a1a2c7ba8deb200e0e1424b835b03c63d7c12384011f3a04cc29885350a9a3e547c08f6d040a3d147978f311e463c541f9814f09de3a0c6b1853d055108a65e382170d162f445e784430d720f0a10cc1490c0619b42c7420b8cd216fc2c840af9746127455883e7131a02ba08bcbd10a8a082a017cf891f16133c25f84c7022e00ba108c0410b95082e1ce8bd082cb2f4433f816483c710c408284ac824b049409041a984d2165a0c3c14905ee3dd48038bc104da00d42778f5f03820fb41238f371e8a08147b68f81080e04cc29885350a9a3e547c48f8b042212fc263820b17b502ee7ca81330a9a14d4298405f8c0a11e2018c05f00622f2405d817b178902ee5e78ba317a20ecc221867f05fa146405d82230a7e197411482f705de2f14308831717b500c6018817b178900c602f8bcf0d86061c5e481a9078e00c45e481a90442061c10c4031847202f412184e700ba078c0184243843e1244097845a84330de422f41a980be2f3c36182f705cd061e3028bc880bf2f245e785950142061c2c9805f093a06a40c385950b0a3d7c5e48bcf014205241068feb0b3e3f6c19290311e1a37ac0c2810d0bb20ca480385b9178a37fc087843f0c3e306c269861d08a20c141d78f211c9211841cd8f9d04f2094c72281ff07ea0fdc5e38e5104a20aa4744816908723cbc1fc82470486089414782dd0506053c2c68f150cda19a41608f2b056a09920d4cb030726165c2d1859f05ee08645e383790922060c16c81a884cb081414f42438292167c1f48571072609942c7821901b6090c14745958b260c9402f849d087624240304593830e2f3c1928bd100be2f242c980a10b2a187c5e245959796265c4cc81f107d20bdc1c9811b01d6060c10ccbc70292167c0dc85d5007208622c9c05f064a2f4421d889711320a145e5861f17890fa60a48bd1068a175c1f4859b0b1915c617a85c10726175c2c640b3899202ca192cbc5179e0bdc35c817b08ca2f1a144cbc900820dca0c3c605179102be2b88bc4815b04441448b0a80f738741d74061960e328c581405f80be05ec5e2405f978e085c17b82ed063e2f12018cbc9093a0ea42ef803900620c942ca805f015e0184313862480b718140a485930b4616842c7866d04ca0de405084910b3e0bdc176851f030e169405e805b00f6146405645e78a2a116a2cec12f0b391696050812f0922179a2cfc5a50b3e165a290c13d0a410d6e1c2812f06b616722ffc6050a5d17f605582a08bf7049c2fd429f853e17767a085dc8bf70dcc5e7441d883a0a8a093c127179d17ce7b48f7c84233e247c585e9098e12fc10845f1984e) (ReplayFast.packedGroup 6 0x18e5e684310a2e11ac03180da88c32f1c72882511cb211221cecf4707390eb67a383ac840b3d1c10244399e8a0eb21fcc55707f110ce2ab8f30884b10e41fc41699ce205a209bc1371c91002e09b800a821b043472343f3821a39221f5c10d00150b5e29e82d687c714f472242c988c20b221ecc46107c50c661ec84ca82df05bc2a8419f833e2f2a0c1c1830b0d008e02a80228187030c1f5421b8a8a086a0bcc31917a104e60bc8138817f030405f41d9893a07621c5c4bd04150d7e3618bce86332e8c1af42f597960e8409642f187262ac417a428b88ca2f1a0a7c999029d03ee07d83e2833b2e8c5588318829f1cb4145410b978e3944128814e8123057c0854081812202041b6415b817a2f3a09cc15b027105360a68bc882c73f6c2018133084a058a071cbc105e210cc07140318efa0674018437597920dac163427b87e62f3a13acbcd09660e2a051c085014610f4116837482c31a1c0b0408d803a005417c827b011a085c13a448989122f02066c2a7096e0332268c217178d132e15d8b05024e04b21dcc4d10996156a185c66f061614041dc415782ae170c2d94587892a05760ae80d6868f2f4450383468a1713fc5e741e783ce04720e2c535038904b65e5852302590ae655d811b157a0ae21fdcbc502f6161a155cbc7042e0aac14e43f987f20fec20c8f2e84f3118413c44d982be136226fc5770b060ad2254ce0700f510465e785150a0e089a09dc549027501de014807703d90fd62a284de81c3142c1fa407181c20c6c038414f9cba39ca036cbcb1e420c9c0a7405980b201b4254434f8862104219fc05d024e0e14291861f139e0d3a0b5c16b067e02dc25c41b98492115c5e4860503710d2e34686830695161e0a981f300d115d65e6843109fe0d922b9c51901e5136626c8bc48ae32e8c5e84565978a056c26cc61f02390d565d1804a84ef1c541aa406589b2019413b45618726176c2e7435586aa2f222aec49d1605154e02e849d0239154608182510ba113e627c8bd084e315b42b982708a3f052428f454f8a4615722a0c68d0ac1116603282548327213c0c9403f8c0a116422a81c7007e11b20a8cbc503ee11b4012824e827704ec0a843bd90aa0ef214dca150535079655e811b03ca0a6a29fc6750cbe0b92225cbc90a2201042254537979a10c42354521807e14da12ec25d023507167f88417038907ae0f58bcc83972f141c181ca8a1f0bdc227429781620baa034cbc503da2fec0f0405780ae01a414b44f9956213e2284c37d0966129a27ecbcd0a06145a1f5cbd1141a0faa27ccb6f05c913d608d8bd0813f0e9c04f44ef83e605140e1448b979627b4245419f833e036a14ac5f105290d8e120824b1f21033605580cc8687265c1b1428d97a20d0c146449f9746046c24f44eb9576046c39680be89c701740a544cf8bee099a011c05d00460eea216c6af0859131e3a78248898b2f1430b85088963057c0144457835a0924023c047179110b6292816088130c2425843f1828a07cc15a40338066035a1a2cbd1097a13a2186c17f09d50a865e3801d002a085c15641d9847a0fc40ec4137826e384c08681851bd6309470a410991060422118c23117910876097842c8437087420441078222041a0b7c16f0541022e10d808a817f02fc186409381262f32027c04f1789045608a8bcc85cb2f441a58ca1068909965b5826481df03bc5e8401194120b92006c00d0021090e5e484ff08ad078e12181e2897f2f140bd850c897308ec14a4365979a0d9425983c8860319d45b88301179a316c2d644ab89da06b20b1cfdb02c5072e24e868b039511a634582628823071c255408b8162022a1dfc37d0b650d7e55885cc80cb07b40148588800727b4001405380ca014c14b41b58a0213e41a640d3934a06d44d080d2854b0a940f9835e84df0a940bb4125829219c413784108243023c1418596823f0484092811f050508c63cf84690e2a08c20edc543069a076a1dcc6a707710e265e6850301120efa186c99502221592014c1ed005204720dbc30902920c3460f81b683cf307c0f34093812612dc1c444a5898a035a0b2cbd10886059224fc84f0949101e7c184070266104c16a80f70656066c7ff8ff10a6a15341258f94884f26f44dc441f979a143c335836b06fd07be15282a703de107c21380da892311340f644898112039223cc28301b609ec2f241bf84d22c840df4107850a041a238c1f7004a0f2a150c46107c6381c03d82a0838b3ffc0cd81c488b707dc01d846c87c32f04548825c829b3c2c0a641c587c21224195835d02d901c623680710b5d013e0fb804f038910be22f826086b71aac3598bda81b316a41ad80d887d72f445b683ea85d72f1c0af82ea87d710bc1a243c797820c241e34193923e0faa04fc1930d7a17ba040c09f010216c21a3cbd1110e0d1a1d9c54117a105560aa85c309710d761d98ba317a104265bc882706ba1d7c48d8109034a0a72224ce6f02d110b62f380d688470e4c58143e788720f9a04dcbc10f3e026a20ec017002a0064266440b9e8a08121ffc3271e190fde17b83f6829b2f2c790832702990fde0a481be87eb13f41a643f38a0e1542186c30909e90456548830c81ef03dc08a418b9f22062a1f7c31f05a5097e2ab8f2e831f363c12f8d8c82db05b40c743ed8ea20a0204dcbc11522)))) (q (q (ReplayFast.packedGroup 6 0x2f045e685030862135402e841d00f20a0c04480a917822f34281843109aa032402940a9979205940718235099a0df4234842f0ad6158c089406b85fe05ec3458bcd0a0610c426a806b072611a40aa84cc80d72f34281843109aa1074141831904d20fc4266806b09fa0df42a08089085e098401a856b089d01e620e8bcd0a0610c428b821503e605141f8814b02ee093c05486030c3a01e2071c41d09aa09d4035844d028a06fc0a540c98c0a0fc426682110ad6098a029cbc10c0a0fc45e6836b0142140c218806b071210fc09f823e80632f3c5e18031178e02445e5872d00a6283c08d817b1746017418c826902be2f0417f81570191014e0bd8bc70d16057c1498469178602445e5872d17462f0401882ff179e055403884cd179205945d18bc105fe2dc45e7805d063e03240f3805300ae046c003875306de03940718503050108ce1be85c10b61055e5e0812702ca0a245e4836700e102760af847304c6157c0ab82610c3a001c26f81f703ea113404e857c8063134c6b283d91bd60b241f98dff04f217b40ff8163178e02447908bc3179e060442a8853097a221c5b884b50526098c1198f0b0b560fac1cd8173084a2f2c5e48327081639447ce820d17822e8c8038f7504822ac408d8fdb07a200c46bc8d8f02de3c5479585dd028e10d48184241978e2f3c42a8853097a2f045d1843509d108d627181f3028a06fe0df84f084672f0417f80719782141c020860500e108be2a381ca844f2c6c558831883bf12741d5413d81d6035c09e8358839f0fc4134856109e6136a0aac15507e2136c5e5849d03a507361f283ff00c5032e5e88887019503fe07f8240838b025c25240c9863e06b458140c78192031c48841b9817a2f3a0d6c05d093a079a0c8c557044d05e65e3822f0d02057c18f817b05d20bba0b2c98d067e2f2a068c15f063e15a4057811c81972e8c27c403181961f5c0688031072d058e2f684608213240403d40fb8562073a077c98d06a902964278b2117462c1a03ec25f0389018e78a806280f701ec03e80a502f62f1c5e7823b00ba057c0e6811d015e1ae45e840a582f6017411d824f014a2f0c5e3807d02be2f3c5e4807b18fe1f643ef80ef05c20c742ba844c81df0d745e38bd115622dbc1a58bcf02f2111c48d875f056e283408882e102120d14062872d035a09ec5e540a580f61ae45e7407d920601f407d8bd1179e02945e18bc7012203bc5e5414181222f2a07dc07b0d722f3a052cbc30fbe01f45e7805d178e08ec048815f1796079c24e8617014a059203ecbc700fa2f2c048c68b012101f65e38bcf02ca2f0c39687df0fb201ec02e8c7f17922f3c11d807d01f62f345e48605178e1a2c0af80a105c20b4417182c302720c740a880b104fe15ea07dc1490ebe246c16882e3005e06e203ecbc70d16057c5e780a10476246c17086b305c61aac16185c9049e0474058807d0c2203ec5e6843109fe0dac0fe837f0cce02d45ed83a90a320e8a07dc75f07aa2dc40d282b910460e2a05ac45f01ae0c3c0a0838e80f72f0c03d8bcd01f62f2c02e823b016a31fc3ec8bc702c605ec2b24163979e148c218891b03be0e7c24b8249012e0afa07dcbc7179e059448180b5178601ec5e780ef84762f1c02e8ba302f60ce43ec8c7f179a10c40af868b0ad2093c2a981f7066a0e4c2758263098e0abc06d40b5978e01ec5e4805d179a0dac5e784310476057c0f3861d02f60cc417e824f083e0c4428c86670ab501ee5e7823b00ba01ec5e187df178e057c0f3849d0c2e187c5e58bc701de02964c68ba307aa13ac4818b0280f701ec11d8bc318fe1f6448d80a517921d7c48d86050292115422b844f04ae09142e440a5978e1a2c0af8b790ebe20bc15588aa80f7134c02e8bc9073a2f3c0508dff04762f1c728815f0d1602440f38bcb0c3a18445e18c7f0fb21f7c3968d7901f6381c03d846b014a2f1c5e7819101dd029605284d31af203ec703807b1bd60fa42f68e59001604dc1cd8f0d02ea144c34580911e42401c5e48f9d179e2e8c0a483d516e2046c22a8d63067616d40b7816907f23c5412f8205016a110c10d40b5a0620a7c1728a2314323dd47af8f8b02c502965e884530886151411a8233078202d4176865b049e07d4052416380c6058a22ac60500820bfc2274191979e2f0c3af891b17460f540c8812703ba07a428381b2873b2f3c30b85430bea027a031c4330a3d00b6016806283232f1c345815f01222f2c15c85590aa6064416f82eb0162063422f81ca826b04d4189810486632f140bd8455049d09fe28a824280df1a3413f806e865b0e4c2ed82690575074e302826903a62f220e2c3e506620e720a3cfeb08720cb47c0824b08063e54099854d038901ce0a38072898f246c263413b8276098c06d42af8a06135207fcf7501fd03f607e82af0a750816205841904090d5e28383568b0f0dac1d482c68aa315445e7451f87ca0e7420cc4191e550fb617b851e871b2f3450783ec82cb2f443418164808f1c8402342c985920e346ff8278865b3d7c5e68feb0659079e0f38bc48aaf0a1c28a43cb8c0a0f2a1abc03d06ad1196128846482032f0c6bc85130201154629183a104d906ee0dd8bc08a9f134c2f5453d82f60fba280c1f703e6153a265cbcd086201aa25dc44d097613042ad446b87e61472232ce4f0bd5) (q (ReplayFast.packedGroup 6 0x2e8c5e1800102f60c7c01780b701560f540038a0d0222003c19681d3093a01da007cdeb178e2f0c0008dff17962f34007802f1af2358c28984d3110e05ec18f80ab000e39440b780b707aa2834088815b2062061408783f304f217b40ff83eb0736058c0b980b11f3a3d7c3458f75006a130c1be85c1007e10bc0778379179100d622683f6800f2f340a48bc70d16057c149846900ee1134003824f06de04545e486050b3211e2017c31f0d16057c14a400f97462f0c443800102f62f340a48bc70d16057c5e58035016e02c405583d500f6283408882ff005e2f244c684eb039e2c0c00784cc806b2f1c18f868b02be0a52007c49d046500065e58bcd17862f3c7af8bc7178235e400780b7016202ac03d83d302b628345078f9d2062044417f800107262af42348107089a010c0bd846c80032f04345815f17962e8c15d82690002151c22f82ed006a0fc422784cd0ade08cc1b8855c80032f2c5d1807100020bb2007cbc117962f345d1800f141a283c088806701d200d408d82bb04d206da033cbc1179e2f1c033828708bd019e5e18ba317822f340078a0d141e044417f83d3178e1a2c5e58469010a2af4083831f00860bac0bd849502aa0e0c03384cc810b2f045e6800f141a283c08882ff02b640c47ce8d79179e3d7c5e3817b00e101ee5e3868b02be2e8c14983d108d2113403d8abd1576041c088804305fe11b417681cb094212140e980070b06113a03dc293179e2f1c5d184e9030e022406b82ed006a0bfc236407197462f2c15d84691bd606146b282c907e6147472883eb07362f04269868b1eea055420e8071024617a45e48f0b02ce2c640ba81631bfe05bc01f400f97822f2c5e68bc3179e2dc45e3868b02be002c1498469010a003c2928c53013a03a40be803502360f4406782ff00e201ec2368bc9094e11340fa8387063603840ec81d6813b003c11e8bc31796021455d8abd178e2f341498bcf0d16057c0058ba3013a2f345e58bc3179e003c629823d178e0a4c5e08b710d16057c07583d1019e0bfc0c180a10706072c25084851792129c15e8007072a122c2bb8583016600ec227409d850a0cf418f82eb092a028425082c11791003e5e18085178e2f34149846917822f3c5b8809d01d2003c0be803502360f4406782ff00f60f34234868b08da07cc226831b09c2039a04ecbc70d1602745e38bcf088a11040c1409d89460e0c0c1831f045a0baa042cbcd179e2e8c2748085178d025622681f50ab60d342b380fa811308a4221868b01420e0c0e58bc9013a060419a4085886a2f0203dc46d00e211345e484c9072900061c182bd0002072c2434079817e127a01fc20d1fb63c845e5900707f2097c0e68247017500c616483e31cb23c2c1068fdb1e423dd408182dd1e2a3cac2ee8147017a40c2005c887174601745e1803100f613dc0ca800b178e0c7c26c400b9e422f2c5e18031179e37fc0058ba3110e01ec0c9810f026e0e6c26984f7032a37ac02e90071eea01e413c85ed03fe02245e68f61049600fc5e48f0b064e05d47ce83fd048e10045e380d11fb6083409981630b560f947c08f950a9a14d429890310d720c5201fcbc3006201e40448bcf010a221c03d8ba309ee06540c98bcd09fe00fc16881e8810b2f0c0188bcf179601e40448bcd04963d846ff8ba3110e01ec0c9810f026e134c6f582790bda07fc790800b073613dc0ca805d1eea02145e48f0b064e05d47ce83fd048e10045e380d11fb604cc106900702c616ac1f28f811f2a153429a853120621ae40bc40859746221c018805d178601ec0c984f7032a2f3c03c8089188e2f34218803f05960b341278331027207dc0f982150a2a02141b280da807f2f341b58431007e0f22044c91b110e01ec5d1879b179e13dc42980c70ebe12f403a80891236221c5d1807b018e1e6c5e784f710a612f403a875f012a246c4438ba300f6031c5e784f710a612f403a8195074a0ea45e3817909ba13a414f8393027902565e482490fae0f5414f8178811307740d987d707aa06e414f4079978600c40448bcf110e01ec5d1819305fe13dc0ca8bcd00ba025403c4089910e00c403d8bc317460bfc48d8bcf09ee065442980c7097a0a2c03ac88705b61ae4170829f0bc60baa029cd7902dd00c65e78bc300ba221c5d180311232213c0718ba300ba2f3c018884f17822f0c28380a100a61cb45e3815f0d160c7c04482d1059e0b342a9824f07b603241c9811b04c603ac18e85c900ea036c0268357075202d2044cba30062213c5e18bc700ba2f3c029872d1782221c48c8089157a103c08d89110fbe02a40f540e397922c840b28b0509e60e4c2078911178e08ec0af868b023a12840c682df052d03261e18558815312f41e8408981422f04044818d05be111405883dc81132e8c02e884f044e014c3028321063e057c39680a11782141c08e8553049e18742ac812703d21ae4355806b179a10c41b581fd00fe0dd408c837708be0482035c2e1063e1a2c0af8919110e2e8c5b8834501da208c16185c9016207140d240539796187c17a4031979e2f0402e8887174600c45e3806b17862f1c0488bcb0e5a1a2c5e08031179e2f34281843109aa01740c080530726046c23480eb089a093c17f841d099a11b41418177006a121413e815c80a706045e38031179e2f045d182ff0d16) (ReplayFast.packedGroup 6 0x401c033839300d637ac1ec83eb05920fcc1cd8bcb17920c9c78584d31e4208347f58f9d1fb637fc13c85ed03fe05d41fe82471ca2058c01e84071ed201b478a805304de11a406d4067979e2f445d18bcb179201245e6853f02f60c7c03383f103be0b12035c40f00022e8c443884f064a2c8408d81e509e612fc0d783028027012c2a1801280cf2f3c5e685030995014e6b2847f00a50126025806b0642004e35e80490026019a038cbcd00ae0dac3028bcf00b22f1c0008bd1110e2e8c28180710726099c218846909aa036a038cbcd179e140c29f8581099501ae2a18bcd109e0e4c196832117920dac2c38bcd0726117c29f843d0711010e2a186170085019e2fb83b50619016605e8bce80af00040658bcf086a2f1a01acbc91e1600d2026cbcb097e093c24e805d16060eec4ba8110809708ac2a4815880132e8c00480d512060cd2000cbcf178e000435e831480931af41a983b70ba5010e2fa809e807f0cbc216403d9e162f245e58f21064e0f9a01acf1500d900967ba8024805f07dc01740318156016414c402f8976029a013cab304d5009621580211f01008e7ba840508023e041258f5f00c5008621c84190759007e2218bce8037009c214400d874a0032000c00117a22f3c35c8116801f3c845e5825f039900060008091178d0036020860506c20dca005c443088e10ea003c127131a112a000cbcb178e221c5d1815f0d162f0c0068bc9131a00044278b210642029418f84f30726103c1178201006a0a8403b400180022f1c18f868b02be001c02b80cc800f003c5e3815f0d162f0c00d891b02f61e6c18f8007093a002c0068bc9179626345e78001003e0e4c2758469098e1fd40108bc30036246c0bd8bc70f360c7c0058001001a2f2c5e48bcf001e007c1c98469089a093c27580eb02be1a2c00386110c3a0544011804901720bcc01283830305009624c81e280430a0c06d81a30b65007e5e4815f0d16001c057849d179626345d183ab161a008c1418021003e0df4259836900860012010c49d0d162f2c22680db049e03c40a2826701a606f42a385490b4e0e44010823d0b39008e0fb8471049d003e5e3815f0d162e8c0bd831f000e12740008bcb001a2f244c68bcf0862002c0078c1307560e4c234844d08f20c240a8400f97960fc401180190076003a011c0db0506071c1be8369000a00fc256401b9bd606141f584d3179600345e4898d064e3c2c5e38f211746401c6b282c907e60e6c5e7801b0096008c23f82b31af2394428e8f9d07c637fc0b7817508c20fe412f840b0061008e5d18bc7001a2f2400d8bcb131a008c5e082ff02f60092011c68b02be08cc234849d07260cd200dcbc100022f3c2188bcb001a2f245e3800b10a621540c08023015612dc2be83cd070e08f4292851903b201ac04784b7003a006c00a850308621a2c0af88871746135425e834508ba0a4c1148323066e11cc04a84de804706045e78bc1179600345e4898d00022f1c345815f00162e8c18f807f05fe001c017841d093a0eac14183930b661214234824d070e060c19c828f004500be0af868b000e184430e849d17822f2c1f8802f00320df40218532805f2f041f88503089a036c266824f056a00ec013804906260c1c09a813f091200bc01e80d680870d3c01fc9ef0b1500f622f8484805f0a0c08f834d005615ca012c1cf099900365e18001178e1a2c0af88871746010c427831f001a13dc5e780a1006a0a840008043179618145e38bcf007e2f1c0af8ba3109e0c7c5e7850b033a0dac0f6824f093a0f6c01783930b2e0094141402f909e0f6c218831f05761564093802f04e604641368021050611ec2498066806b0b7c0c680b109710096012802b06d900365e58bc10a222f3c218803d09aa00d4006403d8c0a01c45d1884f06d601fc01e80a1031a144418f868b02be0dc4026836b0726152422f832100e9013603b80a1031a0dac345849d09e60f6c139836d09ba1454026813a80eb1454163407186d601fc28886051746213c01e80a1031a0c7c0af81ed049e12741ed80a1031a1a2c1b8837306da156426e851500560e4c09d403d814206343458037007a117c10e84950275010e0008bc7179e010c18f82a080872f1c01f8bc7063e05ec1278043079500fe2268c1f0d16057c01f823280d72bb457c83ba808710c401280390506010c033837d04de036a033c68b094e02c4217404384de071a01fc4310d1611340ea84690a121524058819908bd003e22681490379001e119849080032f1c345815f1796221c5e68001001e2f0c18f814f000e12f441182ab0261003e0008bcd17962f1c0078a0f178600d45e4898d064a127a003c14f110e2f3c03a814f000e155410d4007853e0f3c05b8006806b2f3c50780a1006a046c00380e9016212540c680b4806b2f045e7850701420c7c0ad83d30d16057c01780b10156063401a849d046601dc22c854905c2104201acbc10a0e02845d1855901922664168806a805f2f3c345815f05d60b0c26e81e8801f2f2c0008bcd178e1a2c0af8bc3063e00345e4898d064a127c1e880b7052900365d18bc1110e00345e780a1000e02dc05883d1031a046c0748495016900365e7850705261a2c0af84e90416110c1fa80c9093a16dc2bf800d0321001e18f868b02be0a52000cbcd178e1a2c0af8bcb110e))) (q (ReplayFast.packedGroup 6 0x2f12009c153002500b618a8bc6803f00b400f402b97922f445e68a91140e01744b48b6d071a2c6421d83b3112e29442d4827701b1007e015801f0a9a065c106803e80bb2f345b6833280b715340cb803f80b601741af803e80cb2f145e3831f02f60b4a002cbc5063e0fec0af8329070214340c181f90146036c141837b06d20ee400285b1081a1392024c3290305011e5e2815f0d1602a2022cbc10f3606ea01cc855132a2c12016c42106c500ae1258236803f092c201401382860a92001c00317a2088c0094015909e2c7c5ce82ba8027000c5e88bcf0d72000c5e88661003e0a32007cb2d09d9000e5e28003179e0ebc0508045178a02cc0018bcf017a028401c804317463e7480383af041a004c7868fdb07b238ec053810d109e2f1c728810b005637fc128815f0d1602ac18f821702ea01ac04a8255002a03f4721854f0162118472c82dd01ae00b42128f1507020a0c2f482ad08660814790836706fa011c196800f0936123c24182fd000a1acc35581ee801f3dd40078f5f0ce213fc2c68259066d011e3458262808b01f40a482f702f617fc02f80d70b8a2f1c0af831f057e02c412d4039978a14f45e3403385ee052402f80a100fa04bc04180d6805b0ebc0c68515006500ae5e3831f042e119a009cbc3016600e45e28003005600b45e78045002618140a482f702f60ebc18283790a5a02741eb83c5025e07e433481e9074614641ad401397821c7c48f83e1002501165e783a700e900e65e2853d178d00b60478bcc80272a4438f82b9002500ae5e28ba302f60bdc001860502920d7c5e780a1047211d41d4803900ee139a014c98d040606b403c4013964226342ac847d062e256c21340038006027c08b4003805a2f2402482691e16358c1ec8e3b014e043408581750166024c009802b008a37ac1648e4308c210947288e59200e2f145e18bc117462f1c0a482511f3a144c10683271fb60bdc0bd83ed0a1e0fdc014804703f63d7c001824700da02cc0498013005601145e38bc9009209a45e2817b07da0c7c10b8bc317822e8c4c682d900fe0192036cf7501ba35e416b82dd001e0244790406582be1a2c156846904661274211402d978a2f3c0168bc680933c2c1ec8e3b014e043408581750166024c009802b008a37ac1648e4308c210947288e59200e2f145e48bc317822f3c5d184d3178e09447ce820d1fb63fac6ff82790bd60b7478a843300c60244016804880c72e8c1de879b05b201fc0f882bb09d61d440f2402d8d720c52015cbc5016a2f1a014c58508c60492009cf611ac62f045e280b317922f0c0498bcd002600a46f58bc71f3a401c5d184d30a263f6c6ff8e3b0592390c1ec810d0a3a11847858e511cb2094413c85eb05ba018c7f580a702ea1094123820d049602446bc803502563da40a6842100d900a65d1898d0ce2213c5908321178e13cc18f839302be0f7c25f817b00520a9c0d8807280272f145e78149179a19c42a1861702fe17dc00984af099e084c0328305178e00ac0ed8519005901960bf8617178e0c7c262815f042e06ac0324093978a14f45e3404597822f245488ba30e3e247c427832104ba2f244c680a5164208c2016c5bd179a19c418281b5020a076c0168093008a03ca001c7f7000502d6103831480071cac00140b3978a2f2c0488bc680af0bdc0bd81c0801f003c02b40559796187c02a83b1025902ae3458217063e057c15385fc81272f342188671012614dc06d40a98a0201a203fc79b10aa04440f8807e811338ec1298088814f0434026409f97a21ae45e7409d8c0a01f429740579e2a1204795854d0bba17cc201852b0266015a04acd6302022f02047c67105f501f6302807c811311242328168810b1a34341829080ff1d4414d407d843e0884050837901ad015e7ef805680b302840c1405780ae00fe02c803e80f704dc28e4007800e2f1c0bd83ee80ef07440e140758d7a0d4a029c5290d660582024cf0b1eea2f2c01a8f15004208140128053009101c610482b880db08dc0c584371ffe066c201852b02663f7c02c8fed01e9008621c8021064e1052033c24b080608dc024c17100cd00fe024803e80d7134c254405d88360172033c4130a9a012421b803f81ee3ffc01f405d80923ffc0b6803f833600fa02cc189082d015e0c48ff280a73e04202404d87d60e6a024d03105a900fe818832a806300c45e3402b8d1200fa00dc5f703a5005e5b78300802b0a545e340138bf20c2a008c0c10185003e03e800e800f2f1c0488bc702be2f0c02c8bd1174600045e58007140e07242748011050a2aec088810705fe0c7c0098015002e00640bd84d710e213cc0144013978e001c02c8bd10002281c5d18293068e0c7c268846900dd001e00d8bc900262f2c5e6800717862f1c02c8bd1179e00ac0bd82ff00d61072015c01b1792004c5e58bc700b22f445d18887179e00040bd82ff0092107200dc013007607dc5e58bcd000e2f3c2818bc702be2f0c02c8bd1174600041b5801b063e08240bd802903c2127402e802b091a171c4d384eb09e1006e0098bcd178e0c7c0bd82ff0035004e5e58bcd000e2f3c281800117862a845e3805917a22e8c0388bc900a60c7c104817b09d619c4009804d03e6132a029c0711792015c5e58bcd000e2f3c7b0800117862f1c02c8bd11746221c81882ff0026) (q (ReplayFast.packedGroup 6 0xa000c00f00162f1400085b900050006006801308b60002007c011001e0022008c0110029000e0018009978a00245e44011803e2f12004c01308a20002001c01b0006006400b80090051002e0058282801f006c00c80110005001600780048043215400c4015802a16c200fc15f178d007642980188027006c00180190026005a00ac68b178d00361848000800f00640028003002a0034003401b978a00045e38351179d000e00b8019178a000c5e78bc700020d445e24019978e14f45e2401797962f140488bc6800700240014015801215c2003c009000d004e004802480230024011400f8012007a006c015001302f45e740038012213c2b88bcf00160004007801100061274010801b001a03ac0138bc28007003c005800305060e4c0eb815f178d004600580030506003c1c98009109e15c4008801b093a075c0af8bc68023002c0018283001e0e4c004884f179e00040088001179e03ac04384f5078e2f241928bc280230034010849d03ae057c5e34003829200041848009179e00ec00181f70012213c0088021093a12fc5e340118002003c0048bcf00162f24302800d01d6009c5e14003800605ec4278021093a2f1c18f84b080072f2400186050a0e148400c82ec801f052400083090012003c2b883211792213c15d826902f61482007c001001615c4004832117920104141800f00262f1a007cbcf000215c400483211792141c42782bb04d2002c14180db06ce0dc400e849d178e1a2c0af8080801b2f24020800302920c2417684ef0a720a0c06d84fb0a92003a005c001005a2f1a004cbcf00661af401582db05c20524018800100162f1c156868b02be005c1438011000211445e48149001208cc00681df005d00ce18a8bc6806315c405e8bce805714f45e3400580022f340028409005500765838061084606a200cc08701bd004600e8019002100be17c8476805b0014046402b842e2f1a010c98d16420082002c0050001001e0038bd0805303bc5e8402785722f42012c19d17a1008e0578bd08043083c5e8401f862e2f4200bc005011a0a0a00ac1f117a100461c98283077d003e5e4850701ae145401b8098801b2f2c1c28055085d002e01d81f700ad002622f8262800f12f421d4005800e2f12000cbcf017a0002001c00d179100065e8800b17462f3c004800b0022000c0008bd1179a281c5e28bc71782057c5b68005156210ec1d98349044a2e045be800f178a2f2c30f83a1178e057c25f831f062a07dc0fc81f3053a0b9c02986ab0546146c0cf400f912e22641128ab117861e6c5b683431542007c142810703e20314154816b0ff61ed43db839901f2003c587400980220054001800b17a2001400b8bcb033a00245e3401f868601fa00bc551000900565e28bc702fe1af42bc4011978a00143028bd1003e0d7c00580010022005c00a808f0009005e5e68a07068e052410c82f1178e0c7c002817b087e0b840374011978a00143028bd1003e002c4438001178e057c18f8023178e2f0c0108bc517a2007c1af800b110e0c7c0af80050c0a00040bd801117960e0403481a7002e0b941788bcf089a028c0244023979a281c5b88219029204a417882e305c20b441738521089a11e2010cbc5000a010c5e740158016032c0004011979e2f1c0af804b0002002c5e88ba3178208243cd891b110e00140c9884f00e200a44a082e5002a0aec0088b6503422c5443880970955007e5e38315178900461d4824280172f1c29e8bc4801318141bc808b00b100065e2800b0002000c0028bcf00860ebc05085c5001201f4019817b02920bdc30283f700be0c1422681f901ae04bc1be82630ada09c402884a3094e146429284bb09820d6c282854a80132f440ce800880172f1429e8bc6801305045e34005978e085c0328005001200045e24009978a00140ad806517a2221c5d18bc900223e745e0891b0012149c0058bc102b60194002801117a23e740048abb022208245e1400b9222042405f811b04122f0a004cf2117922f2c1938f0b1ac60f645e28dff00d60fcc026807b02ea0ff47288bc7000a056c016806501962f444438ba3041a3fac4c6800b1fb62f04132891b200e0b94190846f16e22d946f58f6109a609e41238163007a019c7b480350012063c0b78d7b11520112008cbc701222f12005cbd1110e2e8c5e08bcd16e21d7c04d8347140e0b941ca811b0a4e29541a04005979200145e583271e423c2c1ec8e3b014e04345e28dff00d614740ba83fd1c8600b40ad8bd100062ac40328ba30642134c6f58279011216ac20582531f3a2f1c72882510bd60b7401a8f0b1e2a3c842d58bc9005a056c5e88003156201945d18bcb064237ac7f58e3b200e358c5e08bc31af2144c095814d0016008c01280ff041a016a005c0351ed62f2c0108bc91fd62c645e88ba3200e00ac0318f61003d00160138bcf000a148c5e28bc7179200b40ad8bd100062ac40328ba3163200e45e0800b000a2f145e78bc7063e05ec023400b979a2a445b6896900220214005838d015a00c424e831f08ce2f3c2918bc5062a05ec35986ab005e1432013cbc9005a056c5e88003156201945d18b19007207c44848026800b2f145e380650006056c5e8802d17462f040158bcf17920c5435986ab178a05ec5e78bd1015e143402781f5000900b65e786bd005a) (ReplayFast.packedGroup 0 0x41c38003000a0022001c0070042000a003c007003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840040000000040400000000000000000a0008000000820200044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840040000000040400000000000000000a0008000000820200044000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040000000040400000000000000000a0008000000820200044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 45, 53, 59, 87, 101, 103, 174, 182, 218, 230, 235] 0x840040000000040400000000000000000a0008000000820200044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
