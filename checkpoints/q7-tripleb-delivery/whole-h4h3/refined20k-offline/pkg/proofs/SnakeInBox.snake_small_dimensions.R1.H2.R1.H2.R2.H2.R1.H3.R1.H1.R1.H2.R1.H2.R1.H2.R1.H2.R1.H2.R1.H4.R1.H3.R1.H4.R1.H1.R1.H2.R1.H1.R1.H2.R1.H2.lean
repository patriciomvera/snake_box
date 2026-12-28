import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4294)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xf21642b819) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43683d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1857032aa)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d6394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1101f7)) (.fork (leaf 0x10f1a5) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16c6d129c)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfa1b43284d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f470881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c8e8)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1b616c2984b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b634c6585b)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a631461883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2bd)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1776e75cc)) (leaf 0x17a2d459895)) (.fork (leaf 0xbe16c2b81f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16629451883) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11b806))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2102202402803004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x160eba296)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61742d853) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1101d9)) (.fork (leaf 0x2022043f861) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18bf102ae)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xd619431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a815) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1508f0)) (leaf 0x1e62d459893)) (.fork (leaf 0xfa1742681d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x5a034)) (.fork (leaf 0x17a2c45682d) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1686c929a)) (leaf 0x1822c456831)) (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45a839)) (.fork (leaf 0xda1a432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e6f52a6)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1181df)) (.fork (leaf 0x16228448889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12581a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb6294)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b21642a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3783f) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1887092ac)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xce19431823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc31853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x16f6d729e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1656c3584)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b616c2581b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b435865) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1722dc5a839)) (.fork (leaf 0xda19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x117197) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17aeee2a4)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfe17c2b84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a2334658c5)) (.fork (leaf 0x1021c437869) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc558a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc576)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x2022043c841) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x151872)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc217c2b84f) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3746689d)) (.fork (leaf 0x13e2444788b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde19c31827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021e42c839) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x6704e)) (.fork (leaf 0x1da2f45682d) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1696cb594)) (leaf 0x1121b1)) (.fork (leaf 0xba16c2a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19623445883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a839)) (.fork (leaf 0xd219422825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x10e1e9)) (.fork (leaf 0x1722844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x181efc2a8)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842e851) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x202384688a1)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3746688d)) (.fork (leaf 0x1e61d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2b452825) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x15222414809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 52 7 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5294)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a432849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15687c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe619c32863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1181f7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f86e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21742a81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10f1c5)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x164ec2582)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b616c2981b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f636c6585b)) (.fork (leaf 0x18624c41803) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x63e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e27c4b817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1528f4)) (leaf 0x1722d452895)) (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x124898))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2402803004003004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(finish h)⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1616bb574)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043e841) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4d897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239462865)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c234466851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc217c2d857) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1762744d81b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021e43a839) (leaf 0x12a824))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x5d03a)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x168eca592)) (leaf 0x1e22c456831)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722d454839)) (.fork (leaf 0xea1a432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d239454869)) (.fork (leaf 0x1722644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1548f8)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3346284d)) (.fork (leaf 0xf61d439853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21a433829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2844e88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12222408809)) (.fork (leaf 0x17e2c45782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14b866)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b617c2e85b) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x104131) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x2022043f87d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15787e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1706d929e)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc35867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee1bc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x4f01e)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x165ec4586)) (leaf 0x1e22c457831)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19224444809) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b43582d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc39867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1be17c2b84f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10d1df)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c434831) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17a2d45683d)) (.fork (leaf 0xd219c32849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1422744d81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5388f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd578)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1b617c2d81b) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x12622c41803) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x18e31461883)) (.fork (leaf 0x1d61ec35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2b9)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234448851)) (.fork (leaf 0xf21d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee65ca)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc217c2781f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x72064)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14e8ec)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1558fa)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1021842c851) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61d439833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2d452825) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x104a07) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15deb4566)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f42e83d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21a432849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2744681d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xd619c32863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d639471863)) (.fork (leaf 0x16a2744a893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16ced229c)) (leaf 0x16e2d459833)) (.fork (leaf 0xc21742a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20238460881)) (.fork (leaf 0x1762bc5582b) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x164ec2298)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e26c4781f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2bf)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x152874)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x124818))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb296)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1b61742d84b) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2022043f841) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x18c7112ae)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe619431843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466891)) (.fork (leaf 0xe618c29833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x172ede2a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742681d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xee1a433847) (leaf 0x11a804))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43a859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x168eca29a)) (leaf 0x1622b448831)) (.fork (leaf 0xc21742d81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1922a444809) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1d239464869)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x154878)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1be17c2781f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1a228448889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3346288d)) (.fork (leaf 0xf61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x18620c21803)) (.fork (leaf 0x1de2fc588af) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15eeb656a)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf21642a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf61b435863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1c619c32863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61cc31833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16fed829e)) (leaf 0x1762d459833)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744888d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1a433863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1762744d893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x87)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 49 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x165ec4298)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc54839)) (.fork (leaf 0xea19431825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x153876)) (leaf 0x1ea2d452895)) (.fork (leaf 0xbe15c2781f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c437851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd296)) (leaf 0x1622bc56891)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6985b)) (.fork (leaf 0x20220430841) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4781f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2b7)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c31823) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc217c2b81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e2444788b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc33827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e86c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c23746d89d)) (.fork (leaf 0x1962ac45883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa33462845)) (.fork (leaf 0xe21b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1101e9)) (.fork (leaf 0x1b22844c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15587a)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1021842e821) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15e6b5568)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xc21642a819) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a432829) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1568fc)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xce19431843) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61dc39833) (leaf 0x12681c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14f8ee)) (leaf 0x1762d459893)) (.fork (leaf 0xc21742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1656c3298)) (leaf 0x1822c457891)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1b432863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a6ed2a4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021c43786d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1822f45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc296)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1b61742d81b) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x118a2f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3945686d)) (.fork (leaf 0x1be2844f897) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2b3)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x173ee02a0)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc217c2d81f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744c821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xde19c31847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e434839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x6604c)) (.fork (leaf 0x1da2b45282d) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1696cb29a)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xfa1742d855) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d44c839)) (.fork (leaf 0xea1a432825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b22644a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762b45582b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1816fb2a8)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1021842e859) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023846f8a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21c434867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744681d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45788f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 52 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14b8e6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf61742d853) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x10e1d9)) (.fork (leaf 0x2022043f879) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf61b43584b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1578fe)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd619431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1111a7) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x150870)) (leaf 0x16a2cc51833)) (.fork (leaf 0xfa1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xde1a433847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x5602c)) (.fork (leaf 0x1622b45282d) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14d86a)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742d855) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15226444809) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b435865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822e45a899)) (.fork (leaf 0xea1b434865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17def42a6)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1101df)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd219c32829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c4578a7) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c868)) (leaf 0x1622bc56831)) (.fork (leaf 0xf616c2984b) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14622c41803) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19631461883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1be2844f81f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619c31843) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1ec3585b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16bed029c)) (leaf 0x16e2d459893)) (.fork (leaf 0xfa1742d81d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b42682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x184f022aa)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x10218428821) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d6394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3344684d)) (.fork (leaf 0xf61dc39863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10d1f7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43d86d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f5446f89050d8a2eb4464437d97aa084c13b43799372054a1bbcbd3113a329444a43679016324c406435d8e1232043834351979e1f7464987da86932db45b98bea866f131462484c684f709ec5ea427784ee2f5219ac9bf10b21b3433e433389c6313c2724313937a054a188cbd9061e31341b1430f86ce2f62140c28117a90c3618e831702a10c2e26084c9010a13b40ae430982f221343b58764860f05bc26e4305909a0c0e5ad8b3e860305e43b587b10ec90bfe1408c3d04f50bbe1f983ef02b90bb65ad8b5f07850bae5a28cbf16810ba6242859a85cf29745308bea85cb2f4c2df809d04610b66093812902b90b461d283a302a108ee5e9823b185a08da166c39507220542165c399072e0542164c99f145d0b1e1b6837302b90b1684a90a483db07b477642c383da3baa160c1ed1dd10afe0f68ee6857b07b47724193832637fa15dc1931bf90ae60c98dfa856f064c6fc42b5832637da0d2c1a51be10ace0d28dee856306946f642af834a37aa14dc1a51bd106be0d78dd2853306bc6e84295835e373a148c1af1b990a0e0d78dca84cf002c6e1426383ae35b212dc1d71ad509660eb8d6884af075c6b34255835a352a0dec1bd1a75094e0de8d38839f073c69641db839e34aa0d1cd1d03b6068c687425183b6342a127cbc70efd092e5e680a308d60462123c39f02a108b65ec855504570bf41af4229902e1dc43f142258ea21d4c5f5422182ee1a1c4d5867c843f04745e6420d9dfe3c04105c2ff17b107b677080011dc507ae6ea87791bad009e5e68119004e047a0f3ca891516054a0f2cbcf0fca194c19c41e3973e2ba20f0c1bb0fc900c65eb833b00620d0a0eccbcf0fc631bc3f041d19a8635140dac69117a1029e35280a717a506be6e381791b9106966f28de702e31e2c5e9817117bd066e6ea8c291bad06667008e0303321eb45e741939be605f46fa40e18daa03845ea418d9b6636c46118d8681ff366c07f8d9c8017002c6d68d9b1b3a063c00581d503ae36b40c68d5d1ada35fc00581d7035a36b40c68daf1b2636546c38d7b1ad607846ad418f9ae2307c6b9418d9b3a366c6a98c131aa9002e0f1819303ae35bc0ea8d6103a235440de8d41036a063c0cd81a5035e063400590a321423342005c00b19bd06360c68cec835f06bc67b41a5834a34120cdc19b1a29063e0c78d24836b06d4699419383ae07540d681bd039e360c6c28d711ae635b46ae8d5f1aa635546a68d3b1a5a07640d181931a1a343c6848cfd026633ea0eccd1d1a2e346408381d883c7075c0ea81ad1b2e36646c381df1afe35b46af81e19a96350c6068d4483bf361c6b88c1b1ae5076e0ed8cf902ea33ea0edc19319f907663908bcc83af358c0bd8d6483ab06b40e88d4e835b07540eb81ad0346064c68f8d211a3234346878d0919fa04c467d41d7839e34ba0eac1bd1a7907460e881cf036a34c20e8c1bd1a7d073e69380031a5106f669a81771a6d06d60c781ad1a45063e0cd818f1a25066e0d2819b1a0506960d781a519e906be0d781b52142427c66741b5801633720d7c18d19d506b60c781a31a21063e0cd818f1a01066e0d2819b19e506960d281ad213e427466641ad8016336a0d2c18d19d1068e0c7819319fd063e0cd818f19e1066e0cd81a3213a426c66541a3801633620cdc18d19cd064e0c78cef0326066c84c9097198d066e0058cd483270634671418f831e064c84d90991991064e0058cd6831f33940c6cbc919c1002e5e28cd280130024636800a830b0024635800a83070024634800a83030024633800a82ff0024630800a800f0024621800a800b00145fd800682fb00145fc800682f700145fb8006800700145fa8006800300045f9800282f300045f8800282ef00045f7800282eb00045f6800282e72f2c5e38be682bb2f245e28be482a72f1c5e58be282a32f145e48be0829f2eec005414d971a002a0a5cb8b00150526539800a828f1e6400341458cd6001a099c637000504c631a8002825f001c3198004825b001c31880048257001c3168004822f001c3158004822b001c31480048223000c3138000821b000c31280008217000c31180008213000c3108000820b000c30f80008203000c30e800081f70024309800a81f30024308800a81eb0024307800a81e70024306800a81df181c00440eb8bfe0022074c5d90011039e2eb800881ab175400440d18ba60022064c56b0011031623e8008818311ec00440bf88f2002205ec477001102ee189800481730c4400240b7861e001205ac305000902ce165800081630af400440af85760022056c2b9001102ae0c280048153060c002408582fe0012041c17d000902060bd800480ff05e4002407d82ee001203cc175000901de0b9800480eb05340004073828e0002038c145000101be05f800480db02f4002406b81760012034c0b90009019e05b800480cb02d400240638166001202cc0b10009013e0578004809b02b4002404780f2001201bc077000900ce03a8004806301cc002402d80de0012015c06d000900a60358004804f01a4002402580ce0012011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfa460883e28bfb28ac6448a3284fb2f542108c3304f917be5e8887718f621d2053c0a702410ea61d48bd489bb13745ef45eb90e62f422f4c87117a1179643b8bd08bc322645e945df800e246a2edc7e5179d176600089248307060c5c74185830a18122ebc8cb17a917564638bd482f705ec35f45d380020b3a2e8c17902a905f60be87a28b9b05dc043433b86762f5a2e3c175005d0ce619c8bd6862b001418a44df89be2f7a2e1c4e717bd13962728bde89c7138c5ef418782fa061a0e6c1cd179d071e0e38bce80f7000c03d41c383862f3a0e4c1c9179d072e0e58bce8b7705e43b24235846a2f4a11bc23717a508ce1198bd2847308e45e9436186c22f621a1c34317ad0d061a08bd6867b0cf45eb45b78fc22f3a2d8c7e3179d16be3ee8bce8b5b06145da436986d22f621afc35f17b1167e0048bbe8b2b23345ea459390de2f4208dc11b1799046608c8bcc8b1709f45ea427f84fe2f5217fc2ff17a916160bb867c8b071cfc5e6457b8e6a2f322bcc8cf17a915ae39c8bcc89f323245ea44f3918a2f5214ac0090c15096627984f917d1073e0bc884f04261d943c48bd2809301245eb40cb852a032c6dd818d1b6236cc6de874b179a36746d08d8b039e35c40708d72831f35c43728d72819715ac12c8d9d1b36063c12c8d9b0ad6032c0e78d8d1aea095c27e81d104a6076c28d82511a0e3004684418f9b0e362c0c781ce819735c40658d72885f3e8c2178fa486632f544638c97119507160e28bce86570cac198815081bb2f7c2e48bdf02de075206cc0dd01b205422b7ce35103e38da08fc11f1799146e28d8d1a84b309646d243cd879a41a22b6c3cd20cd15ae12c8da683a307446a344fd89fa355a2b4c31917b1159e5e888a510e5159657b8afd0705158e82290470ac22f7a2adc55d0aa22fa21bacf5306ea3d522acce8911523a2a2a9c82b041205cc2a7c00502b9151e76382a31d8914fe74b8e991d123a2c73e8c3f1ce90cfe19f8bd68a6f2414462453585fa139a297cbd706862ffc19f452d85c20f0a295cbd3047208c4272805908f514a61778525870e10d41e5452397a22d0c43d88728a4305b44808bd28a3f2d545a78bea8a3b2d7c17084c089c32f6418c84650945123617085a509810e165e980a30b9208c2155c7b10f72054a151c90917aa0a8c1558bd312262f3213ccbd5051209e41b2c21d04360542133c66104b70d945ec42558f921f2c0a941df891a14c426041d789c22f7a0eac55f093906be0ba863c835b1f143de8152834b2f4443b8c8f10e5066e5e88b590ede21ba0c9c9ab134e054a091cbcd043e304409140ff9ea60e147aa40fd945a32dc514400b833614740c981a5037a378c0d7825b04aa002c0d681d503ae370c6d88dc51ae2077c07e8d731b661bac6a240fd9a96357c07f8d731ae236cc6d88d531aaa03f438a8bcc81ff35b46ad8d6b1b02364c07f8da884ab09546bd8267031a363a12dc267031a096c6c98dab0016371228ec1991c19066e7108e1f0a3a383c0cd8e108a3b06f46ef82b305760a660cc8e0a837b0a6428e82591b5606f412d8d948a3b370412c8da51b3636746df8db3184a36c212cc1bd1b22363c0ef81cf834635da0dec1a304aa35f20d1c2590a3a147c0de81cf0a36068a28fc1d11a91147627e8d588a37146c5e68d190cc2345a28dcd1700c2346228aced3000e3b52289cf0d000a3c3a287cf1b12ce3c72285cfd708023f62283d03b08da40f2282d085030a421a131d08d0012423a12dc2551b02098c27e81d51ab9095612d850503a20952282c4fd1ab50666700819917aa1f34701423184622f4a281c483061513f66a980a51aa913ee6d88db30eb21d5c0b944f796b221045a244f585ee0cac16744d580020c7c26a44db97222c1457544d585aa0b3a265c6c30c8a18f225ec6c10d86054a25bc86d17a112b64858789101512ae04d815c89533a2474588b917a1091e1cd8246894b2bac64c8af289472f64163815d00aa0c4205ac3df016a0f9224ec2fd09b9124653f8a8102a5122e3ef8bce89032f64235847f80b60d7a05ccbd7068600c426484c1017202140ae447d82da08c223dc4ed09de057223cc0cd019e054223bc00501d2039c18a44758b4a12342cd447396160b8419d446f858e0c3a236c54717ad119e0af833688c713bc0af84c488b713bc0af84c688af0bf45ec445597be0bd427684e718561382229cbd302d20914119406180c22f62227c75b0eba2faa222c831106a2faa220c07902b90c4e4df8312887f1b344df8a2a8867204c63a8810885f27fc4fe8172880f24142034035806a2f5a1b1c36317b1109671d8e50824304845e6438396de0e0a210c27917a90606827818120a1107e61d827886fb2f5414e837c883b3e8c1fa8fa4823b048c5e640a7979a303c08e40a5814a029c5e6440f9eee3e2a0bfcfe302fe3f92201d06f0805102e44e8bd2880f237c3628ba10f6a0ecc46843bf877e41e2201c3bf20ed10062368bd887ff1cec63a873c87f71ed45d08af087f31b0433e43dd8da62e9451743db878e31241e443d995de331457643d7903220745f543d5a03e13c481043cda0c616ac83243bfa0e6060c83a43a7874e2f321d9c85d10b6054a1bcc9bb06f10ebe5cc8bbe8753232465388ce874f1cd4640873687072dd45f5438190b2215c0a9437f8f56)) (q (ReplayFast.packedGroup 6 0xdee1bd815c8e7316d45f447378b7e166a39ac09d010d1cce04980888e63205c0b9472f92521762396d01320451cae5ef816709de0cca394c2e106711c9e2d481848bd33e0c0edcf971f59068e5e885e9191617aa0c6c1a3031a076a392c08f0ce51bbe14486ef17a11c8e7ae87219e663d1a38fc08f07e60f6a0fcce3503f238da202cfa3080a3e9201fcbcf02ba19cc01f86a48e3b1b0424544e597be075c62684e48e37400480946bf83ce2cfa2dbc6bf0b6d1c6614c82ba8e2b38d44158e368e27172c2de86f28e1f397c7334705852e0aa435e4701865e0ca40a846ff841e08440a846fd8ed6054a37cce35104a38da35ec4eb0d791bde146828717d11bce5a18cc516811bc605283de8daf228436b46ef8eee2f3a376c5bb02a51bae5e682a502311b5e4538bea8dab3e6c7d8408981121732361ceef05c63bc2360cafb160a2faa35fcc8b09151026204815c8d7b13a45f446bb914a05ca0bdc8a502f51ae63d287a902a51ade7338e7c8d6b1a0c2c2458b97aa09dc618858a8d67160c63e856a8d631a7c2c246af8d1e23a438446a791be1a9a356cbcd01be0a7c08c46ab8b7a172c59e437789ba0f7c0b880a506ed1aa646c86a78f4e2342340c5a50d011a965e781c7184e073234dc0a5014615ea34cc489090e054234ac33d188e0d02349c8d90f6a2342348c5ab0b4a2d0a346c5c10b9e2cf2345cb59167d1a062d58b3e8cff0b4c2e9467d85f6174a33dcbd7007a19ba33cc2d70ba519de0f881f505dd19d6250849f02a119ce0f881f502b919c606f8461085919be5eb82e10a8a0cea336c5a50b3519ae5ab8a7d167d19a624d86588ccf2a1454381528ccb2e7c4b28a288cc72f5c226465b9f6210722d9cbdf09d616cc2e1465997be1724314c16d09b90afe7f98fcf057d187e7d48fba8c3b3dfc7cc461b9efe3e4a30ccf591edd185e7978f428a2b3cbc7a4450f8a2a143a30ace8f1d49184e7478eaa8c23141c73c45479cc639e2289ce631cfd0ad615a8e508333066471642bd9c2a38b2157c1991c4d094e70a8e26841b083430f8f94841b083430e8f80841b083430d8f70841b08342a38f5a841b08342898f44841b083412982af057a3bda106c20d1e61094e30882530c323af2308c60f0c2e3a9a307c5530c2a3a422a9c5070c2639ea283c5070c223992283c2b50c1e394a15ac29b056a38f214dc199053638a20ccc2830332385a017c00f001a05d402d830d005d021e0bb80cd011a08440434505904a08042a943f993761a0c0bb88510d3e0fe21e6cbb31701068e0d1862883b7068c6d081db0a0e36e2141c1a3050614146d1418183020f32310c621079918960c086248caf18843124655a03640b2328d01d2055193e80d902a8c9b3fe480546499ff24022323cfc70585190e7cf8fb68c833e847da463f9f3e3ed231ecf771f1918ee7a78f648c733d447b3463785723cea0f6ceb103d918d675981ec8c673a1c74d46319d0a3a6a317ce871d3918b672c8e6e8017002c724462b8016391a314cda10505068e31481a31af118a66ba8d8c84c741f413142bba0f6098a159d07d21010a6683d90808197032c7184251819638ba005c0cb001638ca0dec2511c31032e314829905760acc06581bd1bc118a61288e1c8c4f094470d4263a0fe098a1dfd071077d0f3683083cc8c4b417c1e6456da0ba15b2311d05b0ad9060681c81808c4340dc0c0451ba06a146a285d0330a3513f681884fc85873f5416142c19fa60b020bfcfd102fe142c7ee417f82fe3fa230fcf7d0c3b3db430dcf570a8f3d04289c20d1e590ae677e82b8856f3bec15b42b19df20ac2287cef5055d083615e850f0a263bcc1068f028a27144c788450f8a1e3c7a0f6cec303d90a46760829084af3afc12b45159d76094a15ec619057a145475c85471d91145628a8ed68c333a8c30bce8d0c2b39dc309ce610c23393c307ce39056b389414dc1991c250a0e6db81da8333141c0cc82b5053637646da82828333066470245079b3e14166ba8d8883a334240e842c59a0e0742131c2c504c61414845426384c6424a162c2c50a0e1414844450784c642420c0c181209a141c82141818302415a28dc51b2096141c820451b8302415227ec4fd2092141c81f44fd8302414a161c2c30a163f82161c17f1fd90b06160850b1fbd0b060bf8fea857f0afc2858fda857f05fc7f342b985720afc1068f0a857f144c78c42b98a1e3c9a15bc2b70572083478442b98a263c5a15bc50f1e490ac615882b7041a3c1a15bc5131e290ac62878f22855f0abc158820d1e090ac62898f12855f143c79041ed83da0abc2a38ed0855f145476f429185860a442a38ece8523145476e42578582095c2a38ecc84af145476d4253857e094c2a38eca84a7145476c425184a20ae40658ddd056109460cc8e0883b7076c15b82af0522376a0edc1991c0d074612b84fd03a2094c0ed82510a351836543876f109a16ea29acbdf0b7a14d2305caf10ac22f6227ac00109e905560bc848902b60552061c17701860274043451d96b21472273cb7717a62de423e8bde899705d4265445797be2c7c22b84e688cf05dc0508086875f13bc23342cf80020b5424382ce801300241d7460982ee0fe219ac177066908a61148bce8c0f2d645428b3e8c0b36cc3a58db08c070f9462783e68c031b9c42382208bff) (q (ReplayFast.packedGroup 6 0x13d213bc27717a90e7e10880e3073e119a1cdc48707360bec26a47af908a1dac3d785ba8d2b1a545eb42bd83d60af247cca410d8e28ba47acbcd012e047a476c3870ec5234e49889d291032f5c469888090cf20fc43348af915e2f4a475c851109a239e4b2896302a5237e5e68121183a046a46ec43f03cd234e2a0853b17d1233e5ad8b42819303245f4449b8932126c0a848cd90922cfa465c6d31202215435348c99f860b02182ca8b0609231e02e85c6918b054c0d68789107a1dba461ccb312ca079c59e473d8cea1cf229ec53d09d21322460ca7d16ae2d1a45fc9a316b622f642087549157268c45548bb8d321cfc0a848b981ca054245ac653067522ce5e786450f211dbe3b785ba915f0a7c11d48ad96ca16b2455c1e71139229e26184c902c211b42d7473784261cda44ecb5b1137210441648998bea17cc4364897892612540a8414397a2050c2c948678d0e219a44ac4650859224e07185cc85932904164489181ae036c0a8488f979a047c6028120911b1244252488b8ac61922444c29b056a10940fc8e22823b2f3408f8c070239221e7d688858fd23efc0bf44459c6a111471b4883826a1d2c5e6473190361cc2440cbd712ce0d0c3ce8bd88783198c52083c105c22f5a43fcdb31b6204d43dd8bcc8c3f124449885d8857f187c15f487d87a63e3a12ac96304a917d62fa8baf17a913ce5ea84f31906165243dcbdf09de05a4272487990d6054c4b18a2890ef2f3414f811e90eb1b34341883f10cd12de0c8819502a1050e64e84b6827f1af409f814308f502de05b815c90e72f4c739855910e339f4749486d946632145144009922a0022435c9b3136e054a433c9b70d4216121cbc39705a60c5c39e486380760cea29fce990a7e39cc73e48618716170423a427784fe306413b485f97b2096c625836287ff0ffc5e6485d85ee0e2433c47a98f5219140d7485b9352214e5208a2a909f1ea4265477997a6172423e452d9d121f44745433d97ae0cfc622833c840f198c5208bd70a59080e101820717d105860b08779179d210e2238be89073198c51748378fca401241ac2fd0bfd20c662283c68dd305b427244ff89fe2f7a373c6e90dce054a417c119182e046a416cb77169120ae1f28c4b07c50b8e1718bd690530f2c60583c4904f0b7c0ae482580aa029a411c2c7067d208646d868f0e1102f605e8be8903f05ac26e481397be05942e8808503ad20465eb82e1017120365e98239181e08d23cac2a312021e545e9480b80820572403c31316911e5605182308d63087c0278118842b1b6c35842098f2a08545e942019c6a38dc100820902b92016235880181460f7a176c2ed05c11ffe5eb82e10a620cea040c1c50102071a3fdcbd705b60d0a3fcc38905f619fa3fac0bb02b91e465e78777160216ba354c9050d51191e0ca81c48c4f0f0462b83c2881b198c200840d146518865ea86d3174a0cc2307c6c50af10b1616286208ac71e4432342bf8ac61e4415f44fd858a13f20bfc79102fd07ae0f586268a1f1b0c28742b18d860ac20e8c1eb03a2183c75542b78d860ada31bc6c30c6d09460f58250837b07ac0de419983a207ac0cc40cb83d6032a308c1eb03a218422a9c1eb03a2154a106c1d10d8607ac10642af83a207ac15747f383a207ac3078ea4856b07ac0e882b4853707ac0e8829a850707ac0e88282831b07ac0e8818c8a0f07ac0e885071cfd18b6005862c8caf0b1432b4181858a0602312c2c50c49146e162851a8a170b14285464d8ac61932324c5630c910b063c882c085871e447e482c28fd3158c7fa47e58ac63fda365c6cb0d9e054a3f1c6cb0d9e079a3f0c16d0ba11f7e36d89bf14511f3617d83de833f236c3e6419d833a067c0a845378a6e2f523eec15d08f60b7426147db97aa09fc61082808fb3069c0d481508faf14fc3eace5d1ccd1f4645b88b502e51f3e2008a6317b20bf41ef47cd920a1f0446847cb935e26c40a947c997ae00ec34a47c397ae0dcc02083408f7f182c5ef431f863e0c940a847bb9b661d2c6d845e99ef610742f447b78cce054c4988aa88f670a7413f47ad979e191447485ae8f4707440f5829b0ade10923d0ca410da228aa3cfca7d173e2d1a3cec36f06e22fa23cdc2c705e60da23ccc3751e8e3ca479947979eba3d7c1ba8f290c2d1e3e1df862308061e3a3cac84317a114062808bde8f1b117c1c383de8c5710041af400b83d618ac3ca8e230f261e34005479584a2002a3c9c1f91c1d158e7f78a8d1fe107ae6ea8dd70ac607ac5e8456382c22f3a162c56317b107463c981d10ca60b123c9cbcf17ae0b1402581d08d871b0c5eb47919f9a11347e5478fa106098a3c6c1bd01951e2e36d869d0b091e160cb87838aaa149a3bfc56f1c211df62aa84dc8ddf2e7c2fe428f851e1bbc2c9405180a200d42e341d583aa2f7a3bdcbcd0db61a742c14775814a1a8c1f1477382a606b43b347698802298c1f447678dbe197c0d7476585ea0fbc2ff476385fa117c1f447618db61b7c0a9475f973e29f45a4475b936a1d52099c133026215ea3aacb770de51d4e5bb85cb07d11d463a3874917d51d3e5e687430d2e160a304c69d0c111d362a2846d179e0aac1ec473f85ae1cf20a3c593028e17aa39ec2f90ba511362268bd6866711ec1994089812a02220d1c8a903451cee3a7874d17d5) (ReplayFast.packedGroup 6 0x1f5c07086c304190abe07082ae8fe703843eb87f2856b03843eb82b48537038414d418d81c20632212c7d70849141e3eb80e10a0d18b63eb862c80171f5c0058e591ce10efe4cd83be8807266c20149c592323dca4e1c7d71cad228e3eb8e548bdf24647ba41a5834a17ba198c20904260cc235dc8a30d7527065208ba90da628aa017c03d005d046e04b811a903b113419d45ef8bd617bc2d5881c937705842c9416382c617424dccba90da623423c7c99b0c4a1e3a3cac5210f2913fe27f84de8c27184c12b41c5979e01140e249b788da2baa4d9c40114c60f820e2cbcf02b615140e249ad871e26a41e440bb817602ac0ae49a780da00dc05b49a588d20a520e6c0a9010a07320b2c45715d9055e0b281570ba126865eb85450671233e4d488ce933b11bc5eb499b97be41ac2e5906c8a7f3a0c29f44e7979a119414f86ad00b6054437f84e6933305c42e584e4915322a41248bd28dfb191437e47d79c96082472646f597a639d474087d68ad715ac37a81ae806700cc0ae499780860dcc19e49958bf617cc5a34993906e405a4c8c04b0675218e2258862931f00ec23949878896261a4c5c6150a1d194e170898a8097194c0258bce931b0c6c3ff408781420e34043498b8b4a13224c4c2e10685261e0208344930b186c15f43e787ce30541f4498385c212fa4c0c31b17ad25fe74482451d1525f61248e5d1d16399c43845d982a621ac2ec428381c22f346cd87bb0535063e14180e19ae235cc0c780e117991b667348e7d06f5082610486d917a925ee3f48f4a92f30544423c0a107bd2116422884702a50a0e141818d0f76367246ec7f908be250240fcaf119662bba21dcbdf0cea0bf440f402d805a00dc19f40258056009419f4431886210ea323c7a111b900e65e780390c8d25de5ad88410e2525c605280a3066a2f4a400c5c91001209e41382ef12e205724bac2fd0b922012301c3f30132180a4b9cbd511b60cc24b8c47b062925be5ea8849066125b6051896092d7095c7498ea8884316642c7842092d30e240a846f18716256a346c9250d6a1a34378496187be315c1f0494f929e2cf24afc5e911092576242848c92b70bbc3b283e5013205724aaca4112a919860af84ef097d0c7e18f867a8acf159c330495982b613024abc3c300d20f2a4aac68f13a5254e0b6815484af1b0c12b450f8d86143a148c6c3052118d6361863483db1b0c0f6495196ee210459e441b8836108c1ef494f99422d1a4a6cb4b0ea1252e0ae82ef05b60f224a4c779041e2f4a392c69908f60cda1e3c3cb078e0b6c392407f97be0bf429a807f09b9168e2d1818490ef028c43b494788021da44a280b6905b26d4416494587d2018c1ef49438b7a172c5a24941886a0e1c216430393520c0a375cbcd00be1baa49fcba5136a2cf23b7ca810edd1c3e74b853f0ab21c3a280cbcd00be048a27fc4ff0a02057249ec46d15222a3426047d18fa22f42419ce35106638da1bdce951cba151a07fcf531eaa03fc1bd481d898205860b08bd09033206440e82e692772e94354c8490d5101f65e9829f046e01f4118477d97be1df42aa893980fe170a0efc1df0a6224d604284c88efb1df45ef493397be05c43be476d820a042c3d2876d0f121bb2497c06b046d24b60b088e310320782495c09702391b7e5cf89650dbd24a60b883008443214411049278aaa1efa12dcbd906d2301c12d4925909a21440a9417d8ee2228c40b817c92472f642af805f06bd210e228884292431e242dd4307860e2f7a36fc6df11f514262b0850915e10c1e2af8306923f2f545d084f2923b028c23083de921329f45cf89088d873adc3db8eb481971b0c065891b1c55032e0658e42923738d471b8c391c4524667b58f69071d1bb633386ec922f2f444248b5b0d1e058446d8592922b1b3411045718b5615c45a2484b97aa2e843e084f28dbb32cc517430797be16fc18346d990962f420fbc6d90dba054a0f9c1f703e62fa2489c013001e2f7c33a85bf02da075a488caf3192a2ba247ecbcd08c2009a429cbdf03aa157c17e841f98c6137a018cbd7086a0b8401841f99c220af45e78e3f1c8207e4711825284f72f5420f827a8327064c4294661828e05ca030c66100c22f32462c1af11891d1e5e688fd0e8e160a265c109099510ee21d8be8921f1f2c30f4909935218ca47dc9b514c628a2265c2ab099523c63228710918b012c5eb48b997aa108460e827e8c672d5c326462f8c6618bc7448e8b1d0239d461f8e72913b259457547e58022005c12382f708be0f7a326cb3f194a2d1a324c6e30ba914ae2958bde8ac7158c32642c385861932158c2c30c91095e12b82b084a3094472146c381963912326c7e50c990ae63f2900682ff05fc7d48fc0856f0adc36182b91e79213e15b8f388fd30adc79b417f82fe1fa2160cfc505811fe607188b883c3194c0f045618ac22f7a364c0e10d922f322b0c56117b11b9607086e517991ede4788bd08dc703843718bcc8e9b2d5c3db473f8922231239ec0150e79187e086861e833f1b140cf46798a621d321c8c45f080211ac47c8bcc842b267c343821486530ca41c8873e8c1f268c44e4009963a002227acbd5120a183a24ccbdf17b20bf42b084dc85f7121c17d8678872f127c1cb4321864212643fc44d58cbe213a247c9b704290b5e247838905ae)))) (q (q (ReplayFast.packedGroup 6 0x21ec5cf8a4117ae151424282fd042616f41c888f90bfa211c4b387e51412254c528803d067e251c1c54143979a028c14f846b12ea28f42c583a301b6224426b816d02861de2105c425000a25f4100419b814a1f3a077c5f517ae2f54038821317be16f45e88bcf17b20bf41c8884704162f7c5ec82fd00e216f42fa8391108e29045ea85dd01de2f5c1098bcf0bfa259c1268a410bea17f43638bd900e22f544b1896512ce2f7c17e85bd0bea0e444238bd717a22f3c2c6892514fa163c34688e702f2066c2a28a510f6e00f41a5424d890a21ec2a287e512a629442e3803d04ba09341a5833f0aea0dbc16385d10d7a026c26882410479082e5e680a3053e25d41d184b702aa00bc1688779107e082a256cdb3027636c20aac4850a8a00bc0aa8a5080e301c45ec4403830213f41df856d0566100c131420b97a229045ea85f511321e845158401139a082c45c407197ae2f7c5ea8bd1179e15842af85d700e21f1c0c8819514a20b445cf817705fa2f5c5e985bd179e29041c88a3d128a2f342fe89670ba6239c256854500c2118c4ce44c588d628f2038c5d717a22f4c5eb8bdf05fa16f45ea8bcf0ac229042668971173e1bbc21f83910c8e2f342a28ae9005e28f40d68a51028622e42688071098925c65e88bd317ae1a3c17e85bd17aa2f3c4b28cb312c60e444b8884112c625945218a7514e6174c4738545124205842464971979a00bc51e8a5102f2054c4b88960899b290417e8bd70b7a17d461e839113a617d41c88bd712ce20fc2a28a090aee163c26685d093a71e8451585fd0d9a2f342a2802f147a29440bc8153117205560aa815b09a2131245cca410d1e2d9c49889d307162a1241fc5f507220bf42de85d3107e245405289608baf2f7c24245d392ca258c39f431f97ae17cc33684350436087418f83648217042c52245d18992309c261414382860e8c18b85d282872f443478bd5096e00bc52883650ba22d6c45c8161028500be06d802e8af3236c2eb8c9b0af123365d088cc8bf717ec2f98b5b167d29265248bcc950f156473a4805900a143a542cc5d07d120be4178bcc9427010c4d0434b97ae2f3c19f83910696251442382c701021f960c88195142612da30ace751d260dec3f2852c8493143c30a82459d123a2c2968249048a153a4fcce891d16092412282c686b72f34051839104960d6c4b049f38572405a213c45f063227e220acbd7084e10544f9833b1507012c3844805945e18520a1c7b7028502ce14f85c10166092c02d835b05a220124e6c6cd0da2273253dcf2b17ae2f6479f83750c31284e1688a028fcb1c5421240d98b922f6443d8bcd014611842e48bd905fa1f944bc80d900b60cbc50980a694f33d1c5274a7788da0f6253ac3810c1206b20a0c141027d29ce54483810c12079a538c1fd17d1133626784cd09de282a537c297050129b6756829094d706540c889788baf20ec46d85d689af16f426b8a3d0ce927ce5eb804513e51f362de815105a21f3205bc047016d299e71f88a2868f0d1c19d4a5b95da33045744a59892206b45784a578322254a4bcc24712f11fee1b687fa8c6729f43194a51861a294251ec3a51479294e2828e36908f0e944234a438d0e290a528c2d10e7a0542527cf5d138929365ad8851167d2926156824a868f0d1c19c4a4784a61092522c6cd0325290e41f878a947f0db418a4a3d813e0f7a48fc855123d28e62128e68946f24f45764a33979a366c3dd8506945f10942a34a25870e12ae17784aa944711b457647198e32287e27e8a1d8ada100a50ccf351e8d28567ae89c51f051a1634289c492df236c4b74a13861e269c1f040b38b82224405183a3140602cc1ef44ab87d20f9417884aa94233aa412b4a0f82ba0b1c18a4a0d884a39a473e4a0b87d225143fa4a0997ae010c1b9833e940f028c03e4a05924a0c0a4fec9fd17ad280e17b85d28417082c30f443197ae0c64218879d068128064a282c693ff2f5c18c85c7007a105e20b833a8e471c8c4e249fd8686300c1a049fb9f0a3e5c20e8fac911f026444749f9873a10f4069842c905f028c41749f7848208da373c6e7145514de4b2884483ef07dc27cc9050a6e327c27c49f586ea3ca230cc6170c3127ce5eb843d067527c65cf8302919b2d6c46649ef87ae176a454ce8911523a2a354cba10d511c765e783d70e3927ae5cf88e710b5278e0b083d703c127863c485ba93bf2fac47b89b893bb10d440849db899213142d589ba93b322c45f549d797aa25ce422897293a32f3c40b87710bb5273e5d4890111a1192e5e7881b0c96122a4e6c73f17a11e5e711879683372f44347819a8e473cfc5ec8bd71e560dd4391476f8f7a1e243b749cb94821c223cbc2af0f2d27265ea8ba112e51e5e212877f01c11a1679f8bd91e6a3d1c3cb46098d0a18222e7c5cf0b7e2d1a4e3c8e71337298c51a49199d123a4a35fcb9f0d9a1afa19acb9f066a1afa40ec81d0e1909fe5ea8285052609fa2e3cbd7007a171c1a9833e8c47188c20147d78f4632cc3eb4889850a1f6a064c33b067e02fc06447d79482267c3eb459d8b3a16845f447d78d8e298c51847a3933e298c47c40e18fae038444446c38fae03843d14619923218620e8c0e10fae074231ec9190c79103e48c840e833303840cc461181c21f5c308455381c21f5c2a9420d9232) (q (ReplayFast.packedGroup 6 0x17044234331900a29ea05ec0bd12310c0e4398a1085ff0c6444a42e7805e0e5c1b2429791b613d2139c18d04a509767b086d8841702742e6420597aa062c3d940718a2e01c20fbd003202640a428581810566098c50e84fd20460f520dcc05500f506de7ce8fb0832338d41028e3682ab408c201410790921f8c4e440e78432039a056ca630dc20692038c0ad00e209d45e8842b0605039e5e982ad05c902f673a8bd30c2a082c1bd407180e217cc5e780ad17a21a3c2b085f514821f0446d86d3082a288c369896512c6275a038cbd7015a2f7c01e85f5179e27043d18a410da62f644b3896512c62f340738bd317a2236c4228303066209cc13085dd005e01c43478bd312c625944b38bd716ce02f42c9867502c21f840a8839680e31214038804500962082073c33517a102b60568bd881ab294c71a40c99d123a2c25488b105cd02b60568bd0818312dc17f40ad97aa30f405640bf96ee1d7a056cbdf02aa2f5c5ea8bcf179a00bc08385f30bba1c242a88c4d0aba00f452080ad17aa29042f985f510ea02fa056cbd30b7e0a7c06a891302f206440b681f70fc20bfc11c8401015a06dc0dc80e7068e03245f483590182029a06acbd3179a2f5c12e8bd3179a17d4626856117ae29440bb82e5013a13440b4823b023a01ac05882c713fa03042ad80d501d211dc50784a3005a1034236896312ca29642e8425d884a027418640bd97a62f342a88c4d0aba15845eb82e5013a0974268816904760474021806b01620b1c0ae8a0f13fa11dc05e425d97a62f345eb817705ca027452c8169047604742a5806b104502fe30788ab12ca191a038cbd70a8a118c5e685510aba0d1c19f80bf069e0d4c16386b10e0a0a5c038415597aa17cc3eb803c820f2f4401e8bdf0e1231340838bdf007a1b944338bd50be617d45eb826f179e29043d18a2b179a174c06b8154820f2f5c5e985bf17aa0974372826f0be617d45e78a410f460b245158bcd0802259c0178719102605b41188107012e11ba38cc0d714a11c265ef84848877197440743c788960f1a009c013001e10ea31ec1090222243a085c101021518d608888570ed90ade31a82b683db07b415b46378c6a18da1dfc1ed0c6d0ace1df82b285330efc14c45ef8bde18f236ec5ef1f111b662f78f8684a309444e140cb8196270a148ceaf05211afe72088a28b97172c5ef40d981b22f7a34fc31911b9191e66286468d1b1744453467d91ce1dca267c4cf17a9135e26b8bd489f313e45ea461f932e2f5a300c86317ad175e370893a8997040426545c787e617241c3845f01360bf41f5459d8212187a2c5c0110e7914de47785368af326ac521450f907a1dba284c46d0a1107860b081e08653121c19442fb87120bea05dc06f017500be0ca802e83b7076c2874575979a04a4412456d80aa04ec10f4119813a04622b3c7f30a1d14de52a88ac82372f34441811a8a47240441d88d080b308c402c823884af3a4c309424d849a1b620e8c1d104ad135e41d85788853298c0d244178852105a266c6cd0da2054a213ce891d1612a44ec442586ae0d6408c43cd884a144a127cb6712a907de0d281f7113107e65ea829f0426162a0fbc6cd11cd076e72e87f28397290436389c6834b1b74518414f8d3e0ffa0a6c1db0581051e0e58bfd039105160fc88a281673d7c4e2403d807a2ea45eb803d17be02cc5e888cd14fa2a345e7854510922d6c3798713060a1a3c46d87e3122e06942c98147049e05343c083cd0f822344291814f16f902ce5eb814517a22f7c01e834b016607dc42484cc83ef07dc5e8803d084e2f4a267c6c509f113365e888db0d1e2f3c2a2839d0b7a276c267891d033e2f32213c83b11b624044dc41f78f8200f20a2cbd117be00f4059814517ae2f3c0228bd917ae10f41ce85bd0ac20bf422f834707be11b43e080a50c16296c5408a7f03ee18042e941f797a625d45e681f7074f17cc213414581662f7c01e8bd111b61a3c3698a410e1a1c241d3814517a2236c3478b67073a16f441d8567126e255462e876317b10e9e5e98bd9073a16f42b082fd08be25d445c8bcd0f82067c29b8a5a816702cc5e8830300790d6e35e807086972a3424288cc86072ea436989c112ca258c4b940b397b22f7c1a5803d17a227044b3896512c60c0c42282130f8217245d488db0722067c4dc8bcd0f2a02ca1a5c03d17a20cd45e941c5979e0a240c881c4866b20ec46d86d30f82273a126ca871d2503460688be8807b093401e8bdf179e2f445ea8b9f06062f645eb839b0a8a172417e839114d627fc37f895312f10c0e5ec8b9f060a29042e482fd07220c0c42888e713d61bbc372833517990c0e5cf830516b60c0c4f58915014a258219ac29f06b50c0e36886be849b2f445ef803d06060e1c5e88bdf007a09341818bd3066a00f44848bd2866b2f3c5eb854508c62f444bb8bd917ae1d8c18c8a0905dd0c0e5e98841173e0c0c5e98b9f108225dc5ad868f1482191c4b28bd9066a0bf41c880a512c10c7e17e8a00849b00f45e98bd116b621045468b9f167d03be1df8718807b2f3c5ef803d01de2f620a1c5ff07d21dd420083a681df2f545eb83190b7a0e7407785f30632127c25088dc81df19f418f40718b3a174201ec0ef17ae2f54038821317be16f45e78bd905fa050c5ec8bd500e22f7c2de8bcf090a) (ReplayFast.packedGroup 6 0x5140688bd10c260744454852d000a08020b1c15902c506be4b281ae916f38dc71a8e891d1622a445b85048e7b1cf45e9498397ae0b8445343c7878e071a35cc6b913c125f62d582e10c4d000e454800286830b6c1a0454d97be1534274806692ef2f7c2aa84970a6925ce1c582ef07d50ba644b815105a208ce16a8a02807716f417440038ab214b45e9800312fe0572019c0a900650046067803b0021013e027806b046525c61b2859a92ab2e7c4de89bf06260aac44e45b98bce16e2398c96312ca281207dcb9f15d61f7c0f340f981f603e42ad85b8830b0a340c243b594fa0ed22dbcbcf0f561cc42db494d885e000c0a045eb97a22d6c34785ea85bf0b7c27689da8ecb16f41c5876492470e2c59f47f3935e1fca1dacb591239024604580910b99048e1d783b480a7014c091478f86461e3a3cdcbd908d60bf4491433397be120c199456b8cbe15aa11ac0a50d4608d21bec79b02b906765ea819d06f920e621a8838928f221420e8fac82671a8c099494594fa13da49dc2fd08d60faa1dac15d08f60ed23ffcbd706461ffa49cc711126f012c5eb432797ae0c9c33d49358b56169441441f1979e057c0f881468d872f7c17e86588b87063c2e140e18d8603845e7492b85fa0f8200fc01f00320e3c177882a922315842aa891087ff2f343638a6307fd22ee5eb831b132120c644885e08e97110423a425184a238d406581bd1c22383c61b8e3686b30d645e8411b8e96046a0e8c24d03a1072e4cf81ca856b041445d424d856a0932008c0111061247e5ef8bd302d2203405584e490af0ad442b40bf936a02fa204c8490811228e4518bce9027204c5ec45e18bc22f5214bc29717a9185630a8bd8881720ec2054107820e2f520fbc1f717bd24765a28cbd167d030e1cc80c2859f0c5c167478b874a087406680888e0b26fc3c54275974209d20a0c1411f450516382814492332f5c21a867a84ff2f54109827e922f007400c8200922b008400f820087c317241f0459597aa212446d8594834706d45ad88410345244e4df86b48a3b16ac28e8c631305243e17783e6920b2f5c18c8bd891fb0da4015835e91e72f3405188fc91770e044f048ad8b560f0a3cbc79717b1212e5a8894c8f2f0c7c17e83688edf158457845c38f2e22b22d6c8f30b591326327876e88132e840cf43b397aa24141d9884a87732f5442489c880df079c5ef81751175019e5ef85c3185a138a026c067009a08ca031c06f00c608ca1dac2df0ba105067d28405081104fe1da83b9099104f609f8141027a11ea3c8cbcf11d21e42299c91f17a90cb624185f7065a14ca486c439011a0f0a19ec5390679135e26b8bd491f32f642af805f07ca248a05bc957016e0f2a061c08d018523be5eb853113110b3e17c82ce91bb2f7c33a82f3060d231e20e8fb09173005c00882d10b820f7a456ce23179e383c2b78a4689bb24e426e46e997be16fc37448a797ae0dcc509476fa01e0ae480b876e914723a44e8478b90b21e2a447c4490b520b841e5482197be20840ae487382ba0b741854857849a28420efc2e103bd110642b8bd0808f011c220487182ba0b1c179825a90cf26a447c486387de0bc43b4484580ce21121e3c677078d215e2f883468ccf2d643338b48908f2f5c1e1833b036a2a0a05cc95701710f96628836085a70b4c1868a0280d301a402683e480db01b402783e49063067446343c590620f12422c06f10622112387ce670dea3a0c38740c197aa0a240604065908e237c03680650789211e026806307891c363478a410e1921160378067078910a63638428845b01841164801848e200241fc45f0a0f0bf44a2424d831e07ac7158a671cd2141c1268bd0810b021426f483d96022baa1acc55306b120be5e68127111d159e73a8566828f051c5e7482986262e7c59f4201840215bc5e747ff97ae10d43ff472785de20a22a1c5430e4d20962f185ed17d1060e28f818290470d245a4476fa01e400c80990290edd1e1629c87848a6714cc3c244e18032006c00e84e0904311ec17985c280bb117c02b805d048e282a409c46b04591fce5ab87f2900b04e435e47f38cce2cfa3f2c99f13351ede49a84c08f67027c118473d81421cf23d6c40f0c7d07be33981ee8a2f1eb40a9411b979a046c28b478f834217dc29343dd880211941ee478187aa408a3bac23f0f391dce0ae82c700ae0daa3b7c78f0a361cb65ef900f07aa1cb20c1c18317d501fe5ef85bd00fd191e5e6805f055a191a3b6cba911ce28d22dcc5b913491cf65e985bf0e3305bc118470990e22842382c2bd0ade299a009cbdf0b7a004a362cbcd024e24aa324cbdf02ce13bc2724647979a11ac417461580ae0dcc42f40d19cba399c0688bd08c232f3409388f48b2b1754643859484eb09d432445e191b61b4c2ea459f9d260a4228bc13b02b9135e36284d68857063c21544fd8d46178227ac01b0032007401f44d19ec217ba254c98b0ab22f4223bcbd10c2215644c5442b857a299a20aca3715d107f60fe8186881b2f6479f837514f1102e48087c106f5100e5308b7b121a167a159c6970815098e159826286f7236c4dc43598c262a1c0e842c19f5a0b021a9c9fb058108664278f4a81870864061434f9b66113c6d840d18a260932062c0c501a10aee04281c885330a6415d434797aa212446d8620866b))) (q (ReplayFast.packedGroup 6 0x32e0658e6a8dcf032c73645138196002a070c0e10a25151e0708546857b0384734418f831e0af20f5c18f03d506360c682bc856b249415a430b86360c2a349c60b10b10936126869286fb0df45ec42d395ba1b9a105c4b712a503e6006820a802b005416940f381e603e2174c30d05d10d6612683588f4f2e9446547a58f4e23dc46a88d08a671f0429945999966166224ec49d17bd1e6e3d287d0852f084c14b44b189622f52102c20517a91cc65ad897c8e531fec5eb4233862e08ca393c38b10b918266598730821b04343f94011863a004200fc9b5003d14664b385188a9326c430444498892152216dc2f105b516b65828b95149616b2097c117025d17ee3e585fa84572f6418c822a8b2718bc2c941ed94da07b22c9c8e103d905160a28f2a899706340f541458b26132c0de80cb00162f4472e8e6b0c5e18dc3878145031a10246ce46fd82de214a33fcbd31ce615644e4426b9152245c419826a8c8f0b742974593899606f40658ea10cfe0efa2a9c9a90c120c144f544cb97b2132c3238e0e8997384426581eb0196002c2a98593120a39b431786370dea1c3c72f883b1c22236448089b68cff002c3178e5d1cd5191e2a28c51008a112c39445938aa6191c5e885930aa5191e5e9840b17a1164e5ec8e110bae191a2a9c4cb03d6032c0058ea1077e18bc72e8e6a87130e2433f44cb899606346cd8d9d1c222f443548ea1077e154c1288e230f362f7a2a9c00b0aa618ba15ac1e70569135e5ea890309ad154e72e8e6a8953154c254456797a223a434786af0dfa164a28cc5610a320f62299c9010a6512a625485668d8b2f5c17086008a9f21fc256854f09f51ae601089d88d3b2f3402f8a488c2f238c2ef40938116024c1ca82111125012e53189b515162a243b08cc507f2079c473867d17ae1354025883905c22f3c4d0866f18a22f622f4cbcd018e0a7c362459995c21cc22cbcbcd018e15d22cac38b0e4d161e7c785e8893b16f424e457d873a00ea260c1e713e100de2208860805700ac01b80a6856b054c3b586b8816702cc79f8616852b157414a40398fa20ad45e781610512151401c448d84260d1c5e8425597a2123412a85990b0e082426086cd137e21d435a80a508d60f7c17e8bde89830d1c24682550b2e15f44b289630e7e06b447381e717ae1f440e78bcf02c200bc2a2836505aa1302246cbd304260d1c5e84255979a1a7412a821317a62f442cb820912ca258c47381e70e7e2f5c0d68789060224845e7854502c2123212acbd5174a09542ca469d979a27fc34e8bd304260d1c5e849ff937e2f3436382090d6a2f422cac59517a10be65ef82f9060d216657589670455182642c8608938729744e14095812a0f8a0a7c14f1799075e5ef816909de075a4a9c6ff12a605421c0cb7707022cf214bc209052e2f422fcc2990bf2098a4fdc2c704b50c2e170853109061edc18582c7130d1b9e5458a8915c21b9a08fcbcd08c2047a3e8c7890611068e05081a3047904be09787d084171bfc10549f5979e2c040ec49e19e7e2f642f0863b13ea1fa24ecc01d05e225ca4ebc31917ad11f65e985bf08f927560948055024908ae5ec845f045513f65bb84fc8f67172c5bb87b28ecf1f144b28766920b388c2b786a091c31c3c53648d78b96160459e48b98906118a3dac967120a216a2e1c5c30a8d1bc646b88e117d518e62a287b5179d168e4da838f12e9152614585dd0a92168a2f0c6391e7e3d2a25cc5bd0de10bde23580a305ee22e2129c18f04a512c65d485e0828f12c425c8146824f049c04c8124817b02f450846a19c56299a34dca0717a501a61c580688bff029434e86a1179a11ac4b044cb831a1b1c6ce43e992ca132a16dc021003a0b6a102c2130409050e1f483e30d3617fc0a18bcc8d37100434d8bd293a70a4c1508be890ef2f34230887680272f7c2af801293a3239c5ec8bd702f20e5c0a8438586360e124e7c9d5049d04ce0848bcd121619f45318132939b2e54525879493933a0474b49c1892220f20bec78702f90c3e5ec830f06c215844e043e788b20fb41f3490f870e243a4e3c965105110365eb8f2b110a3ccc20685e8878b1a0c382406985de057403483c485b70bbc16d8a3e938b26a452081a4938728ec0d249c192ce0c6c52d467f85ee19fa4d5c9ab0c1126de3da89b8933701541b0497f82e20162286ca8d0a1a26da1a0c36d068124e658d8af7103d1f9e5ec8f3f01fe18ea3caca2d197628aa359c7770fcd034653180d110f11a4e72e83588ae31acc5e6425f84be21245e8452d88be2892138c5cb0ae1097e12f8271179a036c06b869917bd09c65d4819f17a109ae4bf854f0a59097e5d4826b04e2097c5eb8939179a2f4406b8bdf13362f7c42486e30d26102c5e985c917b21e54186499b93360c345ec499d969e2db4379493988122f4242ec5a50075097e49c8bcd01ae036c5ec825f10ba0542290c16103b10fee3608b1b07f50e16298878284bf24e45e686e304be09ac4ce8ba917a221243498bdf0a4224041c2499d92722f341358271133a22444cd8bde933b2f6442e499b979e254c5e9840b17a1265e236853115e126464c48bd107f2079a4c4c5ab0b4a247249cc40917a120765eb844b008a19ba2cdc5a5071617042cd4613936a10a20e8c93910390346341848e800b038472e8547031e) (q (ReplayFast.packedGroup 6 0x6660cc8a66842f103c32041ef97be127c17c41898a8a1732073c8b10bbd017e02f8bd3055a2f7c0c48bd302de039a0c4c8dd17a62f7c415816f0b7e157c0c4821703dd20ae5ef867505f205423d9c4870d321bfc3d94005896200123c7c09102a10d961b287268eeb14c43c7400b801618bc72e82508eb3101c32646dd82d6075232dc4ad0962091227cc9370b5d0e3600882e883eb1dd416341f18f822ea427c40f19f1e196a01fcbcf17ae151401281f1008a07d4163803f01e21a520e6cbdf02ce07341c6469d88be0c644a0465b8cb63e6c0d2c1a50db912c66d987591b61055e25081568137026c1f9882a84bf2f6446c88490f8212c412f84090d3907d616381f502b923861ce83a10cd50e4e2f983928a471f0429148d988162f4a46acbdf090a14d2469c38f124523461ce83a10c99232e1c3846112b510e621c83870e3e0eca1e3cbcf008a0f1a463cbd90abe08aa097ce8b025e3a22300c8490c0122967bd841d13090ace45282b28c570e5c04a43e597b210041f2862a914f2f5c022844b05c2207462889a0914322842ef488f813a19d20f7c05903dd0e4e2428392910b0f3444940b381663e0a1fece2b07f918065d083b4865739d4300401797ae0c641b9832a802b0e2c00b849300291cde51c867087270e4c2d287368dc7293c36e45d58dc6097c2ea412392ae048a43ec649104119c673a8e7d0ce20a4205fcb59017d217e17085a512ad1fd65eb85450b4a0b8445389570fe9216604a86e18896023437047f384321812135c96b04d6224a11bcf33046d180651c86008f3328e41e646fd97be172437e42378ff608da3a5ce751cfa2f4c2cf829104d619c672e8a2e86470c8c21a8670892b12544ac471985c216941e546e597b20bf423588f88dc30b842d283c2800b36740c68e5d1cce39f45e88bcd000a095c36cc4ad04891a065048413114d0cf619e8bd68c7314c4236863915d5191e4d78b5711a50abe5e982ad0e31008e711824b055e008a316c24b1c46366c6c387bb055e0fda17fc393086a0bfa302c25d0f321b62300ce7d1125141e5e68bd3012e141a2e6c2e1068913e65ea86e109f1161e177838707d510664b38401083228a2209c9670cc6104c51541f583ea015c03d454d8cfe397c38745159e661fca283c92f023914065e682a50a01138e1c5874a80cf11ec0ae82f500cd132610e87d888ff3cd428a446985a200ea203c44b0e6110162d28970871b2f7c26f8c6509c50d061c6896880f301e403b81c882430d045eb40338a8e28bc43f80d4805300cc014812087ef2f346cd860500450f8e2de850687b72f5c1ba8bd881ff03fc5ec43d3834a17ba1d9cbd702ba0b1c195432797be13bc193435f90922f4219fc18f120a3842195c43d10b10c9e0b484de864b0b84192860085bb0bf42e4846b12d90b5e1798a0e8497388c31642418b9e21ea11bc6d9034b3cfc7a340ad861a19d4361409580220542045cbcd0146009a025cbcd00b6092a01bc965118900965eb836d0c8d007e5eb836d05ba0cfa00dcbdf05fa120c1fb801f08f615545eb853105c2006c00c8bd906360b1c42f8024804728e43bf82bc803f007c04d801917be120c2e482fd03ae0bbc2e3802317be171c24185c905fa075c16b801f01361554361803700320bbc2aa82fd08d611fa01bc7d71799008e495840108d62f345cf8866803f026c00c8bdf0aaa120c36185c905fa075c16b82ef015a2f7c2e384830b920bf40eb801905de0b5c04d85550d86022c0a8832b00462f7c2e4809b0b8e155437e84830d860bf416b81d700320bbc045832b003e2e7c0a8817513663ee47bd887f080a388c00585b30a9a0f54807845908d211ac6cd84cb0c5a1b9c31788cb006e258c1c583d310fa3cfc5eb8f2b20b20dd429886c51b0e1b1c41c88ef064e27e45e78e0f0ade101c15e8ea10a7e28cc536896b077e39744f0897b0e4612a4207825d0b0e29ec31f8f9b110a231c30d88c9057e0b0c2644037813617241f1808b02a205d401b809b0b920f8c4d9820917a22e7c025868117ae0b844ab86c7107100de01b8b9f11962b844b1838117ae223c5f48241012a0eca011c961004614c45eb40ad979a11ac23f402386be2f5c01182e10676198c309409593a608da045c09b1366022c1c6809507b6198c4da81a5015a1b945ea82110b99232e2e4809b1366232c1c7886c91970f8c4da886c88ff0fac1c6847e91532f641b7845906d11afe104821313e22f421d4c2a3053e0ea2029cbcd0252014a0c7c18f14ce1afc48d825288b7116c43948939cba2f444b587d10ab239d45174861808200ac19c485d858e216602086948ce72f346cd87bb055d0ff6533879303190bc622f801d05e2243a1fbcbdf0aaa019a0f9c67307ee0ff40f944c58b7a0bf4262447d842e11f2427c6e70de911fe5ec832b08fe054241dc253145d131e16e8a3e8987131c62384c28feb194c3db87f48dfb1bf45ef418d831a299c35f891b04e518b62658e2b0d7e2414708827288572f3c707856f0855164e316859283db144c373862f0cfe07b2088c5130dce18bc37a81ec8073044401c41998996066236ccf630db11b767b186dc8bdf3d8c2f748339ec21b722f0c84f0bc11fee4278f4c8fd31fa42f047f38fd23d32148ce9505211f4674a8a1084a3094473547cb84a239b2005c2510015) (ReplayFast.packedGroup 6 0x14e7c7841d00a505e65bb8379129d03f653e816a812b403c5ef8ffd07aa0a62046c08f07e60f22009c959059900465ec80110dfa2f4a008c013002203f4546884113e100465ec86fd17a62f5c07e8a8d10822f7c243848917b22e7c12f8bd500220254170844b06820234313871f094e09c442981670672252a0b5c83d0f722d6441e87b1105105561928bd681ff0dcc4c340fd802605e45cf825f17aa2f7c5ec80dd05fa157c5e9872b108203fc5ad89a913e21c4c1828a8903aa11540b585790ec22f5c47380fd03d20f9207fc0ff02aa0e3c38f844b17ad05565ec80ff17ae023c06e8bd310822f7c12f8bd50022112c203871f0e261b741a040ff97be2f642af872b02f22e7c7dc900f01ba05544da8f8f137a2f3c4df82ab17ae03fc79f841d1ef6157c17e83d51c1e06f45e7801304be3a840a286e5058e18ec72e8d9b104e103c065818d0c2a18fc33f8e6712ce0c6c5368303205e173436a88c90586193c2ef82630aa6142c81389931ffa071e53e883c82ab2f5c5ef855f0e560bf45cf86e5058e05545e6882715122a2c02b86150ec210641b0416b979a031c16c850082ab043400980dd17a621045ef825f17aa1aac0aa81d502d602520ced001204e1cb42c2851b0aa617e20bcc17917ad00fe3208a4f111600fa0c2cb7702dd05e612f8bd5002606746628bdf02f22d6c5ec845f00220c6406e82fd0abe2f4c3958841117e061400980dd17a6210422a85cb119d06163b98185107e26a4389418597be0e8412387130db905e621e817917b2117c18c8184807f193c7c185df036e00fa0d1c2f5104d06760098bd9033a068c06e8bd2834721044f8419d8632117c21e8179030b2f7c17e855f0e561dcc27682da82f30e1c38f400996e600220b7cb9f136a253a0aac087011a1d645e9414794fa0ed4475883c819b1d8447d40538c7e195a01fc263119218ba01dc55304c5004e12f80130076259c5ea803f17b1004e5eb8155002616242bf825f17aa17742f385f517b200440b780cd00762f3c0298bdf05fa19d43c5814703e61da436380fc828f00ec5e7804504be2f54144818b02aa004c2f885f5151a071c2a584a48027097c01d8bcf17aa05545ec801117aa062c5ef8013093e051a0b7c25f17aa0e9c5ec415584be2f5401d815512ce2f6401fcbd700222f3c0c5803f0f1604820aac25f17aa05542f980cd00a626a452086ee82ab097c01d8bcf17aa0a241028bd3019a062c029815517ae15e44738bd902f2004416881470465055612f8bd5019a014c5eb89a917b20e9c52086ee828f05545ea4121838a0ba2066c25f17aa00ec5e7828903162f7c066896717ae2f64022844b00220e5c009855f05fa073409081510c2a1e2c0ae40cd84be00ec5e78bd502de062c14480cd0ae62a342f885f507162f5c1e3846d0949033612f8bd517be2f640098147019a18ac5eb414782de15dc5ef8bd90abe14d403f85bd03aa097c5ea8c3d00762f3c144818b0502074c27a81470b2905be5ef825f17aa00ec5e7818b17ae2f6400883970026055623c8278827b16840c240cf8db60882062c993204e142c32088871116400415c901302a901763b08740807700ec5ec8013071a086c5ef825f17aa0a7406e81ef0b1a11e40b7819c80772f7c242838d00a62f4c2bc8b9f1352097c5ea803b0be6017454581e711ce1e8202ec053071a26a412f8bd50be615e45cf8bd917be16f40ea817110820c044738a410bf900ee5ec8bdf0b7a157c29a838d00a62f4c2bc82fd0026086c12f8bd5054e01740f381750b660b4401d85a1095e12d409e81fa80bb0e340298bd30af22f645ef85bd03aa05c4420830111ce2e7c307855f0a6a01fc17e80130436097c5ea85b300ba033c06682e917ad0176274825f17aa16f42af82a7173e26a4029827d051a0a1c37b8459034613a417e855f0b7a0e743b1805d0afa03141b041a3948217f2070c0e112d505be0b785bd0e7a0e940d1846683f72f7c2af88d509d216f4242864900262f5c16780950f160ab416380570672010403d81fb10850a9e15389a4871b2f7c12f8bd517b2004c2238bd68437097c5ea8bd917ae087410d838c844b08940b94775a05e142a19cc33917ad044e08984a2888f0e5c3ba434586de111c1a247938dbe079a28bc8750a2d0a96580846d0171014e12f8bcd17aa0a9406380530f262f6232bc88b0cad116e2a2845a8f272f7c2af8bcd11aa11ac417847a8eeb004416588588ca3107432081b70562194239ac64f0c8518c62ef8630867301041b98338833306343c981988c5f264c31746578daa194632788c90c87177c4c9863184c618be813862e8533193c4c985df204e0a64317c50b0aa505fe7d6817e85730ae4328462d906e1942312cf9b0c85144e28986308c47144c31745dfa0b2195a2c2d0590c49154e82c8622829328a40a48a2a89ff06d42c243858b9613fa178c4ef098601dc27242b38d8e154a01bc6d1006d02fe42080be82670acc5e941058d9a244a010c02105e103e606b80f882030404082813281eb120c1c240f381ea03ca28ecb590a3907c60f88bd48a6718b45e6447d88fa2f4a1c4c53317a9038615e80e0821b0c5c1c4410982120432008c00d002117363f98bd8857b063c15e42f9872a1cd20c0c4830aae1dd2077d0270a1640040c0872d01dd0ab65ef855f10f9))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4206ac4fb044502a67bd841d02fe07ea03ccb9f0a1e21045ac8bcd121629f46c381eb010a07cc3738d9b0f76008c29f86231d4229b415b8e2317aa10747bd8f8f17be250c03c8bdf108229f45ac89430d162f3448586c7088e286c32f857b17b2029417e878c80f33ee43638227088e271c5e78e110f8a197c4628f2b0e9e1fa45ec840f05fa18fc0a183f301aa215c0b384fb00f240bc20684f480f32f3c5ef8bd70aaa26040cb8539067a0b1c03c84df01520aea042cb9f0109059e79f85cc810b2f7c0b383d517a23ff4042902f1b0e07ac5e687bb1b36066437386231d42403c5eb8f2b077e2f641ba86fd1cba060679f8f2b083a3dec7c78e670e1e29b43f4840f0c7e25ec181825d0e4613ec21b41678302361c0f58bcd0f76366c0cc86e717aa02140b38bcf1c2209c429f86231d4229b415b829b205e10747bd8f8f201e2f5c7958bd91e7e27844bd8375081e097431f84fb03422f7c5ec855f05fa1b1c5e7818b14fa2f5c4eb88c717a2185403081dd03d22d6422388410286250c3e28965113a2314177842d08da0aea0d0cfb906a6257c3918bd11cba09e20c0cbd317b21bf20b3cbcd121629f410d87ab0c6a202458d8b1d107a2c0453e8bcd12aa239c326884b0ef502166c381eb179a1eec6cd81990dce188c750818104d23844138853f14da0adc0b3808517a62f6437e416784ca2f42042ca7d17ae09a45e78539179a1b1c5ea81a117be155c5e88b59088e143c4208943138e1f1432f88c517b20bf418d861f028619dc17781c902ce02120a1c90b14fa1b1c5ac84471082250c469865f028509a60c08d8703d62f343dd8d9b03321b9c750826917b20a545e6822717a10a565e986fc84d32f4472e8e670e1e164c53682659ffa3ee47508bd5083a3dec7c7900f17b23cfc4f086fd081e0c0c31f85cd0e46222c124c4fb078d089e31a8a7d16b2210422389c709a906065ef8bd717aa0602111c40d06a508463dc88b2841f29f44d4868a841b23a434786c7139619141e4416b8d1628840b541ffa04e1874203899283fb245c10640efa01e3dec1d081b7074e222c46480ee830f367414c8e231c222f3c6c382490962107a0bdc69702f5012e0258bcc80a32f7c028818681330264410415f86063ccc7a381fe80a32f7c17e85c90422083c13282690bc60e1c22f85c708aa1c04476878d07ce01441f882270446243c23d84df02be07f42ad428b97be403c1ea865083ff0f6c01f41878516117c1c3820f04221c0461d832908aa17242e382fd0ff212dc02889610ec612ac14a83e708f6089c11183f102be061c0ff8a7084e3361c0c7828307ed09267088d9d1b0e388c14c8271049113ee7c7841d0da913d68078352895f3e3c45244ad895e2cf2160c41d05810d4e25681fa82ff3e147c782370daa0d4c30d861d058605fa0bcc79b02f1130615e8303090e215a1acce751cfa167c45b8670852339d46c38e11031e399c73e8bd3179e25ac05e812f053604ac36c42219b0e063c7338e7d0b3e0a4432d8546800b367473a8d8704a639745178bd3000a0d620bfc17f044112be6618b42895b2324161822193e62e7c11044a783ce0612138cd9d179a245c13842799b0e09e21e3c95f11920f1a22cc2e913e110de7c182b1029a1cd21e4c841135613021e3c9f308b109e607083c91109075e5e6846517be0bf42e482790146075c2c340539ef60974029432f9cea361c0c78d9b05060af41e34195870e117c5ea8c210bc62f7c17e8a570b9223b419483e707e225e4197819500a214b41938551086e156a24fc2830655121e48b8915121d119e5e6846505fa172413c80a3064e161a029cbdf201e0f54029445997be403c1ea864f03391156194820a888f21045ac850f10510bae17588d30ea510de4e98888807f097401f442d97be0bf42af84de82f71a243a1817a870b2f6417e83870b96026c22f88fd0a5a05a41c2441f931622dc0ed428b886e0a2c2a140e1910a15bc45b8e1101c103167c180c4883313540a940c5836e23247c7841d0189101e20e82c0829b3e3c20e814c879336cc6d8887f0eae03521e3ce7d01790e9e30e8946836f10740db43a1883a1902153c2fd054d0e36711825287032f343dd8d9b1b0e399c0cc853286f30b3421a842c86c713f45e9420590e22f620c6cb530b5904be0c68e671b0e39f44b587d1025e0812062cf970189012e06d804a867f0d4c32143259516079c36889ea864727745eb42ff8196188a155c37305550bd62b0841f093100ae5e6805500560d8a09ac1350ada0572174c9a9198a2b8408587a103cd04d65e6813511e90836256820c85b3119417e880085730e3c4d18974851b39cc14640ef8c5a264c07742ad81be0bfa143ce23050d0a366c3828c8533388c6c38bcf1c22094c14c42ab80860622153c0a30b0d0a766c38672853328bc3bf8032851b2f346cd87bb0b850a1e5e78e0f0ade20ea13ec6d3174a1a9a13ccbcd053e037c4794271895a12a20cecffd07aa0672123c1e7070100ce6c38033145d04b61c385f7064500ce37c8547006604b427d4221857218c210dcb010f562bc2102c4fb0a8d07ee1ea8bde812b3ff420e8641012907de32a81f6812b0ac4160809483e707ac19f41a3834605720f7c9bd0c0d07564da8950839b2ddc0e641d38f961bd20e6c9a3168500465ec8011114d) (q (ReplayFast.packedGroup 6 0x14a098c9a9001d00de5e6800f0a9202a45e8884100422f7c0848131151a2a240f381ad0cbe2f6422f8bd7063215145e88b5b13520b8401b871308c600f419d84110f2d04c603c800e8213003c1068bd081fb191435740a9801e2f644848bd317be0b7400780a91352290453e8bcd0dde18245e840a9801e2f7c05480fd179e052c5d08bd902fe2154084813082ff2f4c4ba835f11c1052e5ec814b17aa2f7c0548bd301460a7c4a480fd00422f3c58087ab14fa0b6402d8b9f0d25052e484800e81fb02a453e800f17be03f45ec814b17be2f5c054800f17b20bf4017890901a9052e1c48bd3057223345e8413190aa240435386350d9503f6054800f17be2f5c5ea8bd905fa00bc48480d588c22f4c051829f12922002054c0a9179a10245e840a997a22f6407e8b9f17aa008453e800f16ae2f7c5eb831901522f4c098800f00422f3407e8bd517be02a45e98b9f0b920352098cbcf0f562c044d488e90eee182c4ca8a4d060a22cc3a68384821f06640f940d597ae0c643478a7d086a23b44d48a410c120fd41db8a4d094a191c23680d48153117c17e8b9f179a29f45ab890b0a9218cc46888410a1e13dc4d789430bf612f405440fd97b20084007810f17a22f3401080fd001d043e5e88bcf0f561e4432289a914fa2e7c3048a4d138103f63478bd7063229f45ab89a914822e7c363879f0c12293451a84a514be29942368af715fa03f44728beb0296093c32382e3086a035207ec6c70d1e2f5c38689cb0ea224dc0a5824f05c6105c34e40d5940a06b419d865f006d02a61ef81ad0cbe02943a385830e921594578853716360e0a03ccb9f135219345ad8bd080a30c6c3c2402180f200845eb8bdf001e04b40288bd080f32f545d086d312de2f42028c45910822f4c16e8bd880432f345e8807917be2f445e6800f00a200845e9407988122f52028c84117ae116403c8bd88043003c5eb8b9f0d8e16645ec814310b5003e5ec8b9f17be003c01080a117a100865e8805117ae3a845ef800f05ba361c0f586e503e607b4373802117be0f547fe902f05ba0dd48078e5d0301028616e840b17a5027e46d8620810b15141d7405385c211ac17e8435070e0c64155860305de11ec507402197be003c16e8e731b0e07ac5e985590a2621045eb8051205e00846ce8ea108d60bf41ba841d1ef63e3c8078b5914fa251428789c705d62dd45b78f3f0dca3cac07e84a507de0fcc71181f3077e384457b8afd04021b9c2a6863b069e29b4207885708ee18fc3918a7b015101465e88bd7001e2f540968fb906362f7c2aa80211b3a3a8416e8e7317a611ac17e8375083a3dec7c7900f1b0e07ac2ac8f3f0dca120447e81f30dce15340f68a6d0c76103c31f805117be003c16e8bd310822d6453e8bdf05ba2f4c23582fd05d6250c17789610efa027c24d40519ffa0f5417085311116193c72e8e670606173427d88c9132606744af86851316170c143887f11720df2010cbd1004240bc7508bdf001e0b745eb83751ef6361c0f5805117be003c16e8bd3004240bc7508bd706ea403c6c381eb078a1b940f986e703da014c16e8bd3108211ac17e8b5903de29f42e98943035a296c4b08561021e08aa029cffd07aa39740c040519f723cfc37281f30dce15340f68a6d0c76103c02882dd17a60f143638841121611ac17e8bd716b207bc53e89450a1e174c33e81ad0e7e250c57484a516ea2dbc098893912c2158457e8751014a043c1f2874080a33ff4029821906063974733402197a22f5c0078bd5025a3ee418d8bdf1d420b745e9846b05fa0dd420e8f7b1f1e361c0f58f3f0dca204c0f9810f0dce15340f6896114da18ec2e5840f128a18fc7fe888b0faa062a007c00f17422f340078bd11092067a007cbd900422f446c381eb010a07cc3738d9b179a1eec011853f0c463a8453682b717aa2f5c1ba819717be0bf45ea8bd7073605fc5e985c90f1a028406a8bcf0416014400781950d3d065e5cf8fb91ffa10747bd8f8f1e7e2784207863f1116062c817805312f63caa0c5cfb91ef63e3c807801b0606059c391824882ff2f5c5ef8bd5004201e48178b9f08be0bf41ea8bd11ffa361c0f5808503e61b9c6cd8bcd0f76008c29f86231d4229b415b8e23083a3dec7c7900f0ab23cfc4f0840f0c7e035470884c11cba173427d82b10c9e177c13185530a16409c4c9814d1f061a14254898b090e0a3206ac41d1f1e3dec6c381eb010a07cc3738d9b179a1eec011853f0c463a8453682b713c2103c31f8f3f17ae2f7c5ea802100f240bc5cf837507aa3ff4711829d201e15bc795897b04ba13ec158864f0bbe098c2a9850b204e264c0a68f830e463974442407986320e6c29884830aaa17dc29381a70d3d00866c381eb010a07cc3738d9b179a1eec011853f0c463a8453682b71c460a7420e8f7b1f1e403c03c816b0bc2103c31f817f205e03545cf802081ab3ee40b380d482ff2f6403c8bd3003505ae73a8e7d17a60cac4b58bd1122e1c54122402197b205fc81780791cea2f4c53e8d8703d602140f986e71b362f343dd80230a7e188c7508a6d056e388c14e841d1ef63e3c8078bdf0042171c100832b1e561c8c4f0840f0c7e02a453d81db1c221eac580883d113a258c5e8892502d505fe5eb8bd500f22f4c5ec81438bee2f7c19082fd0aaa19a434f407980f2) (ReplayFast.packedGroup 6 0xed4428884d11ce27a44364023801e004c4da8fb91d422f7c5eb8bd316ee0b845ec8f3f00462f4442081d510ea22f434888c3151a2a2454584a70f2621b42668175179a36743ca844d035a03547bd8bd706ea39cc6c381eb17a62f442ac85131e560efc31d840f169e2d5400781d5151a26d45bb88410d220b848078bdf11d22064322868d09de13c40be854f021e1b9c2a68a6d12f600cc7958545012a147481781bb131903565e7854512b2260c1a081228067176c24581611279008e00789b5006e2f42009cbd717aa00cc5ef8bd9001e008c5e8801301262f3c3d588e901be11940508319136a0b8421a80d5151a318c244894f16e62db407180f1142e25945138963124a2624080803317a20354546800f17ae2f545ef8bd9086a0b8401180df08ca26d405080130126038c5e787ab0a12119a080c8b50676211c25f870b059a0584496805b06a21b043ae80a681e32f5c21a803317a20b845ea8bdf17b2008c06f800f08ca26d40508013012603540718bcf151a244423340e3801e2a344a78b6d16e62f3c3d588e917ae2f6418c83f90d8e038c50b896512c6239c492876b061224745aa80e1116a16bc3858afb0ea1038e53186c716da2dcc5468bcf0f5623a426d850d094a28d445a8afb14761d441a483d703a223fc30b88650bb5038623689970fde16c206acbd717be003c5ea802300662f440098093179e26d427080d501b22f540098bd903ad03665458a8907f2239c06c40a9951211940ba805b03ce249405486ac81b30fe420c40d597b211945ef894f0b9621ec153409397b20c6423289b50652138414f802f08aa1bfc04e839501f2024c06a8a8d129e06142e587b300fa136410240d588f615145ec82e1075e04fc16b84a28143120c18c85f70a621e0c0d480a0816b19ec10540a9814a0412009cbdf001e008c0198bd316ee2f444208bd7136a253c5448a8d0d221384170843510ea091c0d6817500262f5c5ef8bd105c2138447486450d1a13bc2944013979e1514009812281430c642fb80f5034e0de204acbd305c20f547fe8f7b0a8a0ebc2e88e5d09e2399c0be894d02bd01b60b0851c80672f440198a7d001e0ed4428884d00da2f64007803314fa2f545ac83b510822f4c011820917ae0c644da8bdf0b9e214442688e7094a11b430f805280db2f3c58088e70949014e2328bd305fa028c34d8586806f2ddc42084ac8067008c5eb812d17a9008e5e8800f00462f3c70880370066003c029800f006e2f5c5ec814317a9014e1da884d14fa2d645e683f9136a298c363879f11ce00245b684a5146a2bdc57e8a3b06921d4447f857107fe197c4f685d9153500ce7bd8f3f1d42361c0f58d9b179a1eec08786e7057a14fc536828317be2f5c72e80e10b9a2f645ea832d205e151418c843505560ca41708623056e2784207800f07f2014c391866f123227f43948e751f0624dc37f820b06de0dc44fc8033036e1d9c049898b03ce057453d816f0cc205a430e80950b96169c2d485ed13a607d411c4037979a0fe40298bd280472f3400783f91e7e2f646c381eb1b361eec08786e70c463dec7508bd5201e2f7c5eb82e10ade00dc71180230a7e29b415b89e1081e01b4054806d17ae0b845ec8319086a2f545ef80b5179a2f5c170800f17b210d41da884d160229f45ac87ab11d20fe45eb89b514c61b1c473816f0b5a002451a84a516da28ec29c88bb014102d619482ab0a8a27f448c866f06de0dc437f820b036206ec0df80e301261f6c13d847b052612fc2d388248153383c42b85cd074202a43d588e9001e29f41da88b30f22249449b87ff12c620f2054cffd07aa02a481787231f0606dc158864f00a6177c73a826303b6154c53d81ff0a1502a65ef832917ae0c6421a85f70a62120c07a88b5034e06a43ec82cd012626d43b388ef0172079c16385ab048102861eb86b280db2f3400783f917a6014e08084a6806f2f6437e8bd317ae003c5e68bdf07f2129c1f48061118d003e5ef8bd1001e10245e68bd90141008614f804b01a9003e0078bd117be01b45cf8bd908be2f5c18c8bdf05fa2f545e88037179e23a4007802101be02a401b8bd9179e2f7c5e8884105fa003c5ad89a90c9a0c143898a8900a502a65e980d50b92028c14f805b12560c4409289a70d36114c10485ea80db2f6403680a913522e7c17e8b5b108219343898325020a17fa054cbd305b901b600789a9173e2f641c88bdf05fa2f441828bcd05661b1c5e989eb0b92033c052896080a7210452084cd0d5e191415a81050bfd008679f8bd91d4200dc5e7856f1b0e10ac7078bdf01520f545e88ffd004240bc7c7900f03d62f346cd82830f76042451c816b1e561c8c5e98e75109e04443a585e11e6608640d280f10dfa0f4c3128e230562076c3278a7b067d00de5cf8bdf006e2f4c5e8800f00a610245e680a300da0a7c4d4894906960362036cbd308122f34051846111b621243e085c916b60ee408384f30d922cfc151838f11e6047c05a806d02ba114c2f54053806e2f7c5eb8bd517b20bf4029802f01a9014e5eb8bd9006e2f4c22f831917be0bf402985c917a200840078bcd02622f5c5ec83190a8a1a3c4748a4105c20d7445a843482630b8401e88fd064e14b2029c9a9001d00de5cf8bdf001e02a401b813117a22d6c3268a8d17ae2f642a282e108c6))) (q (ReplayFast.packedGroup 6 0x4424802311b61f0413a8bd7081226d40288b9f123a253c04f8849173e0c645e689b511ae10d45e98bdf04da09842f185ed0a0e00c4232831917a62f7c28484e106fa05a448f82390f6608fc121805b00c500c628e8729006205740b480830471018e3ce831080a3102c000402b816e0622011c347001e00043008bdf17ae00ac5e7854505c2236c4248ba10f8217542048023136a102c369837b17a60a8c5ec8093005e1a040288a8d00c605dc34181050416029418b80a10239018e5e981e702021992028c00f000218045ef8bd7179e102c5e980230a8a0b845d088491312247449f86610a3a172c0ad80a305fa11ac177834107d500ae011800f000200ac5e9829f17ae0b8446d884917421f042048bdf136a1b4c13e87a5120e0144000884904fa2e84369800f136a008c0158bd3053e2f5c30082e111b61f042ea840917be10d40318a8d17b2024c270831908ca225419480a9072a0b3437f816d014e041405284e7023a08ec118869100d602c42e285b508f60c8c346853b0a8224dc21840a795162a245eb81e711ce19140d780610fe2200c35885db0cf20584392406397ae10d4000884904fa241c5d086d30f4a003c4da802b17a6180417088db0f821754204802317be24742b4893f16aa2d3c5ec8093112a0ca41ca84e7014a0414031851d116a0cec38e81e114ba28ec3f587af0ed901464e18bd901962a34545899d0d82029c54687c117ae14c41698051089a292c03c40a7812a239c0bb8105014a043402580a6819700043e0800f174221245ef8bd7123a2d545a7851f0d820f5c58d8af1132e120c02885210a39029e4a4815081432f5c2a2868103a2276c441847a812b27345768b1b17d501e645d871c80c71f044cb86390ffa1ebc473402b9742236c29186cf0fc605e2011c00108122f3200fc68310dd00065cf800080271f6407a400197b22f44015902f001e008c79f8bd706ea004c3d18d9d179a3ee44d18ea117aa2f7c6c381eb16b601341828bd31cea00044d183050cd6230400f885110da1e840a989e50c7900067fe804f10b621b4085846b0d9213345308a5d064a1294000894f0d7e173c7958b6d13ca1cbc72e82ff077e18ec0318bcd17a60a7c283809d00fa009c0ae847b05e6131c1d683bd01f1018e0298bcf1c1e10ac0c68afb025e213c213834f0e463ccc53685470ff60f4c4c581a50c323e141454053805e082a027c9a3060a2d6c4b1896511ce133449281050592279c379402b801e008c00987a3179a2f54174807917a60a7c35f8bd105d201e45e98bdf0aaa2f5c18d800f0f462f344d18b5b0b32173c42d846b0d9200ac2838205090621ea011c02317a101365ad88410399008e5ec8013001e22fc0118bdf17aa2f4c026829f08ca037c5eb8319179e2d6c4d1843505c20ca4050804f09c2014c0bb8851020a1bcc05284e680a7290400789a3060a239c0298a8900c6079a029c18d148223a400788bf17a62d6c34789a317be2f5c4a785cf094a244435f8b7316da11b457d8507068622d41be8707064e113c0294063899a03f2029c34d014d013e4d1830507f2072a026c013001e268c1828bcd07f2072a011cbd717be003c5ea804d0046004c45f8bd301250136009800f13460c145e683f9039500ce5e788e90421008e5ec800f0026268c01b8bd317aa008c5e68b5b17be29f435f85cf17ae2f7c270805317a9008e520800f0d8e1f9400fca7d0c11004e011800f002626d47dc8f7b1d422f5c6c381eb17b23cfc1ba80951ffa2f44071902f003e2f3c707818f0dce188c79583bf0c76103c2b7804f179e15bc79f8bd717b20dd46c381eb1c1e063c37386231e560efc31d840f05c2003c0318a5d14c22f3c3d588e9136a2ddc4208185117a01343488b55169e19141eb803280c7213c536897b04ba0a2c7c187230656094c37e8e22809f21b44b2804d109e29b44bd825d05163e0c391832b04a61bf4711404d90ea129a00fc0e3205e008c5ea80d5053e02545eb801317b20b845ef8f7b1d42151401780f10232259c4b289631412042400f81e702ee0bec105401f97a224945eb8545001e2f641708a091e7e0dd46c381eb17be397417f8f2b077e18ec20780cb1ffa0f544da8fb9201e253c4c4891d0b96198428e814102c2007c492898917b226d45eb86c708520fe441c8879035a1ca42dd815d02e2013403183c0803f367408f816117ae15141708a090f5606ec00f866f02ba20e404b86c9099a04742dd8171009d047e7088291031e3ccc3878f4714da25ec01f41198026008c5ef80d5001e2f645eb8bd5005e151414f82e1136a21b42358a630212187c02a8681062e1b2408c820a8213004c0078023012a03545ea8bd917ae00bc5ef8bd101e215144da8101853e27a44a78a8d075e172405182ef12920d0449d40f1801e2f5c5ec8bdf0a8a2f4417089b516ee21040c288750d22230c5468a891516256426687950d0211341a0812281c72f6400d802281ab02545e88ffd17ae003c0098bd906ea3cfc1708023136a3ee47bd8ea11b0e07ac5e68d9b0f761b1c53186df08520fe40878f2b138623ec41c8a4b094e079c427811112ce39d44a78a6d0c762dcc5b6897b081e097406a801b17b10356817828b1f061c8c06a8bd713fa39744fc83810e1103565e78e0f088a127a04acbd114fa003c00989b5129e) (q (ReplayFast.packedGroup 6 0x26ec3f0404f81d2220201ac96717b20b1c5ef88e7061205c4272823105ca2034276847b13a2128c02a803508ba040c03d80af0d7900ce5ef802317ae00042bb8bd90b1a002c5e88bcf11d20b8404a85f30b1e17d401989b510ea00fc3d5804f15122a2c3c981e7099a239c3d486450f2a11ac030868d089a081c03283cb036a11ec388813b07a2237a027c00b179e000422087ab012a17cc5e8803310ea26d4420802311d22f5c17085e70bba2f642c685f517be20b43cd8b55169e239c43684a514ba298440c846d0d822574329800702c213ac35e879d08860792019cbd110822f7c01183d517ae00042bb8bd90b0216341788ffd1b0e07ac0058e0f031e1b9c5e780950be63ee41ba8f3f088240bc2c785f5201e1d9416e883508161b9423582fd0cfe0fcc177856f1d42388c18f84a312c2015453681ed04a6259c052836113c228e4082891106060c9410c80930e463dec26880c480472f440058bcf11d2000422085f514fa2d640198b010eee1eac10d84a513ea258c3f78925003e1bb2005c001012a179c2ee8bdf17ae2f641cb85910b0216342c785770bea00bc02189b5009e247c02f802317be00042c785810b222f5c5ec8397012a00bc027805f001600042208591012a2f445ac804f0b1e17d447480630eee214400f400b97ae2f7c0008581009e2f4c2c68bd90b22247c2fa80950be62f442ee85e70b1e010c4da8a7d00162d645a4805112ce014a011c45b05c2151434086c70045017e5e9829f00b205b4448878e80a72f6423580a30d72128a028c9e910d9002e5eb8bd906ea3cfc000844117a22f7c2c880950bba179c2f9804f005e017c711800b1b0e07ac0f986e714fa3cac042863b0b1e2f4c72e8e1100f225ec26882531cea399c73e8581008626d47dc902f0bea403c424884d10a23a844738051017a12944368f7b0c0a1c8c57e8af714c603241d08f831b3a061c0db8a7b11920e9c16189f303ee107402981fd057d013e5eb8bdf0002163c2c08591012a17742f3804317b200bc5e883970b1a15dc05f82e10a8a125444881510122116c02789671411013e0008441012a17cc5e88bd717be163c2c085910bba179c02188750bea2f644da80bf05c215142bb858d072e1254448802f02a2024422d86810da2079c2e8840b10da029c58d8ae913061f1c221804f0d79029e5eb8bdf0002163c2c08591012a17742f3804314c229745e885f5108221d45ec89b5017e0b842a285770b1a0e5c24a8891005e0544048845b0d021b440f3882d16aa25740b0853d0a3e1b5c00388e50bca0d6c0da844305d9010e5ec802f072e1d94262883508d60bf425b815107e60fb41f88157058e05741018055008601ec1b081370ab502865a58b6d1691027e58e8402812b0d1c5e8409390661c8a042c3bf0c6e3a8420586f481071dac4f7407d85c216942a28495005e0b2a031cb010f5601f44b284910f7e2f7c5eb8bd9005e00044e880d712ce2f4c031808317ae00bc5e9829f0f562f7c0008397160223a40428bd706e6015402181ab036612dc03d861f01f204ec4b381b5111a1b44478408580fa259c4b288e713a2187c24880d705ca07040b887af0501020e048820480fb23a452d888d0da219143d487f70d6501e66c381eb031e1b9c3878e67000229b4750840b00be0e341ac406d97be16fc23582fd01460fac4b983ed07e205a411e823f0156156c26f406397be16fc03e888f123d014e2df846b05fa028c34d897280a317cc47385f5133e22643d081531262273c2ce404f850a29ba01fcb5b064a226a018cbdf17b20bf4235856108ae00b426e8c5114160154187402d97be13743cb402397a6084c14f85bf0ba214f452b805309da224404e8507023a22bc0ae813901620d6a000c00117a1003e3e086f113bd00165a789e30a3900060288bd300462e7c00088db1092003c5ef8bd70c0210243e08bcd04ea0b8401889b50da618844dc8bd9133a270c1d4826d120e23dc0358083179e1b040368a8d151600b45eb8001001e00c45ec83751e7e3cac6c381eb010610ac373862300a2213c31b863b17be21240118b9f0c0210245e68d9d11b61f044dc8907136a267436989c311ee01b4031897b09a22a2c5e786c10452192c217862104da2f4c1d48fb907aa09d47fe900f0a2203ac29d902f012a013c4738f7b0d6a00fc0528f47023a08ec79980b1000a388c37582af08e2117439c402d805a1b4c4da89c317b21f0457082d3139a113403c402d812a239c34186b513b6029423d811d12ce00b2036cbcf0d82003c00087c1173e21245ef8bd7123a2d5428f83d7163607644cb806c81072f7c02880010812008c42488db0f8209d4007803117b22f345e986d307521884136806b137223dc48389b513862f5c30082e1173e151452b868101062a34545808501262f5c042854517b21b4c4da82e11742236c424844d08261e541ee88e70d06074416f81348127116c23d815d058e276c17983150e5206d41d5830d062e03e2041cbcd17b200bc300854504da26d417087c117a62e7c424891d131224fc46b851f0cc2141c58d845b0a06057416381e30f660bcc4b384d904b501ae5e68bd3012e0474035823a806300c45ec40639b0e07ac215884f1c1e39d45e98e5d044100c6028803100022f4c2048107151a075a002cbcf0ade383c0024031801e) (ReplayFast.packedGroup 6 0xda2048cbdf05fa117c19a85bf073a1d8c1cb844907ce1a7c1f884b70942196413f855a810b2f7c0058bcd0002001c5e982970e4d00165e8800b179a2f7c0008007000a10245e98bd50725018646483a71326015e38d902300a900160038bd300022f440058bcd03e2084c3eb8a630d8e2f7c2df8bd707f21e4c30986df173e26d443c8a4b1476198c5ec88fb072e259c002884d0f7a26d45cf8bcd00120fe4363860d1272199c050817106921d4447288ff07fe15c411a87ed01cd001624282e10b4a00142a280b5073202e2002cbd1109a1ef40058bcd001200045ef8bd7179e23a4184876b01c2257445a833b0b5e00144968afb1045015632a80910155013e20e804e800f00045ef8bd7000e11042de832117a20d1c271821d00262f62003c0550152029c5cf800b179a1b1c0008bdf17ae16f41c58bd9072e02145ef800100162f343638bd905fa242c1c585bd01522e7c5eb8a7d00ae299452f87cf0ed202941f883ed07ea2f444208b59078a143c0bd85d3094a2bf45808af7179e1b5c224800707ca01842c187470e8a1d442b28183155e027a042cbd10b4a0b8424284050cda0f140ba831d04aa079c42d84a508da257405c81610cc61bbc4de8313035a073a02bc0a70016015c5e840658f4e3a8202bcbcd12162e7c36383c50a1e174c0588a2880ab00042c0858d0aee163c02a8057017e2f4202bc0a7173e002c5e686c711f6259c5ec86130cc6298c36f87a300022f5c5e8801f05c21c6442f83c501721fd4163887908da2f3c34a876b0f6223a427c40558002163c2bb858d0b02029c5cf800b179a3ee46c381eb0f76366c08786e70c46403c5ef8bd71f1e107405b8ffd17a20f542ac840b1d422f6479f837505fa007c042840110c61da41f1820102ba015c711829d007e29b415b89e100aa0f1436389eb064a0ec43cd8983179d01567bd87ad1116193c795897b04ba13ec464899300f60154131806520461c6c4438f97142a02f4390408597ae00042c085770b1a02dc0058bcd014e1b1c5ec801f17be0bf41ba8f3f17a2102c750855907aa3ff420e8f8f0b1e3ee46c381eb0f76366c08786e70c46403c4e28f7b1e56021431d87ad1116193c062809b060e0b1c71181a3053a245c01f8a6d017a02ba062c0a717a2102c750855917be0f547fe8d8703d6002c5e687bb1b36043c373900f1ce6153453680af12d6397435b40578abe015a05ec96b1cba1e62057c41d1f1e2e7c3638fb9138a3dec7958167015d02de00080a90bba163c2c68581014e2e7c0058bcd17be29f45ec82fd12162f444208b59078a143c2e984a515fa2bdc05b840114ca297c3e787690dae0fc41f68007093a08bc1bb40b7973e2f3436380b11131001e5cf8a7d094a2bdc57e85610ab6296c00387c50706201a058ca2d137a0c4c0d6856a815f1c8427d8a1511923e5c4c9888700f61c6c02a902300ca098a055c06500aa098a054c00b179a135c5e840a797ae2f6400080a917be029a054c00b179a135c5e840a7872e17cc34e80e506c9027e35d81730f0e227a02bc05707c9025e27d88c8812b0bd45ef40938496132c1fe4091a0521dd203dd0270ee901e6801901280d73cd43fd4065a05e287a031d02f0bbd015681782c480a7134431f40518bde18fa027c5ef0c8100fe51c853e806b293c7c2403396b622b2014c46717bd007e1788bde803b179c00f4019803a0064014402f973a027a004ca69001100364288104801700045ef800d17a6002c246872680472f3c3d587a90c8a200c3f885db02c21052006c00b00022f7c5eb8bd9072e0e240068497063615540178bd700022f640068023017e2f42017c5a501ea14c400981df0992194c1cc80d708ea134c04889fa80472f7c2aa831b092e16f41c5846b05fa00b2006c00117ae2f640058389055a3ee45ef83971b0e07ac8178b9f17a215642058ea1004626d443a80bf007e169479f8ffd1ef60b841ea8485001a009c5e78e0f085615bc3738623005e388c1298a390a7e29b415b89e1081e39741e6896b0b9a1c8c7c180ef14f6262c1438e73091a166a017cbd70dca2f7a013c02f0a8a12540a8400d97be2f5c000800b17b20e241cb800d06c9008e5e8884117ae00040058bd9173e0e245ef83970b7a0e2c23582fd12c20294082801f00460e2c2de8b9f14fa174c2528b01179e0b9c224804280471694242872706ca0bc412a82e702ea0c7402d831f179e079c488836a803f0aa4079400b80022f7c5eb85f50aee163c2c685810b222f641cb80950be617742f38bd100162f3c17088e900460bc40198bd305ba0a7c3d5801f17a60a7c16e8bd700be025c06d823b00d61f5c422401f806a2a2c5958b3b01b2009c4738683020a007c02880a502c208ec08e84c30fba02c4402402795162a2426680d90f562f4c14f88e917ae11ac3ca8207036a014401388e90f521914030868d0e22087c276811a806b002c5e7800117b2025401987ab17be17cc5e985a3053e0b745eb85770b02163401182f117a20b842f385dd072e16442c785f5058e014c4b3896512c6249401a81770d9a0fe408280a508fa08ec4488151023a016c0588311080211744e28839009e0f2a029cbd917ae00042bb85810b1a2f7c01182f1058e002c5e785f508d62444410805505fa0d82013c1e7020a007c0528161004e1f72028c26f1062)))) (q (q (ReplayFast.packedGroup 6 0x25ec04c80530e42222c3718090811f26a45cf8305014e2f3a041cbcf13522e7c1828609014d001e5ec88a70022388c5eb80231cba3dec01a8bd906ea3a840a28bcf1c1e15bc0418bdf07aa3cac53e8ffd201e09440de86a10e1e29b420e8f8f173e3ee43f487ad1116001c46484fb04ba3cfc4bd40839d4200447118bd7004639741288e0f037a2f3c2b786a10e1e29b420e8f7b006a2f641ba8f8f028a3ee479f89e11e5625ec3d6825d09f623242b18079973e01e44b18965124a2f7c80783d505fa001c7fe8b590436271c4a18929012901e63d5883d1ffa00de5ef900f07aa001a01acbd717b20c6c03c8bd705c2112c2988bd9006a020c570801b17a600dc5ef408380222f645eb853108960b8401a831b173e020c00d8bd881072f4c420890b17be120c17e803715162b540f383130fbe1c1420081b5045a1cc41b38713126501e65e7881c806f1e6c420844b105224d42238731011e0c2a01ac767117500be5cf8325148210fa011cbd9114e004401189b517a621043aa8b9f03aa00bc6ce804d1ef600dc7fe85591ce62f7c1ea8bd717b20dd48078ea1028a3ee47118bcf1c1e15bc0de86a10f9619fc5368035179e1eac5458a8917ae14c4564851d02c2145a01ac07b12d6178403c8f3f00d6286401a402f97a621043c9890b091e21a41b1402397b2229c5ef83d517ae0b845ec8375136a2e7c75081451f7200445e787ab0172008c0088bd7028a3a845ec837517be0f5405c80c504122104426885111ce00bc54681e702ea0322017c9b5173e05bc4f4886c8047267479f863b00462f3c06c80090dbe26d44ce8bcf0f562e7c48e8b550c2623a436387031476020c06840239b3a02f45468a8915160354017875516ee16ac5aa88e910ea133446184a70f2a28a40a480230c8a1bec40c88a10e390356750801117ae2f641ba8145018a032c5ef403584ba00d2065c10d00761bfc064c29f010e0434051877902a103165e787ab01763ff47118e0f037a15bc35087cb201e2e7c7dc8bcd1b3609cc01f8a6d018a2f3436f8b9f109a02ba062cf3f13c202f43c982151e563dec4bd825d006a1c8472e8050817b2f3c2b78e231c1e06f435087cb04e600fc53687ab01763ff48078b9f030a27c479580991ef625ec39085cd006902ee5cf81468173006c5ec406797be1e2c03340b788f61ba2056c31d015902d618683550c5100165e680a3053e16fc10984c505fa00ec235867507c21f342cb86e902da0012059c4510a82177409e40b1853e030c060839717b102be4358bcd14c61b1c21488790df6053a055c33910e502062d288110d8a225a015c7ef103d00565e78545008a0a240e285a505c2112c1c580150dc212dc18686a5010200aa054c81b0875029e36384d50325016e5ec83a517a6170410980c7053e1a6c05382d1061a016c093846e814f09dc03a82308143274c06040999cea2f4c7118bcf1c1e01ec139826a812f031c14f82f70181024e094804106e606e2027c5c9011500d60278a150069022e43d8820806b06dc01a406d979a0e2c235808b00d9024604b8006810b2f7c241846b05fa15543be809912c101ee1258e23179e383c2b78273141901e67118e0f04e62f3c2b78bd30ab239cc4c58e5d145d00de4da803680c7112c04783f30e6226b45a140578dfe058a02ac0930f9501463cc889280973e3c20e8bd906ea014a021c61d036e0b0201dc29f009500762de8bd908920e2c173801d008500d644588c9000d00b623f80b28017124c1d18232800f264c316806300f600ea002c0bb047900060058bcd000210245e84001800a2f7c000800717a62f5410985bf09c500165e88bd7005a1f045ea87ab179e00042248005083a0e2c0038d8700162f343dd8d9b021e07ac75081110dce1bd45368e110f7a3e3c5ef8bd30b7e39d419785e10d8e2e7c02b8fb91e562f6479f85150e420dd417e809b00a21b8c1f384fb11920b0c0388079010a163406e8e2303b629ec01a8f9700aa27ac4e2819b001902165ef8001000e2f4c01687c117aa084c39340718aba028202bcbd50be602445ec402d97a2361c0f5800b179a1eec6cd810f0dce001c37a862300ae2f3c2b78e0f05361cdc15b800500e21784474841d00020e2c042837f0be61b1c7dc85f51f1e2f7c5e985bf1cea2f5c2c686a91e563a845ec8f3f12f61c841ba82fd01ba014c3718e2309f6076c4648a7b058600d47cb805514821abc38688670f6a24dc38b84010ed200b400683b10ac20c94239881e80e30a6c087832b049a3a8412f8e2280af2f44002841d010a00042c6858f0bea3e3c5ef800717a616fc6c381eb00162f343dd8d9b021e1b9c37a8e75201e2f5c26784090be6179c2ee8ea11f7229b408886c717b23cfc4f0837505fa037404d83e71c460a7402b8001010a163c0058bcd000a17d426785f317b2001c5e98bdf05fa1b1c2c685bf17ae26a45ad886714821ed442d83910f9e1da4016896512c602941db8925001a159c03840579ef61eb403c832b1e56173439084fb142a23247cb82c3110e01544f98a7b03b6384402b82e117be2f6417e8a7d160220f410d892712ce126403f802d02e20b1c200830913fa255441c40579ffa0f5402b40798322080412c82da80ab403c7bd85cd09f6232420e888713e62f7c25780790f020152050c2a10b71027e5ec855106e2) (q (ReplayFast.packedGroup 6 0x2f5c0058015018e2f7c00380bf17a602c2009c013090a031c109829f03f2163c2bb82cf01821ccc04e845b08d62752009cbd3002600bc3074013872e1694013400b800a11b400a8bd917be001c5cf8bd7179e12140068b5b0016259c4b2896304aa2b1401289250c1e250c5e9891f053e00c42f482c70035002e0028bcf17ae001c5ef8bd9002a00342368b9f002600145e78bd7000e2f7c5ec8015001a12140638b9f14c61b7c3ef8793115624445e982130b7e0a7c43d82fd08d6002c3618019063a2f7c242846b0146235436180ad13aa11ec16887328033120447e806702a1004e01c8bdf090a16fc43d85e9058e004c00c8025003500e65e9802f0c1d00c64b3821511ce0c040b88059022608c200dc80b0d2900662f4829f17be1214063842506ae02742cb80b70619004e2f48bdf0b7e1214063808b08d615d2006cb0100950016003801517be006c5eb801d002a2f6400d846b000e2f7c17e85bd098a00145e98bd7003225944b1892512ce00345ad8013173e2f3c15a8687006212142d282e10716007c3e1895a80631eac5ef85bd018e29f410d828f0ede120433a80310932108403a82d0803700145e9801912ca00345cf88751155001600c896312ca003400a8bd917be001c5eb8005002a031c003801b17ae2f7c0584005898a25d400282fd08d6028c04b858f00b601ac5e7401b802a0a7c0038bdf0b7e00644b28967001a2f640098b9f17ae2f3c3d58485003621ec01e87ab17be16fc4b28963124a09544b38b9f042a01ac3c988e70ede0c044bf8038807b17a401c82c7124e1f2434a81e7008205dc23d86e902a100e65ef85bf090a21ec42e808a803300340098b9f005e1292006c01517ae2f645ef800700722f4c00c896712ca258c0068bd3103a2f3c43a82b4801b00742de82fd08d62f3c4b082b5014a003200ccbd7000e2f645ef8397002a031c0098b9f094a2a3453e85a5004e2f3c3d583d90ac200f42d28a8b15122a345cf80cd00fe0b8423588d50716165438c809307a2006201ec7650b7a0bf4235838b00fe01a418f899a804f0b84013807d0dc100e65eb8007002a0a7c0638bd917be0e5c06180c105c212142df887b0b4a0b7401c89670f86165201cc00717be12142df8bd910f62f3c3d58015018e004c5cf8bd7094a0f645448a8b0ac203342f488210aea02d43e140238e76089200acbcd17b22f7c0038bd7002212140118bcf038a0a240228545002a00e45ec802317ae001c5e68015007a008c5e68bd7000e2f6400a8b9f0f4500f6023896717ae07140038bd9001611e45ef82fd13522f3c2a28045090a02cc0098b9f05c20e4401e8345066a027c2d980a0808f26a452086ee80732f4c420890b0af216f400582fd08f201444b3896512c60954473802503ce06b4490878900720584099812105a2070c0448505086620542b08499008e099a028c015135229043774023979a014c030896512c601ac5e98bd7000e2f643d5802300a62f34030896712ca258c12a806300a101ae2bc82b480a3112c0284063924a2f645ef82fd000e16f43d5848517ae02cc0098b9f14fa2c043bb821b124e126422b807f0b6622a40b884e9096612ec376852f019e15e416380a517a601c44e989f70d7901865e6805313522904377405197be12142de887b0b4a0b841c5808701360b1c05581a308da01443e1405397be001c2de87ab090a2f640098b9f17ae112c2d282e10716014c4b382a50f86165400f807f14fa1dba029c02317ae112c003838b0e3e397420e85a51ef62f645ef85bd1f1e00443d583d5090a0dd4009900f173e3a840a28fb9038e3ff400f87e70f5a222c03087ab00a5018679f8e231b360154125870f14da15bc5cf8bd31ce6156435b896b0b9a3cac45384fb0e42383c50a827306620182029c2e10b4a2f7c24285bd003e16541c586e108961f0c02580518a3202b2011cbcd00462e7c3d1402380462f5c5ec87ab179a004c36f8a6317be001c22585a505c2012c07d89670f8616545ef84850b7a007a025c2e10b4a112c242846d06721edc2ca4023979a1b7c5eb8013136a1eac0038bdf090a02cc5ec8b9f14fa2d6458080bf107a249c5e9896712c609542df89250ebe008c30680ae80472f4c5ef8171133213ac27484b3097614bc1b9836f13a614aa009cbdf17b215545eb831b000e125c2f8853101ea06a40d3801b0026132423c897700fe11a41688089096a0b1c297401b87460b542c5400797b2229c028801b1d4200440038d9d17ae2f645e680231f7205141258375179e388c707827300aa15bc01f8a6d00a629f47fe8bdf173e0b745e98e730ab201ec4b585e11e7e0864025888b006e232427d86e30e423caa029cbdf13522d6c5cf864d17a60b72028c01b1d42004471180071b3a383c139824b00aa2f3c2b7803f14da2f5c5ec8375179a008c7c781451f723dec20e8e5d00a217843d6856f173e2f7c16e8bd31ce61564517898b00d6097427d88c90ac600d601b807914fa3ff200dcbd717b2001c0118bcd063614c417080ff173e2f7c00d8085090615545e985cb10822514031847b06660cdc16d807702b9001e0118ea117ae05140088bd9006a001c4538e231c1e06f45e7856f0d4226a47958b9f060a0dd47c78fb9083a020c53e8bdf201e3ff41ea8f3f0c76023c473857917a6074c16e8a6d1b36) (ReplayFast.packedGroup 5 0x2f345ef8b9f17a6002401480cb151a1422004cbcd05f217a4194846517ae0c6421e872902aa002c1d981510d32015a003c005003617cc5e787ab0bee02ea001c00317b2229a001cbcf0006175c750400380222f3c002801b0be61eac00a8009003a045c095865d1036000c48580a9102a2c6c3c486a31082298c4da81850eb626745448b5500460172001c015003a04ac5ec800f00061074003401597b210747c78f7b1e56001400d85f317ae05140088e23179e383c0de89050f9639743878a6d0fd21eb41c382e1087a02343d58bdf0bee2e7c18c83750f8611ec16d83b3002a2f4c73985590d6e25ac11b84fb004a053450a8f3f0e4100961618034802b2f7c17e80870b9221ec00a898f0d3100760028bd7179e1eac21e802517b20c6400e84730092228a012c005003617cc5eb82e117be2e7c5ec802510822ddc35183b5136a22f44a78691000a006c5458a89151a21045eb8319087a1f0c2118761006624344ab84ff08f601bc16d84c302b210e2012cbd7000a2f6418c82e1087a1f0c2178bd3048a001e5e7800500362f5c18c82e10f5610f42fb8b9f0846001c4b28963124a264406c83f911d20f0c47380f706121dac239802b0b61001e002801b0be62f3c2118bd3000e366c17c8bdf06521eac2fb8b9f01b212940b7846d0b96055434c86ff00be0032003cf2b000a006c2f98bd7028a00445e78e0f037a241471181d314da1fa473a83750f5615bc7bd85f704e6026411b821701763ff47bd8f2b173e3cfc72e8721145e28544c581b714f60ac4003803680430fe40e5401d979e1dc440b87ab03b1006e5ec800501a62f5c34e401997a60bf40108bcc802b21ec1938a8d0edd003e0958115000a2f5c18c843d004a0db42368695009216da006c87b17ae0c6400b808b0766158453b8024801705545eb843d01a62f3414f82f90c22054403988610e49001e7bd8a15008500165ec88a7000a102c0028bcf17ae001c2eb8bcd17b22f4c109829f018e02cc036400797ae00145d28849179e175c5e68bd317b217a45ef85a3000e0b744ce800b151a24fc48e8b7316aa1b4c4e1800f0f4a0fea005c005179e175c5e68bd717b22f7c5e980ca800f2f7c2aa831b090614c417080ff009d00165eb844b002a001c5ef800b000a2f5c00e4005802a2f64005846b000e2f7c262800508da2f3c580800d12ce0e2c3018080801b00145e78bd7000e2f6400a846d00162f7c006802f179e2f7c242846b173e244403f82e1067212e2009cabd15162a243d5890b0af201ac33e865f0fa6203a005c00508da2f5c00580450026259c19d82e080272f5c005801517b22f7c0038b9f0026))) (q (ReplayFast.packedGroup 3 0xc1405280cf11ce00345468911064e1e5a003c003000a2f5c21e8bdf003617cc5cf80d3009a2f4c5ec83190b920e6c0038bcd10ee17a401d829f01461bfc4a4869b02a20b1c1cf80ed0d29001e002801b173e000c2f989a3060a0082001cbd9114e2f640088e230006367402a824b179a3dec002801b0be62f5c0a28f2b17be17dc5cf8bcf1c1e15bc139803f00162f5c0028bd9063210f400d85f305c21f0c5cf89b5000e00244208b77129e1a4454685290a4a0f3c00f400b9f1e006416e841d0ab239cc03d859f1cba1fa451787ad04ae08dc27d8025029a00b4032898a80132f5c0028bd9179e0b8400380030f56) (q (ReplayFast.packedGroup 2 0x1d8c54688cb0776007a006c011179e000c0038bd9000a006c2f980091082002c2e5801717be17dc5cf88410f56108c4d4857913e220fc18288e7151a004c23d81648017001400d85f3173e233a004cbd7000a2f7c0038bd30b922f6400c845f05fa0c645e787ab0006006c2f985f7173e108c4d4841b107e) (ReplayFast.packedGroup 1 0xbd1068e00040018bd9114d000e002801b0be62f5c004800d179a000c0038bd91082002c2e58b9f041e005c5ef842313e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400800500000008000200000000000002000a000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400800500000008000200000000000002000a000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400800500000008000200000000000002000a000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 85, 87, 101, 157, 175, 204, 206, 219, 230, 235, 243] 0x808400800500000008000200000000000002000a000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
