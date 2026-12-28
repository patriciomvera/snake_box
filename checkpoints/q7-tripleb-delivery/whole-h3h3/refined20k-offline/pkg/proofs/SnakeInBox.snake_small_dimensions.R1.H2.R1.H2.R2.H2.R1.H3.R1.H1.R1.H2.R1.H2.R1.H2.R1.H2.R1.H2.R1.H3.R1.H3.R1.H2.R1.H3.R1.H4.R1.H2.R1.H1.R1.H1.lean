import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15587a)) (leaf 0x16a2cc52895)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1111d9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1161bf)) (.fork (leaf 0x1ca19431825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b6354698c3)) (.fork (leaf 0x106a0b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x4f01e)) (.fork (leaf 0x1622b44682d) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1161a7) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x105169) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1b235c63857)) (.fork (leaf 0x19623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2bb)) (leaf 0x1822e45a839)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de344678cb)) (.fork (leaf 0x1021c434851) (leaf 0x12689c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3646a855)) (.fork (leaf 0x20220430841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12620c09803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c64851)) (.fork (leaf 0xea1942a835) (leaf 0x129822))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762b45582b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4e899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1578fe)) (leaf 0x17a2d452835)) (.fork (leaf 0x1b21642b855) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f636c698cb)) (.fork (leaf 0x11518f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc71873)) (.fork (leaf 0x15629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x79072)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2744688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1161a5) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219c32829) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13e2744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023c470881)) (.fork (leaf 0x17a2b45582d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1da1b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x20230440841)) (.fork (leaf 0x1141b3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1568fc)) (leaf 0x1ea2d459835)) (.fork (leaf 0xc21642b855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63746d89b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045c8a1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0x104a07) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x6a054)) (.fork (leaf 0x1da2f45682d) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1021842e859) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22a453889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1ac3184b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2844f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2444688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622bc54831) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x14624c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c31823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc39857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023f470881)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e3346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23646b899)) (.fork (leaf 0x11218d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b3)) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21642b849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c43786d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x109147) (leaf 0x1e634c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043f879) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x10d197) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456831) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xf21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219431825) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x85)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1181cb)) (.fork (leaf 0x1da1b42682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x1c22844f821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xde19c27847)) (.fork (leaf 0x1722d459835) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1857032aa)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x107145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1d432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45288d) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842f85d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee3646b857)) (.fork (leaf 0x19623c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c4578a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bf)) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a81d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a228448889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6584f)) (.fork (leaf 0xee1d439863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35462895)) (.fork (leaf 0x14622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x18620c21803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639471863)) (.fork (leaf 0x1422644a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234467851)) (.fork (leaf 0x1ea1d432835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b859)) (.fork (leaf 0x10e18d) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18c7112ae)) (leaf 0x17a2d44a835)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c6589b)) (.fork (leaf 0x12223c46889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3346288d)) (.fork (leaf 0x10616f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1662ac51883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c631461883)) (.fork (leaf 0xde1a433827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc5388f) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x202384688a1)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1d232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61cc35863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x20238460881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xda1942682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1722d4598a5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x188f0a2ac)) (leaf 0x1722d44a835)) (.fork (leaf 0xf21642b855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x10d18f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63dc79873)) (.fork (leaf 0x15629451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x72064)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x116a2b)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1151c7)) (.fork (leaf 0xde1ac2582b) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822c457831) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1101b9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625449883) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca31461845)) (.fork (leaf 0xf21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18628c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea394718a5)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023e470881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0x123896))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c4c859)) (.fork (leaf 0x11718d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b7)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x106131) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224446889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c437831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2744d81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0x2022043e841) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744680d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be3646b857)) (.fork (leaf 0x13623445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1541a815)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x87)) (.fork (leaf 0x17a2c45682d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2d459895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x184f022aa)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x118a2f)) (.fork (leaf 0x1ca1d436865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x5702e)) (.fork (leaf 0x1da2c45682d) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f62ec598ab)) (.fork (leaf 0x10aa13) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1b435863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea15429845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bd)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21742a84d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16228448889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744681d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b23544a855)) (.fork (leaf 0x12622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1161ed)) (.fork (leaf 0x14227c4e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23646b899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18bf102ae)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xc21642b849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6989b)) (.fork (leaf 0x11718f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a23344684d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16629c51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c718a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3785f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2c4578a7) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1b232463889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19a2b44688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c457831) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e32c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2744d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c460881)) (.fork (leaf 0x1da2b45588d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2444788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xba15426845)) (.fork (leaf 0x1161b3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1887092ac)) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c2a849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12589a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63dc798d3)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x202304588a1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635469893)) (.fork (leaf 0x1021f43a83d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x6d05a)) (.fork (leaf 0x1da2b44682d) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842e851) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1101df)) (.fork (leaf 0x115195) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a452889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xde1ac3182b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee35c69897)) (.fork (leaf 0x15a2444688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822c457891) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x12e25449883) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1e61d439853) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3544a855)) (.fork (leaf 0x18624c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1c61ac33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da394718c5)) (.fork (leaf 0x1722844c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023f460881)) (.fork (leaf 0x10f1ab) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x123816))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b859)) (.fork (leaf 0x11518d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b5)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c437851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1422744d895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043f871) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce394718c3)) (.fork (leaf 0x110197) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d432855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3945686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xea1941a825)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xbe15c2781f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be33c6388f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x11e23445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca1a432863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7)) (.fork (leaf 0x1622b45282d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1181ef)) (.fork (leaf 0x1822844e899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646a859)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15687c)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844e821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635469853)) (.fork (leaf 0x1021e43a839) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x6704e)) (.fork (leaf 0x15a2944682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2744a815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x112a23)) (.fork (leaf 0x1722a453889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x63e)) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742681d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba35462855)) (.fork (leaf 0x18622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12222408809)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234467851)) (.fork (leaf 0xf21dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c22844f89d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c64859)) (.fork (leaf 0x10f18d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(finish h)⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18ff1862e)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b21842c857) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3346284d)) (.fork (leaf 0x108a0f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2fc588af) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431823) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d432835) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a232462889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19226444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219431845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x5)) (.fork (leaf 0x1da2b45582d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10f1cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1822844f821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xbe15c27847)) (.fork (leaf 0x1722d459895) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15787e)) (leaf 0x17a2d452895)) (.fork (leaf 0xb215c2a819) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f637c6d89b)) (.fork (leaf 0x11018f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16629451883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x73066)) (.fork (leaf 0x1622bc558a7) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19231c62889)) (.fork (leaf 0xd618c2582b) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15a2744688b) (leaf 0x130830))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c457891) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xfa1742a81d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61dc39863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1131a5) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32849) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39857) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023e460881)) (.fork (leaf 0x1da2f4568ab) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1722d41c835)) (.fork (leaf 0x10f1b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b9)) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21642b819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16224446889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436831) (leaf 0x12681c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043c841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11620c05803)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce39471863)) (.fork (leaf 0x1422644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762b45588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10e1ed)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744680d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d459893) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1101a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b235c63897)) (.fork (leaf 0x15623445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1ca19431845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x4e01c)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3582f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19e2bc4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2d459835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e1a0c3cb89135e061c4d9437596fe10ac04180f286df0ee41db821a86d30e341c9821e86cb405c81342c185823a021a8c2c11cfd0d3e1608e7c869b0b0473d434b858239e213fc27f1b310cbe13f8d96865b09fc6ca432b84fe364a194c27f1b2105e60bc8d8a864f05e46c4432582f2361a191c1791b090c860bc8d82850f0a1c6b6431f850e35aa18ec2871ad10c6e1438d6686330a1c6b2431780163572189c2d31a090c3e1698d0286170b4c680430785a633fa181c2ab19c50b161628cd286030b1466842cb8596331216bc2cb19850a6665a82d70532329a17fc2d719450bee5be865685f32df430442f796f2178a179cb790bc10bc65bb830082f72dec0bd42ef94462e2a176c2ff116e2e32174c33309b50b9e5c187b7184a1ed2172cb830a06143c5c782e38e6a1ed2170cb870a060c441c042df8de21bcc5ce42dd91622ac447142db845e18f44c2863285ab3a4c74a82cd91920c4c5c342c19cea000473b41f783ee2e0a15ec08300f10aa666d8cdd0123191c0488b88850f35841228d6282f335fc6c0817782ee1ce40bc8b8e82ef05dc5c142839ade2f646b8427f9b1a092c6c742719a9a352c68f8bd11a41002e0058d471a69002e16d828305a6341c1678cf9059a33a41628cd9058209fc14382a9057a09c40059025204631a2005c00b18ed09c61388c84857b0af464742a985523272143c287195909fe13f8cbc85830b04665428385a60b3c15582c50596346c68e8d0b1a0a33d467b8ced19ca334c66282d505320a0c6528ca71942325407b8c9285ab32d465882d485b70b4c16782ab1a6234cc68f8d2105b2345c6828cf719c6336c5dd8cdc85b3348468f8d091796342a16bc2d7192208ac64942d78506325216ac6cb17010b4e67d824919f90b3e15582cd19cd0aae16782d305560a641418cb7197232c46528ca71942325407a8c9285a70b2c66342cf858a3352166c2cd05960b0466442cd858a335a165ccbf00063302162cccd045e333a160c27f055632ea13fc28704fe32aa143c2a9050e326a154c2bd0552323215ec2bd0582408c8108c668583002c63a42bd84e2320a155c27f053232a213fc28704fe3262143c2a9050e322a154c2a90556408480f8c648557002c63942a984e2320214cc27f0506325a13fc28704fe3222143c2870532407c80e8c628533002c638428784e231fa141c27f190e0a0c143901b2032317a143c00b18d90a0e1388c7a84ff09fc141901d20363182141c00b18dd09fe63e827196f631e2005cb7718d500260048c1b001509ae0048c19001509a60048c170015099e0048c15001509360048c0b0015001e0048bf1001500160028bad000d092e0028bab000d09260028ba9000d000e0028ba7000d00060008ba5000509160008ba3000508be0008ba1000508ae0008b9f000508a65be8b791731087e5bd8b77172d08765bc8b7d1729086e5bb8b7b172508660058b75001107c60058b73001107b60058b71001107ae0058b6f001107960058b6d001107860058b690011077e0058b67001107360058b650011072e5b1800a83932d2c00541c59692002a0e0cb03001506fe580800a833f2bfc005419b95fa002a0caca550015064e529800a83232944005418f949e002a0c6c8e1000d062e46f800683132374003418791b2001a0c2c8d7000d060e46a80068303234c003417d91a2001a0b6c8cf000d05a644c800282c3224400141559116002a0a9c8890015053e3a98006829b1d44003414b8e9e001a0a4c74d000d051e3a58006827f1d1c003413d8e8a001a09cc743000d04d6388800282671c3c00141318e1a000a097c70b000504b63378006825719b400341298cd6001a093c669000d049633380068247199400341218cc6001a08fc661000d047632f80068237197400341198c5e000a08bc62d0005045631580028227189c00341118c4a001a087c623000d043631080068217187c00341098c3a001a083c619000d041630b80068207185400341018b8a000a07fc5c3000503ee2e0800281f316fc00140f78b7a000a07ac5bb000503b600385b9000903ae00385b7000903a600385b50009039e00385b30009037600385b10009034600385af0009033e00185ad0001033600185ab0001031600185a90001030e00185a70001030600185a5000102fe00185a3000102ee2ca80088173164c00440b78b22002205ac58d001102ce29080088163147c00440af8a3a0022056c51b001102ae28c80088153113400440a588920022050c4470011027e222800881370cac0024099864a001204ac3230009024e18f800481130b9c000407f85be002203ec191000901de0c6800480eb062c002407383120012038c187000901be0c2800480db060c002406b829a0002034c1470001019e05d800480cb02dc0024063816a0012030c0b30009017e058800480b702b400240598152001202bc0770001014603a8000809f01cc000404d80e20002025c06f000901260368004808b019c002403b80c60012016c061000900ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1b4c5c0461d8db62e0230dc6d5170118664268b84863b1b5c5c0430b971a2b5c2aa852e85970c741858d551aae09c45c08d351a76349416586179a12342c30ac69517150c2e1858d3489633cac2588f2c86770cec19e821a8c232dfc42b864507e518366e787c31ba1171e11588e90bfe171a305cb830f760b8a304cb83078a04f43df82288c0f27c44fc8b9c8b7716ec659430b861634fa2d7c5af1fdd18162d78fec85530aa466f45ad8b5a33ba2f9c2090fa62e0a2f7c7af1705179677383951dd1178e79589df1e5902561aa809506ad17863e8821704521776002821e8b97396c1648e588b9338b47048e108b8b3b9c4ae8ee88a1f27cc5ce45078a1e2e1c5788507171d170e18884a88b830d745d883588b7f18145c045bd88d2131e28283e083fb07f45c143e189b22fec268439d93b6275c5ce438587c22e4218bc57d04a10c3e5c281a705420a5a164c2c910f62e02164c2c917090c0e5c282a709290b665c282a705210b4e2998b90859f069c24a405580aa18145c342ab82ca131a143c16505620742141c385170d09fe11585c682f326144c0821c81af3b9c1ce8ee880170a0c2de827f02f20b146be8287061e0c0c00582ab059e0b4c6ae8d5f05b20c5c6858d091a9a352c66d8cdd01ae1a6c5bf431799c633dc18b8d0b1a9a33b435e8b80862f34146798d031a3234b469a8d4286070c0c689831704e234a2187c31704e20c3c6968d450016357a2dec1ad1b4d0a0e6dc8db70b7a0a0c6d445bd858a35e4193832f063f06b46d242c5863e16f41858d45058a0c3c69745bd9ab60c2c69f8d3486170b146958d2905b20b2e14c8d0e858b0a641818d1485330c2c2de85bf058a0b2c2dd82988b7f0aa467045bd8b5a33c22ddc5bb170232bc3028cb08b772e1c2dd8b811962180c65745bb970632c402e8cae8b73399c0038e688b6f3a840028ea28b6b2e2c757833f1d6116ce5c08f59087a3d6a2d8cfbf09f23f022d7cfeb0aaa3fa2189d00704d64022004d00f00124042187c3031a320c4c2d682cf19e90c0e18785af05520c0a2d7c5ad19e50aa666d82a916fe023c66e41ad9b3606b46ce42d59d2a0b545c783151d2516b667580a719d916ae6a58d4d0e0a1bfc11445a99dc23bcc77a8ee71dd23b6c5ff8ed08b4f173c358430d8452092410f42eb861a0cec17545a5916626da2d1c7350f6504de09b821e8b3f257c2cf45a18c7e206a2cfc9630451167633985cf0b8d166e0bb80a704a116665c0856d0b2f19c4339821c82272e0c3d8813d022608a22cacb8d14fa311c53f4593935a2e2209ecb83098a04f43d84591875a0e8c10f452b8a56163604e821e8b173cac796848713f62e222c4c217039d0ba628182e88b0f14e45c8458597021a442c1c8730da5024e1fd8093080115ee0d384ef03a506a60d48761170915be4c38b8a8aab15545c8456d97021b5c2a085658dc608a22b1c4ef0346134a2b0c6b716fd157e5de82408abb097c0af82428ab705cc1284559818e032410d455788e611c410d455189c213b45cd433f91e60cfc5c34547971226cc62389b48a832e0436b811d0da514f61b483568a6f26bc5c445318a9a116429f452f94f22e32295c25104aa01c4294c261043d148e04680f28a431c043818b9c8a3f2acc5578aad156208a437d851d8dfa2e7228dcf9f156a3e8228cc3cb07fa14464fb89fd045113ce5c482290c6e0f2c4da44e3971630d450b44df93ee27cc4fe8229099f1f2c5ce44c7847a2ee412044c58f5a2e0a260c4d917fa134a25fc5770a7d12f631d86b0897723ac10e44b99fe215fc7f944b38e6e0872258c9ed13ce08a2257c3bf171619dc245438387062e1a256cdd51bd112ae70e82651c3d129e3ab840c894b2e143ac884c8943119428184d0826726dc5c44117822e04cc10e449f88b21092218c8c715de10c224bc4650a0a134224ac2911709124e5518c49154d1246390871888ff25ac23f42e58a1a0b92247c11b02461b62246cfd304ce3f52245c8e7142d121e79584111e5912067cf8fa115862b14114447f8dce295a23ec3b10a7111ee7828f1688f33d941268f6688bb3fd422e447788ca14ca23acc030a7511162228ffe88bb11147fe445b955e2ab45ce443d948e10f45c34457954a2e3a22ac6d918421b6a228cb870a060e12227c6710c65113639382288897154c29c44498fba1c62223c5530a7111167fc82691ff5110e2218b8088832e04300844088871b4c61786d488832e0443986750da507fe0ff8b82887f1eb461e87ae8877255c4ac8b9c886f0b345c744359182251a212c425172110c65c38949189a251a217cb7f10b6106a149c29317090f3e1e78b88884b153c29d428f851e2e121c3c387170d108629b8b9088372dfc51286830d610cc619a8331043510565c181750a0a07da1e3c339078d104e28285070f59103e5c282a3052910365c187370f59102e207840b043d07ee0fd8b828813252c624894e880f256c4aa822887e71ad45bf43e388ca0f862ba853287bf28cc51d8b9c87af2d5c1e843cb93b20f2a1e8ca1f14322e721e7c18713660f2e4ee822887931ae45bf43c7866e086a1e2cb830f6e30ec3d843c388ca2e3c22c8475171a2cdc1d443b78aee028c12843b397de206a1d7c5770a650ea64598ab114f50e864bc897d04390e6e2998399877a0eec10d438b929a) (ReplayFast.packedGroup 6 0x14ca3b8cb7f05620204079476f82de195a3b6c46f08da086a27ac4f502c61dae0e78be103a11da61008205043d1d8616182a703320a6a290c0a3010214823aac2b102ae07423a9c6890c451d4646086ae8e9f288c2168b888e9b288c50e8a2116fe13bc01f83568e973cd479b84871e3e3c2478747499712287429b47479e1a3c723a2ceeb1dfd1d0e16a8ed68e833b0476b45b99d823b722dac5b90b691cfe7118e388db7388c71f46d98652383236bcdf91c191b566fc8e1286430c846f441ad835a371a2e5cdad1b8d16de0d68dc0869736b46e043238602172c776430185aa16dc76c42d585aa0c04191834b1d150b5616a8ec2860316ec18086db1ca116ee2d886d91c7516c623f86d71c4911fe19486d51c1d0ca619485bb1bf50ca619085b11bd50c8618c83291bad0c660d683211b850af6117801306de0af20d6c319035a36ba126ca29049a11fa32dc43d14910c361d6896112d20e8c18645e18f92083c2f044498ec6297412287370e461122309c8830c2517b644185ec8bd729342f5460f968e28022d7cb5d149516b65ae882c8b032d7439f451796ba196a1b2cb5d0c1d0c9e5ad8ade860b145c182417f8b0205fa14cc299064d0b5e14c8d3b05ae16b46a9431985320c641b28d3c891b12342d746f3891a1bca36ec6dd0de51cf67cd8fae8e773e747d647399f363eb2398cf7b1f191cbe7bd8f8a8e5b3d241a747259e523cea38ccf271e751c5e7948f388e2b3c9c79c47139e0a3c62388cf071e2d1c3e7718ef68e1b3b9477b470b9dca3be2384c32d1d990b0672282c08e0f391c16047059c3238ba37fce1b1c611bf66f88e048df337cc703400b8016378a197c00b1bc10c9e69d831885330c9c14c8d10864f34346934009a002002218fd00120090b161628dca85ff0b146e4400b858a002c6e642cb85fe36c2162c6f9063e0cbc19382cb058a35ea37cc2ff1b691bde17f8db28013400c00444459fee11122d7cfe70b5d1bce7f285ae8c0b3f8c30246df9fc21812246cfbd09191b767dd848c88d73ee423545b39f6e11aa1a8cfb306a10d3e7ab834e869b3d541a644799ea611e42d98f5e88f311e47b545cb9daa16de16a8ebe865b3a44196432b9d1e0caa192ce8d064916d6744832285ab0d2c2da85b71d0e0b5474b45b78b6e3a922dac5b51d650b0672b82c08637395418d43079ca60c1a2dcce4f06010d2e36d834b0b7239342e58e5c8b7316e473546db9c6e1b6671086d79c161b566fb85bb9bce16c66e983299b7e0c860d68daa8633354416b41ad8b5a06b419483211ae6353c18c41ad835a367a2d6cd3906cb343469142a999420aa2189cc9f055100261b2800906264032004c00920290d961b285ad0626402a2d6c009202512362468fd10b623f1a246c48d1fb511ae2358fcf0b623f12235c48d1fb10d461a88fcd0b623f0a1a8c48d1fad0d3e1a785b31ec50d3e23c8f6e869b0d342d98f60869b11e47b6432d865a0d3416a8e9e869b16dc756432d8b6a3aea195c32b065a0b5474e432d8b6e3aaa195c5b51d710c96192832b05aa3a6a195c5b71d510c962da8eb686470c8c19282d51d310c962db8ea6864716d475a42c185820c8c2e58e64864716e4739431b86a20c6c2e58e62863716e47384307869e0c1c2e58e60860f16e47374301869a0c042e58e5e860316e473642ff85fe0cb41658d7706490bfe0d68da285af0b5c1958323063635d216bc1ad1b410aa618385ad05520c0416b82ff0b75117e2358b8f08be297c5c646d39f92141c7e546d19e9e3d343688f4d085a3d3a368c2ef171110f621e8b808c53000c3e882df0bea18a2267c9db13ae133c1e544df93f6137a1cdcb910ae60e6a367cb910aee0e6a0a8c245036205bc0a8450f9e563cb42c5850e8003000447788c3113d18de5c281a7060518ce11786370c65168e5c187bb0b4501e6117808100f1170e5c785730b850bae00082ea8abf097c0af855f0ab91676115859c8b1300f42c44491848a1242365c22f014601e2290c22f00f1147e5568aaf0a42147a364c24d13e2295a25ecb7f0cf612f2218c431170d129e2538b82889f08bc22743bf97220efc1d742dd800a0b721f1c3e317211b163e4820f1a9a352c37786e90bc204ec5bf46c18d2e1f7c16d46b396fe1acc61483c8852b2e1424a8be705291af60e98bd503a9123e2478b80817b092405e46b98f622e0a29dc53b172114ce2998b908947128c5c746b7800e223235ac7b317051ac63da8b8287cb0f945c446af8002227a133c26716091ab653d8b8c8d572a845c746a995522e3a352caa3171d09a61348b4e8d3f0014471469d953e2e3a34dcaa7171d163e4a38b8684d709ac2c746858d622dfa337c6b316fd19b64da8b888cd726c45c4417b82ee05ea334c17716fa1cf232ac0a716fa195217dc0a705f5199e4d98b888ccb093452b440988122e1a331c951170d19864a78b868cbf25245c3465d92962e1a244c4891719195e122815087cf0f9c5c443e987d22e221f6c3ed17110fae1f58b888c97092c3aa4649845e01e2078c0f116fd03ce0798b7e805f08ac0174647942e2e2a254c4a9171d07e60fc8b828c63091438c462f94fa2e32316ca7f171918ae5408b8c87130e245c3438187022e1a313ca77171914d629a8b90852f0a5c5c246258db22e02311c22f0c65188636e8b808c3f))) (q (q (ReplayFast.packedGroup 6 0x2e424d2cdcf1ba2083c10b821e8acb1b842b249a383a201d40e94077847601dc11f49a185ea0d722dfc6010639017602e85bf170d26665bf867907e508e6032805f0471250e01b81a503a11de65c8894308e61de24a1cb910aa614ea3bcc36f0ef124061388d348f671a343af85fd0f6523861a98bfb06b523762a983e4912f092c11446d3945228c45ce45b79712240433543218cea1862189c3131b762dfc46e8d210b6e2e0c256893b06411b4636986d112863bd47818eef11c10b2e1898dbd170636a446b82cb1b8a3762448c6d30da2250c44b472d8da6224237bc6d10e590d46369835088f31b4423c45b586261bda16ac89d0b690aa6189889d05520b5476e4325913a0c922d8c313055216c471f432b913a0caa384c89d0e110bfe18982fe932f0c4c16541ad85520c4c0d642c586260b12180c313113a0aa4180474385520c4c44e87428db30c4c15486d888ff0c4c154847e86470aa4189889d06463bfa4cac2a9062616da2ddc313055216ea4c7c2a9062616c471c498b86260aa4190431986260aa418c427186260aa4138432986260aa41948e128dfb002c37e46f980161be236ec6d30db91236369848c8de71b4c379446b8da611aa2d9c6d30b651cc64a187308e5f250c397434d8da20d321a7c6d11e960d3a4c4c9431eed260e4a18f788cf719ec33f821c836705cc32b404583a201140eb41af835e06cc10d497f82ea095a4bdc1bb037a086a4bac4ab1c55209e5c080e70bea15b2412c827104a08a24b9cb8f04521e4c45e845692df0a9c0d381d0886f2bc42684315862a10da4b5c66b1886199a4b1c099043d07e60fc8be903fd13d601f82b109e9257e773830d1dd1257628681b709a1241e510890692ab2e1c3008aef0b1d0a565c282a3052914e65c885770a7125466a686e91a95253e5c281b5129b0b0c14b494b89de069c4a4c4d3182213521c8c74f0c8d0e3e1c7839117350b465bf803f08560b424a3cb870bca3bca4a2c5e51ddd12de55a84b7171d0cbe455852e80170c4c197800b11ae36ea005c2ff0015250e7b8845f1ee50c4e6b781651ae10aa61898043055122164428b88927f069c49ec50309b91a3e34785fb0f6524ee3068da892732e3c18889378a06128a497c16303a124a60d289168063011c018802e92472b345658228813f029404f84008307060c34d49219702246e5208b8692331a2c347821c922f00cc01740f781ee03d430f49158c4a041430f410d96fe1b8c0868560921b2dfc37185d7110e309c337490b8dca1b9c5ce4887910e2dfa176cb8905da241e3228536920330a409948ff970208a42fb856c91fb141426e48f395b213a62748b8c885b10b45178b8891cb00dc017443f887e2e0a04bcb830f761cd42f7407b812e01ea0c1c1830d391bb637686eb1739238e27384d291c33c0444bcf151e46225a1cbc397043d226e5c282c31135237e3dd82289147029c12842d791461aba14cc60d1b7a0d2a138c29904e20b5a46ec31300820aa246dceef11b33b1476d48d79b9e08246e848d59e56107c79648d3899e19945ce48d18ca60872467cb830e6a1a6c0a686b0919b3e0c7ca48cb9b9e1f446e842cd859a1012288cf2b0a223cb208dc1210236199a464c12d024a199a093c133024e14da460cdcf0f92374245dce1d104a387a38dc71b0c61225e392874b0e5a3d14397834d112d22de3008b80915b35346a5813b0282087a453c6310439228678986499e463cd203dc07b0c91227e79a8f44913b3a0c17e8e84913706d414748998a06136a44bc7391ef2224444acf8711273e5c7d448918dba16cc22286df063e117400447578eae1d6c10e488f9bfa3842446c63d0c4510c630084309117190c4dc41498a5e052431545cd8b9a09fa444c621185a0c72443c5d70dc61582442c3cb045222bc3364883834e220627384c090ff2e0437086510c4921f65c885530a6921ee5c488b5166e14da43bc6530c4521d65bf864510ce1a12438c5f50d72043c18e486b836a143426848699712190c3d0486582220434337486196fe1b8431f83f2909b1f941fd483d90aa1292419c5770a6520be28384d485fb0bb417e8b88905b286c513845a9043141c286858e800322b4000481f89de00fc1aa480b84a62f7412a47ff843a1fbc13f47fd84020c323fdc5070a06163a3fbcb910aee0b4a0a1c14502862e6a3facb910aee112a3f9c5550b0d1fc62e8827e82d7097c0b587868fdf1d943b1821c8fdb148c5c187eb8ece134a3f4c1a304351f9e5bf851f0f26175435947e5814e187a3f1cb8d173a116c568862e8fc321bc43c845a8fb3150418e81110f25124e2498b8e8faf0b0c14d41138b1e19740be81128fab125c5c147b78ebe1d7410e47b5825604b435b47b38ba609fa0b8c15702e2195a3d8c157032e195a3d7c261013a094a3d6cb890c7a2cdc3d047a98d222dfc42b86e10c7e28941f9411f823e04a431247a3971a2cdc45a86ac89231d7424847a1971222d43a4479f96fe190437083f28f3b1ca4114479b94b6297410e479991521aba3beca5b0ef91e5e0a8821a8f272ac455982288f231934319409181222dfa3c7c2050f1300f435e478784ae2f1412c477d91560002291c4d317d2136a168cb7f0562148a15fc2bf05a22e6a3bccb910aa6161a3bbcb890aa602141f2444b88962e423bacb910aee) (ReplayFast.packedGroup 6 0x2e1c5208112842f00e410b8a22963f0e6421043b5876a261c5c444d788ca135a58ec04f04a12c6e027805707f5225615087d68e233b1477085a90e163c0c3888f130e2a3c8c37b8f350e722a0c44a872c8b533b842d44b19807e25ba25bc5e31e3512d625a84b7043d19f62fd867c962f15e42ba86aa962b21b435c4b1389de069c269489b970a253c5e4889a933b267462c8b0694ff2e0c4788a7e8fb7373c3ed8dd096232e0c300887302792c3e77389691dd12c362558e268fdb13bc3f64b0b89e2139431344a9896e12a2135c54b04d526764cf899d0c4d2c2647885ff0b1d2c1e4cf899d0a5d2c165c7869d18b21aaa581cb8b143a239c2714b018bf225a432f4397947a2c0206bcee71dd2035c1cb489991322f942504b019716246410e88ed0c8d2bfe07380eb110921765c58a1d15e12146428885d17392bf62fc87bf0d7127a63a78a1d103d272e4f48b88926f1ef43e083de895312d44e54073971e24dc281807309512bee3f584c095f3194c30f4af585920a5a4f4c9e9079d2a8e5c489d915452bce27781a7098124de49b8b8e89472e3c0ba84a295e32e2c51c848a95d3098c12e8b9a95bf10cc50b4a7784c2021c53b4ad98f0e097c2954acd96fe2a8460e879e8e031bec38084808e63392c15a8e48858b1cc41628acb1b890b161628ddc9597373c6e88dbd17da36ea564cefd1df60ed42b78b888cfb19fc3f842db8cfa0b6a563cb8d0e5622d4562c6271587316429747eb834e1fac5c246ef8dde1bd41144abf88d206ca55ec5070a061a6a44cc46511311a265c686ad188a18b224fc49f1721188e344868d0439081e10382031735022e31d862280b3087c294808b00be019402c80bc95733c4c7d48f231f2e3cd45418a0e956f36a42e58dd91bb6235c6dd834a956b2e0c16488b70d710a461488b8495572e24177866695532e141508494954f057c10781d6954b2e1415185590929017602e8b80954722cc2db4aa196fe1904370856093072e442a78a5084d32cb413446ff8dfe382470a489d8aae14ca426c66f02461a120e4c52f039218ba3fecb8315de129a3f0cb811a6a185c13841d58e56059439487fd03a91cbe5c087e10fb10d3e2bb884c865b0d3c1964325869e1cba183c30706490bfe17f8ddc8e630b146ef432d93061cc2195c32b113a0cb47674a9f86563b2a53ec32b1d910d367a3834c92d7121c5c485110f9e1f2c28746798cf22e0234ac69517011a4e3498b80919f037453e48a5917222923adc8cf171d1a1e515868686432e1443983208d1f1d6c347482781ba209a3eac67510de1b9418e400194b600020d4c75903521f5241ec83d170920ce4198b908ea71f7c31e875282e3065c0b843a987522e3215ec00d05791a2e4c8868a8ba725842c88969112d171e2e985c6851f0a3c5c2492992d62e220fcc1f917051c7e06489288c9b1f7438f875d0c6118d63ef864d0c6a1d4a3bec9810ef92a562aa858685e30bf417845cb8b6a172a431c45b0a3e218c1f94a8b88ce11a410d429d89fa142414e46878c8a22d459b89b8852711945c740cb9716191c27182930d0e032c5bf4a8589ca134a541cf4506992a0630084c494fb29f45c6405380a600ba152c4f704d50a76152829d173529fe2ff811294fb1e4c39486ac94f71c8c3184a79971e2ac445f86a48307060c114444f8c76113a53bc2a3047d11862308463043529c6150823e8def1bdc3974a6f9d7a3b12536c3a707562e6a301c319131612b446b8dba80bb01743018b8294d328845c4405980b2016c11f46138c262bea4c4cf3108f326247a0847894cf1e6c2ca4a6587f23c6a032c06300ce08fa02fc05f00ca08fa531cb7f07e630742b048df8f7e237a530c021003e22b45bf89511701297e791889f913e0d321d5cee707563ba2452c79b114a1aba1d3cee9074e3b9a52ccee717fe3ba252bc98707622e2252ac9051d79294e1d88b88897723b425d4a51972214d4602853a949f2e1c520865d8c021972500cb83036a2802526cb811482187a0ecc1d9176a075a30ac6151a162402525c1a1034a086a524ce111c4d291e2d98895930622522d4c5a9128d28fe5208b80920f241c5c4452984be14a251dcb7f007e0ac40784a3797061cd457785ef187e1ad202acb8300aa21cc2f74a33931a264410e4a31837a003419c8035145d14c61d885770a610a3e14b8bc9051d0e0e5c3828317ee0e0a22ac455170128be10d8559005d28b62ff875b1453173c13f45c78eb6171a2adc57d0ab5076e0ab81da904b38744128e1e94470a9c0e9421586b22fcc1ab4211842208545cd4a17884e2e6a509cf351f523d147cb834d141f260c7c34a09834626ca500c50d03ed27b65f983e893d3190411444a3971e141425144b5896a2ad45c746978d321a5c10e49e7811a023c3a449e382ca189a4f0c63b115608724efc40117ee0ffa0adc15902b61ab2166c8c5059927264e48b8c93ab2e3c3548c3b0d4918ce5c4811b0c65024642b86450d09023e0478090936713bc4d949cb9246000c10f49c98d5a30dc31549b793fa1e4c4dac0030832087a4d9c03f03a114f6199853c9363231435749af8a1a2e1a4d6c15713570ac411d49a98856207a3ccc8eb0f3110be5bf85db085d216642a885903a5185630a8b8090ef3b445c38eef1de2171475e87408d171a2c43b43af875e)) (q (ReplayFast.packedGroup 6 0x3cb446a806e88bb181422e4c499d8e3b6a037c9fd00dd2ec65d88252988b3bbc5e58f0e928b25145e5411b97021b8408d862098871e4c22b4c41854206640ec4c3f82be0da261ecdcf1ba226941248bec8df336a44cb82c51792240455b8bc71c061dbc7208b2114fa3b7c37c86ff0e861c24387847b1e360b0436888d517f23b6c4d28ec506522cea2c6ca130e590c2620284010612163261dce3d060d30de2568dff1c2115a601e839306b10ace2b485450b0d09ae159826a976b236c5e5435b86ba2ed41ad45bb8b760b520c1c75b0305224e39c8a0f11261cb2230cb9108c2260a25acf9f096a3e8257ecafd170530c62fc86b8985f0abc0e94c2d8c4608742fe827e85d70bac10d4b35806a00ba15bc2b7086609aa597cb35165e2e72614c545047d1d4e10e87318ca61d4a1f5c3eb0bca1cc2244c4891719309e2a2853a984b06040b68132983f38741378e1e917305ac29547fd970618043fe415d82ba195a2eac5d50dc61aca16bc8b905ad30760c38228983717dc432865e8c13182c5c182290bea182260cc8bd12c2197a2c9c1850b25305e45a8592982b2cf45ce40e3971a2cdc45980e307d9303e33b8b8097ef36ec5fb8b82981b05942ca4c0b8bea1312604ca410c8d042608483f291b73b4c5c38ebd0bca236a601ca210d09300615a82a10c312fde4ca8bf697ff0f2c3208546978317fc13f475191561d420c6c6451781038e0c6862a81bf038c06f4bfb91aa087c5fccf2b08323cb25fbc4ad1276180a4a2ced3170e3b1c76d894497eb039c47f40df81be07424dacf2b1e5a23544da851096f32e344598b7897e72e0c3e48a3697e32ee44e5caa313952fbe2fa822897db1f243e88228957f055c55f4be9970221cc19142799c3a09e470f4be78aca209c2fa8be3985a18825f0c1570cad2f7e4558b4e821f041408786b8853f2e1414f82bb052d2f6e1f58730895f29042574bd99e56105c7964bd78d0217443424bd3970e0e2c6118662935f26bc5c147f18bfa1fc25e8c8ab120d2f3e4b08228979b2e2c4bb8a390c8d2db601b802f06d60d62175c39905d50396072881e8dbf1b7c22e4ac9944225dc38848918a120e3a388c677147a191a30bcde516d912e656484b90e21180e6f286170c050b0656484b905811b4656484b90da10c4e30b8de506251d1625c88908e5b12e4396473195921d12154cde50c2e1cc415445b18c2e37942d8471395921c4a23dcac908f506b630b81ac87d7185c6f283ea8db3185c6f286d888ff185c6f2847e932b185c4ca45bb8c2e37942dd498f8c2e37944c7498b8c2e37944c542718c2e09c2256cde509590ca66f2861706511bf66f286fc801737940058df11c0d111625c844488bb12e422e4bcb95923c025e4cde51bdd2f1e6f28dec978b2b247814bc3855a080c0eb4b718bbe2dc41ae45df9456177c3424bc1945621ea5dfc64510ae248c08486849247215c30889230d652ef65c38a450bfa163a5b8c42d16e12eee4e1808a97732e3c39a8ab3167d248e021842d06a912260b1854f09110c8e5c08675148a21fc47f414f827e053c22b43019bca2b2430b83010e8a2e9419145bd82be076403e8240896b12d412489228ab72d3c41e4007800e2e6a233c28d0ab6119c28183e08ab7119c2ad44a38afa128a2adc28d051603245c08b8b170e29041cd85bd170618042c280a70ab52ede6f28617132a235c2564bb38dae1b6e36d8306976305dc2624baf94822c0a5d6c43d147a0ff2241c555090622d43154bab970229042df446788d2119c2ac4ba98a82044a5d3c8b514292e967688a591da51be66f28def0df11dbe70b85c884fb0fcc60f83c884f309f413c821e82b305643b74ba3971225dc5108666974313bc29149759c1238544ba4afb88be2bea5cfcee7072a3ba2350c31d0d4209fa5ccc1770f0d2e5e01e839304292e565088a0702652e4e5078f9696fb23bc478821c96f70f440994b79971a2ac431547e983561fa25bbc73f05a92dd632380fb0d092dce10d855907321b2a5b8c0430d0928b634088f114592dbe5c68ab11391100e2018bc50809062e0be818b13a92db630b89a514c2180a5b5ce1d04da387a5b4cdf5095637f45244b67830206344ea4b6582ca1ab25b1c4f109a91abe10e8a330d5d2d860ae81508633185c5c08d3512a20c625afc52904b1240648086178c2e2e025aecdff1c222c3223ec57708f92d6e53e8ede96b32e2451586450b252d562bb83b108952d4605183fa969f1f743ef821c969b11644c1427586d209d41c74b4b9712164c62a866a910711644414a1597122874099468f91da1a3a506ca0d142a187a5a4c1a7168f13bc26a4b41836a1f5a4ddc3cb1376270c48a49e1971216dc4f08546967f115c625869a859f2e1415082cf170901be20c89f700dd164677385911dd12cee1838e271c792ce67738b298ba63ba2593c7cb0d6d2c960b281d096470dcc1b6835887db2884591406387ca018c1f64b238c8a26e218dc7c90bdd0c1e398830685831cc437f8e17058238ac3848e410e1e0c6c23d8a7d0e2a3b7c37b8ef30e723c0c55c872c85ab1cc416a4b218e620c6a383c7310e0d1d0e39882c086031cc418043eb8e621d0a191c73106450bd65c4821f08160bd41f548978e5215921ffc09d07fd01be44b821e80db01bc03681d6840f150c2a482068227) (ReplayFast.packedGroup 6 0x385c2e48c29164229f400586ff1c6a111461d8ec51dc21c2c2d48713171e146c7c78fdf1c1212ac47986d71e122ddc2dc8c8d0da22ca42f28ed086b300f41d6835899732e045c78bb9147a2cfc5f3887f0f2532de08782288ddf35343778d4a996b1f143e38b9c990b2dfc51585d10121304e609853498e302a45cd432190ae0c82630c2710695317e7798bc6985730ec2568c28929b2e140cc894c984f152c21982a48acf159c6134b0f98de2f2c5878741104a2dda20bcb851b7631fc0cc8ca28423107c20b82108a2730ac5c5417b82f6144a61fc0a70822277a157c2af134631740e94a1588922852615ca39160530a66fa8dfd0daa32125ebc2b1046a26ca50ac77d0d2d0e967928f348427373c1098dd0873f287450a8c2b0cd90e3e13a8c5f15d109d657483a5073d09ce13a8273071d2f3e6388dce834306846394bc59f3e12a47d04a319b9e2fb46e848e98e52192a452c5f50d711fc61538a77187e0902339c8e90ce61fc2066c0c3019a2292383c011001e28c2195c70706551d0e3a1832a8e131c1c38444458e861c2218fc445063d1c4e5e2871297932f1478a4bc7978a3c4a17fc2ff17910b161628bc89643390c5904a7f9bb62f1a2b0c56116fd25e653f8b868a9b15345c844af944a12ba44ec89d172122be4578b8885670acc5c845d58baa2dfa3a8c9790ea12d565eb8b7e8e231c445c544a389462e3a2efc5df16fd23ce5aa8b90890723cc2414b0988fa2e42580cb01170d2bfe0768afe933b26745c6467d8eca19f255acb09170d233e07488ce91eb0b0c55a4463867e23d20acc46302b12b265648b8a831b06345c4427d84fa2dfa59fcb3f171d1ece47487b28fab1f545c042f980ba0be2456c541080d196e704897516ba390471e8b2118c117c6040823a8b9b17c42e641459a9a352c32d88ac828735346a5814502862ba4614497192e219925a2cb8f15661ccc59f4ac18a9e14d24c7cb7f0a3e1e4c320827c912b2e3c59f86a9168a166a446c19911290b564c782d48cd33b7c779442995822dfa211c85f10a6116a097c12f0e5219a2111c22304ad0f6e214855307b6108c574823c8c9f193c4464b71979e1a7a560cb7106b12aee5bf836d16e22c8a380ce270db51476792889e89033e7c7d08ac11f4212043808abb0a3932ce7048b5c99630f2c3c9864113710e7e1cf85288d3f0f2c3c9869f04512ae62f28ebd06b22c8c1378ed31c4e1c3c721847b16421c5453e86f71dbe1ce4779872d178a2ae2657cbf10aee1fca656cbb914e208a40028ca897cf2e040738be694e30f2c2a389cb011e19042aa8a71195708a42d8c0050a510c1e2d88306812302445bf454d8a9a0dbc29a4ca98abe154c02c4ca78aee22e2652c0ff0439328e5c282a1052d113e329844e97c72e042b28be30ad9328638a8f230dee3cd464fca83193b3e3c5c78b8d1efa146c4494c9b895a1b5264cc2ef0856151a1f6cb3707d9218e4318b7e8d3b17ec26244b3971e274432984b30d39273e4e789cd1609325e3298454992b27044e28b048d3f22fc459869e91432f144508a82800f2f64003850e9927029c31242cb85962f1a648ce1d05812ade55b8bc697973bc45e5459786d20d7a2b0c5650b2e1582647c407149d301e0c68c070d0d32365c38f1b173e1b42362c4ad0d8a3742635cd4d1a9631ac45648bb9442191459b88ab120e26e41d888ba915f22bc4fb8a148423084410f4973934a1cfa46dc08b04391b166d486c48e7f1cfc16a48bb980e101232dc0050ddd16be2d7865a8f3b347c5bf8da9170234d44a886028e8b2e3c55888bd0d51065e413822882b3065c0ac46558f3a165228ac1e304a105fe08e865482f714540bf817a86e300dc1ac436181da039c075897284db2e442bb8fdf1e362e1c76985e51dbe1c3c7798bc50e261d145e588db060e38f47138e1d1c3e22ec137826d136a1c5437b87390e5a3ea47cb8a0f15063cd47918f131e120ec423e83d907aa0d841ad803d06e20c22137ce1d1c3e09bc1368368991730ec5944c2f840630ba63bc96107460b5461e873f989e1cfa30bcd1f1b5231dc25680050c2d32267738ee9161e2f3a632c8c312a903e607c8684821304243424a599b522e0c6de88d718c90c0e5c28559060521de5e58a5910ed321e76d8c6e828b35340a28d4a990b12ac7134c8394fa12e2640cf2b1e5a105c20e8b9a98ff36f40f98dba98fb2a0c3028f348d8b12b430186c51b9d2fee7208b208f1331743c48bfa80df107c0374c7b916626e263ccdd9178d0d861b0835498ef347c5bf8da9095a180c46085aa98eb0e344d04c7382ae06ca638c5e11ba12d461de8b5098df3bbc5e54c6d807e288a635c24b0ddd0d861b0835298d30b7c3c9437386da0dcc2e0439f873e2ba2633c997058a2f24701897498cb0d2c2564c6380b6019c4ef4c6194fa0c1c25c4b07971a22d450e887b166e20645838a148df337fc37c433f867e2e2a50bc38f142e0d6a62fc42706b531767958f2d17f6107420b821096533b7c385847b1d7a3c6c76284b91db63cac79686d113fa3b9c76f870b08f63af478d8ec509723b6c46a8b290da12f56112858692bf3c6c4af89b50b1b3bcc38a8bc50dee3c4c39c8f230b1908f611e8bd5047d31060ab8c4098b712b46ff4c59814e202a62bc8731501313e25686d6989b102c18446059e56)))) (q (q (ReplayFast.packedGroup 6 0x117c19f84ef0a0e248c0488bbf0852010c07d82f706aa179c2f685170b0216b447c83c111de2aec5a7811d14421a0c42b8645171e2cdc46383cd08022cfc354812f167a0ecc40d813f0252054c415411d8aee150c6288c11171e132c277850708922df4360811d02fe180460c822903d22fcc35e454384462e0a113c1010d71088e35e81dd03c6095c111822703a1100659b8ab30f2632c453a81290b410f365c7844917722df43278b7087832cdc5c3846306ce0d8c45585371372233c1e683c10796100a15acdff095a0a1c1e18a30855b1ca440d426d97162e141ac84cb04da38d41ac8c11171e146c265847308e2117c12d8b37067e3ec42778ebd0a0e36a44cb82c500160c0c5bf8d1f0c8a240414f8c0f0b961e7418c8a7f1c060f6c37f8e170b9211145fd8a7d052e3cf470480b884db2e0c1618ca281732d747088c3b1d7a3b14770870b0b521c4c2bb8f1b1fbe11647be8c111f1e13bc13682ad1da22ca476d8f090da22c241ec85430a920f541d8835514da00dc05c855701461002156c57709de2c8c1be837905590a5e5c08b7f14422ee451e87f105920a5c15a83f30d0a1b8c0218bf106aa0f6458447f190fe2f9c1e58c7b0451113e37b874b193d0f6e6ff879c86b30cfc27784d30356158c36742ad96a200dc2ab425b995a11647be8c8d171e146c7c78da9132e0b140058df51c021bfc7d88ebd1fbe0ab41ac83db1da2113c46b84ab11e63c240f48dbd1b8a31e46fe8e170b92096c52c8c290e122c847048a7d0dae1b6c79e8b2884b709c469a41e98aee132c23984ef03e607a40f786bd006e155c1cc80a30a72096c1108bd503b1113e6468b8f195a0ab41ac83db1da2146c7c78fb1170636ec704844e89673af46378bcb1dce3ba463b8740889f3af46d48997058a002c6fa8e010dfe12ac70a8e2b0e1223cc7848dc51fbe11647be8d3504e20d2c53f8b69164229f479e820f9dbe1c2c23d8b290db61b5c2568dcf1ba22304107895e87b713bc1be8b2306f200dc2ab835b8aee2d421acc2ad195a132c22c847308e2117c6468359067e3ec42838e0906b63b442278e330fe213fc28583db195a132c27785071f620d6464682ad1c120d6c3f881f303d207bc35e8037076e155a1edcf3d1c12235c6d489971b7a371463c8b6918763af41628df51c0238542558e2b17f629f400586ff0e123b7c3858b8f118e178c7ef84ef11223c241ed8355120200dc1a58779096615e455986a8912336a44cb82c51c02382470a84ab1c562fec53e800b0dfe1c2476f870b1d8a16a43898edb1efa2f1c38b86f7193a2a0c79a8f251e1e2f2c3a08b770dae1f8452c47f19d7a36a44cb82c51bea380470a84ab1c56117c238847308b2113c7198bfb14fa002c37f87091da23b7c38585e3170636ec5dc8dc512020d2c79e84b39fbe29fc5b48c3b1d8a16a438984b311e63c22259c4ab1efa37d453f8b6918763b142d48edb178e1c5c37b8c9d15063cd47928f0f18de2f2c7738ee919121d041d1824912e5113e27782a1170212cc3c7888d0ab22e2c5bf8a07108e21042278b7d168a0c8c0738005195229c2259cb8317162e04300887311e223bc3488a4d13a612ca2b4cc5f1e450d6e1568cad08e6117c6468359067e13bc283850d06e60db4591826b17062dfc1ad803717720bbc1cc8caf01ce2fa2156cfdf195a11647be8c8d171e146c7c78da9132e0b140058df51c021bfc19f8fb11d7a2e1c769850d0bca36ec6e282ad1e360e3c1a58a7f1bfa385c2e487090e1e3824255826b16d23c2423d809f1c663cf4160409f9d7a36a44cb82c51c0214346dd8dc5071e0d2c53f8dfd1c2e17245908a7d1dbe15dc2558f1b0bca3f7c22c8f7d013e1b5c36d8ec51db63cf436842c19b52265c1628df51c0237f470b85c917f629f476f800b0dfe1c24387847b0da20b0476d88d517f23b144d28c2a813f14346dd8da909960e3c1a584ef095a084c04f8b6d01921e7204fc50909fa11cc2ab8399014614e4159854b11222e6c04f835a888f0ec4223438f84e234d2156cb8b067e2e1c2838c8d195a13f4286850904d63c247048dbb170613bc2f28ed31fbe116422f8fb11d7a268453e8edf1de62f1c65d85e30bca3af46d48997058a002c6fa8e010dfe12ac70a8e2b0e121c3c784847b0e2e2ee46e2833f0ad23df41508f3d0dee32745418f351e4a3c3c6378edb1d8a0ab41a58a7f16d21b6c36b84ad1196084c1c78a2114e10e3e5bf85c1184e0e3c50b85450fe132ee71985e3170e17947698ebd1b52265c162800b1bea380437f84ab1c12385471587090e1e09ac784847b0a1a36ec4d08a7d1dbe3bcc5e387171fbe11647be8fb119763c246d489971b8a3c947878c6f1db63b1461d8b6914fe0d2c3f04cbb9e6a0c9464e8f3d150526862558da9132e0b146fa8e011c1238547158dc516422da453f834b055b09c469a426b89de15a428484fd07b626841ad835504d60ab444880370ad61de24d0cca9071a0f6c4d04cad867e13bc26981ab0ac60e643fb4c8d867e13bc60884d30356158c1cd4359867e3ec42838b85059e252c589845f08e211cc22c85591efa2dfc3ce8b8b1e7a323451082cf0cf22e140d38ca305920a845c08b8f09de28f443f894f17062ee4413869f06b232b2646cf1b1d7a36a44cb82c51bea380420b8dc51a6a09c41a58a7f1bfa) (q (ReplayFast.packedGroup 6 0x38cc53f89a303a634847018c5d0d8a1bfc222865a815311cc1cc8bd70a7101fe27784d30ac606ac1cc877480f7012c27782b7007e01a4056807b017213241998339099a2e1c3aa86bd078e02bc040839917021a44520839114760d4c29982b300fe02a405b8b9a8173012c03480ad13d2138c05c804b1e7a13bc4d48f091b5224042e58997058a002c6fa8e010dfe0ac415b803f1f623af4281850d0a122e3c7c78dbb0a360d2c53f8dfd1c2e172438480ef009627a403480ad09c628f45c040ef9e3603bc22c84cb1efa268c3c48fdf1c12384455c40ef89de134c2b181ab0d9d02e65c38a41170101ee03480ad144201ec19984e3170e29045c0407b80d21a0c02580ad103e0e4405c80ef09de170401f84cb0562268c23980e516da0da42ab839900f503be5c38a411701027e2778c1109a6158c0d5839a8097012c5c5406f8e3a18c2025cb7f00d202b42778683144203bc60884c909962e3c04f864510ae248c0488bbf085203c40258b7f0d0628845e6404b8aee010c35e82230096111c5c18043166e151c0c3812b032601bc3c9822917da1ca439a8bf30c9617fc41182f713fe183c2f440f196fe027c32280ef099201a434184ef10ae10a4510809100862efc4918c11171e02b45c3850d06c60d9c5c1844901e22dfc5648b8081e315dc45d8b510aae08ac10e82f709c61b042f3818f16ae1b0c2d7409f80d202b404f8b7f1442138c5208b80813f03bc6088b8f0a36027c5bf80ad15922e0204fcf1b1fbe3b4c5c385e51d7a36a44cb82c5001637d470086ff1202172c2868dbb069629fc6fe8e170b921c2438784c908b23df46088f8f1f62382413584ab16d23c2423d809f1c663cf416040ef96fe28840348683015a3ec405c84cd01de024402184ef01b103be5bf8a211fbe0ccc5c384e3148234dc51c8f1b1da23cf426683391b5224042e58ebd132e0b140058df51c021bfc0778c73073503be5c78f8f0a3603bc0098be108c229447be85530a8a152c78480f102ae36a44cb82c51c0213bc00588d702ce142c5e181dd18f21e245368c4103b237f47198221192103c65c18dbb069612ac53f86171bfa30a470b85c916421c2453e8e09041d03be19c83990ee9036652882350462074205cc56309de134c0d583990fed01a605684ef170a069c05c803f1632288c0778069171502e65c580b9015a2dfc51080d90c8e29045c040ef970a069c2388473060501a65c282a7007e069c277850716262bcc19b8b8705b20c0c147869500d20b240f18b81170629043008bab149e191c1c88a4d0a82163c08886a706a6029c0be82290ba62fb409d85ef01e21cd40308b8f0aea094a06cc695059d02e65c580d916fe36a448085cb170e14346dd834b14fe265c1628e03170a2bcc1ed8e351d7a002c37f844501de385c2e48bfb14fa140c5c7851b08be2e0c1998645166e069c7d884ef0a0e3cf469a829f0c2e0a5c70480b881df1a5416740d9970a069c27782cf01b200fc3aa8559018e0f1c2388b1281b32e141678b8b1d7a38d46d48997058a37d470084171b8a34d4138834b14fe37f470b85c917f629f400586ff088a2e040568b7f0f3a19e46148c3b1d8a3b842d4870b0e2603645108c0881b302b47d88b871da6140c2f288831db62e3c7c78f7d0a363cf45648f1b0da23f7a004c31f001102b65c583590996096c27780ad16fe00fc2bb80d904462e0a06cc35901b207a46dd40d99b52265c162800b015a24042e5825b06b230445c7826d01b2285419f8b7f13d22cdc4d488f111de2d3c2248b7d0c6618f40c38a3118f2380c37f8ebd0a0e13bc2388473099600fc07782a70ab2288c14d884917da23d2077ce33088a3ec47ef881f0b823cf41b980ef1da23c2428d84591efa3e3c1a58c67095a2fec7048a7d16ba322a077cc51007e30445c784cb08be13bc28388c701de2e3c46388f111de2d3c6288a1516020f32077cb8301de2e3c4638c5108be190c31e8b7d168a2dc44b4865f0bee2e02077cc9913ba03bc4b4865f0bee2e02077cb8f0f261aa42bc822281b336a40568d211202172c19f8b7f13523c2479e84ef0b82207c01f8fdf06b230445c7851b08b23df47c784cb08e611c47d88ebd170e3b4c28685e504de0d9c1b58363170636ec1a58a7f01b236a405689010b962e1c2868dbb069629fc1ac8c11171e096c1368b8308920cfc5bf8ed3135227a440f8fdf08be2cdc7d8850717723824077850708be14345c18c111772178c6d48997058a002c70186ff09de17041ca836b0bca26a47848f3d007e2e3c22c8f7d099611cc2388ebd011e190c15a869f1c2e17244658709095a1c3c23d8b5d164229f476f8ef3178e1c5c37b8c9d15063cd47928f0f18de3b6c7628c3b1c661c1c5b940ef993214dc45589c51382271c35486c1155a2d5c5a9821d0fde0e742678101162903662bb8b510aae28bc48b8e3301b22e0469a8d4b0d8a1be2056c26d06b230445c784cb08e6096c59b833f09de141c3228857144203ec01f881f1352170407280ef120e061c05689b303a6268c4558165023a30445c784cb067e13bc283850d16da2e041b48b830aae21cc1248449045e2fb410e87ef044d04765c388f1169e0ecc5eb85770a720e6448b81e7170611245be86c1014e095412980bb02f503ee510826d0d06096c42b864506b230445c784cb08b2) (ReplayFast.packedGroup 6 0x2cdc50e88b5073e1eb443d886910322054406803908be11c4239845909960f0c4678b070f462a941148acf15a62abc5c0844910e612ec2718b57146a116c16f8b26807303bc260888109e22672019c07b009628740f4804b00f604bc0bd850909fa15dc78d84ab0562054c7d88b8f1b52265c6dd8dc5143a22d42838fdf11e6127c78480550aaa152c2a289e7174e1e8409381430aba036c22f84cb09860e3c293834b14fe038421e8039013a028c2ab8033050e01fc34440e19a6a117c79e8df51b7628742718b0301f634841898c291c1203c206dc0ef09de130202ac577093e23cc025807b02f62ff428484fd0562054c5c78b83143a22d42838a510a72117c23984cb09860e640198b81050e268c35e8167047e023c04389e70cda2cac59880e1146a290c08e87cd00aa036c2cb405597062e0443986910062245c10f805d06ee015400284190e6a2eb405386210de2078a070cb810d222e0c50e84e316ae0384090818e83d32e1c473813b09c629045c041e7953e3b7a01cc9df0126107c10f821100721af20f1c6eb0451063e095845482ff3bcc450412f91e6012c03d812f170e2ff428484fd02a62e0c50e88b50a0e2e0451e817b0d2221cc0bf85470266023c2aa80af047a130c0b3417f971e32544e38735122a0f2a0bdc2b1116a2e14167830f034e0324063855705d602bc0ab8be113ce091c121412f8a2604ba070c03f0d7a0a1c0704167856200fc613827506be109c57441538096287403d8503170e239c09d8b0314822e0209dcb85034e0a9c0548290825f2e140d382a705221a5442e412993ba222a08ec45b173a2b3c31741178fde229a070c8fb120624142ca8aad0c521e4a04fc79b0f32087203fc793136e000c184407b96fe012c03d818d07621fd203dcb7f009601fc50e807b016e2e0203dc07b16fe012c03f88f31e1215dc24f8f7d0956027c6d48997058a36ec6e28d1f12020d2c53f8e031bea37f470b85c91fbe28742718f3d00161bfc7d88b83116a141c5c38ed317fa38245b48b210656045c22f8473023a2a7c76f870b128e11ec5e3812f1e12251c5e38f7d095636ec6d48b83143a22d431d813b133e26f478d8f230e4a1bdc64e8a831e6a1d2c7958bf901c22e0469a88af025104ee7be8577171e3cb409987170fe61bdc1cc8c9d04562a0c79a8f231e36273c4e687370d5d04be33689bd1e363c8c39286f7193a2a0c79a874b1e562fe40708b811a6a27dc094cc3d12a216ea08ec4ab0db61b5c3ce411781de13bc26940ef8356068c36740e596fe108c4c7409f815a304404f839a815b068c55f409f8672027a03fcb7f00f61a0c5c1804b143a141c47688eb11ce2e1c2818b8f015a06343438c070892024410e85d70d82029c03f83b10aee277a056c04b11ce2e1c2818f3d16fe01ec7d888b50a0e02b422f84590996130c072845908be36a44cb8dbb1b8a347c480834b14fe37d43ce8c2916fe2e044a88b8310e634d44738b870a061a0c50e85071fbe04742aa845f17062e044398b8f11d623b434188b5011e190431d87ef043a10342fa8793120618bc0b2811701dd047644384ab023a2e0450e8a3d177221fc4798884823b3c6c4798f091c1203c2072c0fb0e92154c1d88538815b2dfc45a80af015a03943a4407f971e0f2c4df89c300fd03ee5c18b8110e62e3c47588ed0d06287404786410c761fbc10e8737081a1ac42fa879308ae1a240b281170e3a30041148aa703ae011461285e10816154c04e8261047202f2078cf7d1b52265c1628dc512020d2c53f8e031bfa385c2e4800b0dfe2c841958ed30dae1b6c54f8edf0e16251c23d8bc71e461c9437b8c9d15063cd43a588d517f203844d285ba81df300411d40e58aa60392056c8eb11da0cfc31d821d048a02b40d586ce81cb0ec425f40e397921c4c65040e19da62e1c7638edb0bca31ba056c4ef09a501ee0258a1d00f60cfc5fe80d9170d01ee0258a1d00f6239c05682ce80f72dfc5c28b1312962e3c22c847308e2117c2778fb10096287445a8507170e01ec59b818d180e233c0708b7f0c8a2cdc50e88b511d6240c48280e30a5e1c8c2b08b8081c32e0433b8ac90c8e10f41d885770806277c1b180a3043600dc1af83d9161101ee6d48997058a002c6dd8dc512020d2c53f8e030dfe38d41ed8e170b922fec3a18ed3170e17943878b8f0a3611647be8f8f1e7a2dfc6fa8b810f3a30a461d8a9f1dbe3bcc38980e11b52265c162800b1b763714480834b14fe380c37f8e3507b6385c2e48bfb0e8617943878b85059e1e746148c3b153e3b7c77987131702069c65182c90d2a37d45c7851b08b23df47c7845f16fe2e0c50e88fb120a2a8403d8f1b0956382436b8b771d8e3b6c3688fde81c32b2478d84ab1c121b5c5bb8ec71db61b447ef40d9859e02a634a80a8817308743cd87230a5d02de33b8c08815f155452840ad8d2a02a651f864680f72e045c78a3d177201a6413869e809701a40258b8b00f61334264803f09de036203fc735160901a60258b8b00d202b44f484e300fe29045c0407f80962e2c27785c113523c2440f843300f63cf401f8fb11d7a36a44cb82c500162e1c281850d0a120dac5c78f8f170636ec28d8dc500fe012c5c58069015a27a42718a3d170101fe78d807f08b2132c7be8b811fbe02a43f08b6d0e3e0d2c69a80e101ca))) (q (q (ReplayFast.packedGroup 6 0x108e5ab8b8a8393214c42f8957171a22d421189230875047645a81c90a5e165459880e503be2e2c5ab811c927f0a8414d49398afe127a493c92708ad24be282846509b1248e595862a923f11a426848fd97061804577840c8793010c1e448f9833a23f245dcac117210d5655582fd06a922de07580e90dde2e0240ac6750c8228ac37085db10b61aea33ccb810cee28f422a455f843a17ec3ff44f98abe205217fc2ff1b9e0b144cb8da917d63742179c4f915b9034e5bf867901a501065bf804105e50e3e3ee838e835f06bc5c4411d823a2e320c7c18f1721045e0608116880310045c840b981722e32327c98b0c9d014e00880528d0f262c3434405880a2e2a078c0f117011a9e52d86a6884310845c845618ac22e42190c321170902de05b8b8a888f111c5c848af888e2e4203fc07f171922b660c8b8691532e9c5c448a78a0e2bda23acb9108ea14ca3a9c33f0ea516be2d78b888b2f165c5c0473192fa1cc2378c6f10cdd0a6614c8ab68cbb19745c3401d803a00644d248a18046007c4d2439f807e1d521c4c63504390e061cf8b8880770e2401d8380913f1e4c11488bf13a922462688be509b5222e38e8688910b2bb4485487b96562cc45ce485d804e155a185c8b5061514d629a8b7e906b25ec2684523867e1394291482b867e2e8240cc135194918765c085650452194430e481585422e5c02c4583970217ec3468582901b010c1ab47f189de0852120cae9048100b60fe802d03ed1fae0bb81f68fcf13bc63647ad96e22e1a3d0c5e70efa2e1a3ccc1b108e60f823c6c4e508b2148a3a9c31512660e020c4c1810312197a38dcb8b067e0ccc05b8b868df33ea47cb8a0f1506121c79a455f8542157a274cadb09d11bc663c860d156d1bae0d3876717091b163f584d28d872e1c4738c8e80ef154c03b46af93ca27ac5ce4397818602fc060839717151a9e45489b080e72e3c18880728d3b2e3c5778b048d0f193c61d4435947210d2214cf3308f1019e2e0842880c3018403341af873a2dea08bc737022d014e0d780528cb72e244f683e680cf2e2403389ed0cb519be2da8b831b7a37142a4466d82ee09421f9cb7f0c8a28841f9465b80ce01841f3464f920216d46e28c791965186e2d9861a8c67176c56b878c81c73df407145138a262e2a314cb810f2612242fb831c800f001c79544ff833a13fc270c4e109a90b5670482d48c1f020430744bd96fe28ac25e461b8de61b7c0044617971226143d644ad970e231c522858e88ff24042da8dc518f20d2c2568c291bea11fc25586da8b5313bc49f44dd8fd213bc26e43178b522e320bac175062d183e0b189aa8a2725dc289427b859209ea2ffcb8d11662dba2f6c56514c517a623d871487b32e343908a5d0a5d004e009801707b109ce1c6839304e50f6623983d88bcf0ccc28684308baf2e343938ab30b2915e65d78b8a855732ac15544cd971a1334595857884ef190c40d427384ee09ca2e9cb8b12ee28f420245af92ee2cac4ed8ba68b5b237c3dc45a9966e16a2226cb8d0f2618b45bc844c8b532e3456b8ac68b430c742a084888b2f1874619861a8b03318c10f4579971a272455784cc8ad32b0c585434d9de62f1c7698f7d04ea3b6c7878f250e4a1bdc1a6456787421d4a1e6c1b7079909ee0bb87a503ed09de13d8277043d158623285668a93235c63c45439f6216ca29ac7e70a3e190453142ed966e0bb2267cb8d0e4e2acc31744cd971a1f8c56a8b8d0fc62cc429744bf971e15cc49c44b980ba0e0a210c577084112265568aaf18d111861f783f10701113e02e861e886306745a3441f94a21b3c0b78151044a1e1a20ccb3701710a0e18a88c70505105e2ba897e880b287425d8646880737f45248c3a856f13ac15b42998b9631e414c8a7e8803153c5b08577163d0f6e399871a87b314344ae84d1079b06c410d43c188b2136a1c7cb370e4629ec322885702ee0ecc12b43779c4e2c821b9cedf0e1611ec76284b91db6235406b86d086e32dfc2eb86e30cdd0d9e5bf867f1909091e78f8ec7048d0d8e5908c8286bf15542c342d996fe28ac16c43599efa3c6c7918725089d0d365c78b8d0a363df47c786d1193a3c6c54185e31e690c7e6298b5886273bcc38943098b8a3af207ccc5501f205e2183c8b5123d0bde22c888085d70ac44d942d996aa05e2160c511113d001e796841d000d0ad6273816312dd05a60b4821c856715a479a429f866a0dc214bc3c7162509d65c38ed30bca321a137c3cb0f9e0e72136c33f129509ae158892e84b722dc52640a9971602a2123cedb188908ee18986d684732e0469a86c4844f1ce4787872d1e4a284a111cb8b1442303c5e6421180662e3422c84e70911083e51080b683d319145bf41e3970221cc5c388e717021a445208a4f0c0222b20c7cfdf0a6a153c64e417b85920c3a0b3cb87148a10c20a9cb87118e29144aa413b9c120c1a097cb21065503ee300854081e321cc3b187ef0c462be2077c7e909a5038618a89c1080900ce0198b8a81b31fbc41a84bc809703745f34033809600cc2868b8711ce287406c8b0314822e0206dcf31069902761d8887c80ff2b3c556862a80f72e1c5c18b8110e629045d44055970621cc34e403380f6012c50e8033170e239c09d84e314822e0201ccb250d1100ce0258b8300f6054c0198b8f11e6) (ReplayFast.packedGroup 6 0x1da40ec40cd970e3b4c06b866880b7016c5c784651721016e5c1845f124e2e3434980cd108e21045c8847108e615645bf8b811716012c51e8b5316ae21fc02d80c5019e1cdc08b8cb90e3a2b9c1148a79167a242c4e9867880b701846fa86fd1b760bfc70086ff172211cc23885591a3e24042da8dc50de225d469a8b8116fe25445fb8c2916420cac3498b831082012c4938b8d171628f443f87930516117c066807d1da62e1c2558b5716a63cf47ef8fb102c215fc6258b3d1c121b5c36d8a9f1dbe1c2c4a381c912162b9c2f28bb919722254258822902ee19b430f8583000a095c02d8795146626940fc8a650fea2a5455141f981c6251463785bb1b522b441338edb12da29ba0e4c9d30cf105865c8847308e21a4c5c188410ab22dfc0258927171a2e2c5c08a3d10fe1e4c145845f019a01f45c389d5117e08a439a8abd06662d2203ec04b170228f443f879300f903362328b90816b017428387ab03ed02963158c390c5d0256762838c80c3211c030407d971e2bbc12d88c7112901860308b7f0192031c2ab8b9080c321245c58b91170228f42328b8f0392117c4938b8d0d2602d40bb8b8b0392117c4938b8d051a0a2c3498465171e2e0403e874f144a288450d8a27019a11243998b8300c22e242328b8f08e6117c5c68507014a0e4c013836e80c30584437887900c2116c261850d170e231c354857f04a22c7412b855700b6009c01281f9012a1da20b0cb81147a21fc5ab844e819b2e2c03e8a25144e1d3c5c0868b08ca07244938b8d05161a4c4208b57140a281c5a48b81147a21fc5c7845f0a0e130c0b0850d1706012c5dc822917022e2c33b8a3d0e2203342ed821c82c32e0451e887f171e2e1c25688c70c5217f4354889517a6087459e86250002242c4b3835c816b21045a98b5710fe2d242838b3f197218a44d74061970221cc5c1817700c2217413d407d97162e0434581c9051a01f42328b8f0e66249c5c6844908e611c45c0855910ae1a4c4308b8b147a05dc22f828d051621045a98b57089e141c1c98027076e155a03ec07d0a0e13bc26a407d8d2611945c7817708be249c5c6828b00fa01740138557163a15fc1f386a9118e22fc5c3884117c61d6c286843080fb11cc238855910ae1a4c5c08861147a11945c7845f124e2e34145807d17022e3c46388c5117e2e1c10e8a0110e62ee4101407d80fa1e4c05883e5140101f65c08a3d08ca2e3c22f8927171a0a341458693050a1aa42bf8b43167a22541288b1d04ae155c02d822b004a28cc10e809f019623bc4208b5302c22e1c3128a010dca1b9c5dc8565000a02d42bd84ef00fa250c10f81650b8607f21f3cab3156221045f143e590e6012a101c5fb17c507f61e18b88816b2e3439587e28163306c5c340a5971a11945c7844917061c8c0bb845f0a0e2a2426a839303fa13c40588027040618b431785570aaa0bf40268b1d07ce0f942b8856b014a02d45cd444f97062e3c4148b81171e280402e844f063a2f8c24488bf112920a65c388c70c520c8c3548895000a15fc221825104ae017402d876903f11fae36c84ab0db514963168b2d173913264448b8084d32e3459b8b79112e16520e4c1c908ca2e420e4cb8100562e3c22f8b8b1722155c19f869305160a3449384c900ae0ccc0a98b87118e01340278a3d171a21045a98b5710fe18a43f5817703ee01743ea831d095a10d458e82591532242c2928829039209a23f5cb8f10fe18a45c08493167e2cf4572890b13a61892030c04d009e015c0fe802d163a0964292807d00c2196c4b183e4872729ec22487ea871b09d47874059871a0e4c02c492b91ae11fa412cbf717650226044802b043517765b585dd1049249e4c18459172101ee5c38b830c0201ea491ca81170518fe31f827c91f3141c26c478580861e140e8468b8c721a2a448c3b30f0d217e2e7804303a1214e2838890909b36f45c18b7f1a3e25445db46af88ca1aba406cb11196d1e5e053872d970221cc348825a8297051c0a5881a8b8713bc1998b968223150418e8111045110ee76d8c6f08763ba22e0c4ef04021af221ac58f03361982209c5030a0e104c3f788ef086915a65c7850308ca170a0f4c5c103d2019a23bc57308ed13a60d5833911c90f065c086911482150209bc4e5078102ce274856881372e0c2fa87bf0789014e064803500a50126024809b026e02cc6384435886a2e1a37dc19d05d51abe27786ae8df328cc35346af866624f203bc08d00ed1a8627783c711f1189e4ad84088bb717ec35045b78cd616dc04780f28ba3029c129452f9e1e3c9439286f70e721be4396452b8b1e254c13f8395101910ee6378b0f12c23b9a036c52b00da2b6220dcb911826161a0e4c39d0d5e196a09cca2b0bb62b5c183411d972211644c140e5922203945c88459130503964ab895b16fe108c5c58683171a22d45a980e50a5e04740e4862b165610ec09c85d10df6101c38e81790af22e0209ccb8d116a255c5bf842317161a0c4ad8b5301ca14bc31585550392239c08e8b911456106c426899b080e2944271813908ca189a37dcb7f0c821bec13e46279256249a297cb8d12ae2dfc2118b8b0d06256c5a980e50a5e2e2c4738a2b172215bc271892d171a0ec41dd83bd08be22d4057862713c61d24093863b080e1e6c0a3822b0f2e28da297c45f0fed)) (q (ReplayFast.packedGroup 6 0x39613885b5058a19bc7018dff0ede002c37f87091efa2e3435689c90e4609ec6148362803f2e445c68b8b0efa2dfc5108f3d1fbe2e0c2bc85c5095e039421188e7108e212441c8985027219cc1b8801f043a090427780570aee3b4433189b5115e2a5441783491e1224042da82c5156e380c52c8dff1c2e17245c1800b0dfe2e3445a8f7d1f622d4c5bf868314560c8c5c688b5054220e43b5898f16c90c8e7198bfb06561c3c23d87150dee32745418f351e462f1c7798edf153e30ec614809106ce185c48e80b885f323cc5c442dd970609045c3428396fe28845c688570f5219144868b370f26177c34484ef164909ee6de8b831b5224aa12bcedf12bd093e1998b48848314341998430847f0ccc5a4422388be05dc24d86a4843f15dc1288c92840715942cd845483ff16845c041fd849215041b484b883f7150430f87930b3615fc4ea41f788ee2e42058c28d05160a145c881f715e602c45c181fb067e2c4a0fdc955170107de5c7846708ee2e2c5bf83b1076a2e24510826d0195057e0af8b9083b32e442b98474813b02745c841c997220ebc6028474816302c45bf80c90516107a0e3cb8b08ea14cc5c48987160502c65c08b8b17220efc1d783b11712288438d8b1280b717dc313402d972200b402d857708e9016e349805b17160a3401683e10a0e0764286828b03ee2e3c42081c7140e20e44938b8d0162032420f40b1970e231c5c08a3d16fe02c40e441f9970e2e0407385f70222197a0e3cb9103b200b45c0828b0aee11d42998b8915922dfc06481c70d9d07de28283e083b300b4146828b0d262e0c5c88b8b170221cc1f081d90aea140c5c3825b0c02194c2cd841283b32e3c57980f1970228f45c18873170e054c12d860111e223bc32980f111fa08720e4cb89170228f44bb887f045202bc551416192ee05845c4418b971e22fc5b3818b05b9071e0b783f904a102567698a9f1dbe1c2c4a3847b178e3c8c39286f70e723cd45418a0f1f2e3ea42d9848d001211741a88fa51f2a3e0c23c8f31012a3c7a0cdc8570c7d05864c9887c82bf0ccc25041019716289457840a197061cd402a405b80b62e1c0168af280b700b402d8b7f01920a3414583e10a0e107c05040b5970218040f788a30b0902865c088491621016e016805b0aaa294202dc05b01422e2a02dc02d00fa2e2402d826d0445028605a805b171e231c4938b8d156600b45c880a115de1cd45dc8b1714ba11d45be8223171102d602d8b8f118e249c5c68b8b016a02845c787350d3902d64c880bf018a00b44938b8d0d2615fc23a8b89144227844238bba8143016c5c1802d014200b45c8857708e902865c4882b044501f65c8857508e901be17e84ce80c31b3c0b787b080b72e1c016828d09de130202bc73300dd00b65c08b9108e211cc2ac8b8b16fe00b402b805b005a15fc223405b97122b2442089d31419015e5c88465171e249c5c68057156611c4239855917022dfc349828b08be016c016857f18962e2c0308b9108e211cc2ac8b8116fe016c016857f088e141c5c48ac9067e10c2030cb45112a2cfc0b08b870bfa28cc0308b8b1592211c0458b7c80c3111c5c44057972211c4239855917022dfc349828b051a249c22f805b08ca00b45c58a3d1082015c03e80a10a0e02d403086e30206057a030c28d0d26249c5c6845f00b62e44232847108e615645bf8b8f005a0a2c2bf884117022e2c51e887f00ae018403e80a11686071c564869f020224d40cd82f90c26229a0e3c447171102865c6887f00c201745c7857f1896225459f891502ee08a412b81ff000a09843b4407d972211c4239855917022dfc349828b124e2e3422f805b08ca2e3c4208b8b147a21fc02b806100ba2ac43c983230aca040c5c3850d02be2802030cb8f00961eac3d38793167d015e016869317022e2c51e89d30c3d00b6349828b051a249c5c6845f1722119423884730ab22dfc5c5805700c22e1c03e80a10a0e210401640a1971e2e1c4638b81147a2dfc3ea865f0e8a1aa4088861d106221e4416886480fb11945c78b87118e2e3422f8ab30926275435481770a0e07dc01383b70aad00b65c78a4d00fa0c8c0538005005a29e2030c05b0a1a0ccc5a4402d82ee00b45af4059843a12ec37c405790822e045c8847108e62e2c51e855916fe11945c7805b08be249c5c6828d05161a4c43f81c9172211c4239855916fe11945c7805b08be249c5c6828b02c229e402b83231566124a02bc05b0a1a1a4c5c08b9108e211cc5c58a3d0ab22dfc43f805d05160a344938b8d08be119453c81d905160a344938b8d08be016c5c8846508e211cc2ac8b7f17022e3c030828515661a6c05a8059045604042ab8ac900ae01345c48553047e093c2c340599722119422f8b8f124e2e3455986a505160a3402d869b08e211cc2ac8b810f5601845bf850d00ba07ec46280dd050a0be41b288f701422e44232845f171e249c5c68ab30d4a0ccc5c880610aa6092c02d850d08ca2e3c1428059050502865c48ac9067e1d4c23184d50506120c27f84ed038e028421c824083b31594114804b0206057c0fb41c9970e231c2fb87930d4a1aa40bb80b482c301740bb87a71401057e0b08061172211cc2a9828502be2d220b0cb8910721aca0afc02b01121de4026824f047d035e3d587a7167d007e011801f02be) (ReplayFast.packedGroup 6 0x1ab40b2804500d902565c788bd1da62e1c0b6818101da2e442bb827116fe254468f85b5035a1bc45c58b8d0aaa161c58483b517120fb45ab8b2b012a039475e4089805a2e4409c847308e234d4138855916fe2e044a88d1f0b6a06b437882c51c0625d47048465171e00e43498873104e249c5c687931f622e2c22f801f1e360a34145828510b6032c75e81c903b207ec3c586b30dca1b9c044816d16ae1332044c927005a04e422f8b9108ca2e3c23884730ab22dfc01c8693170221cc4138b8d0f263c6c00f8d351a3e3ec4704827112a216d40d686f1058a380c4ba828505160a340658ebd039207643ac87830aee2e2c11487350c96099412a804f0f2e02245c382e5169107ee5c88577115e2e220eccb910aee111c2ca8b88839309c42da82c5001625440d686f11c061bfc3848b910aee2e3c5c6872b0e4e2da41148b2102fa22f453e8ee9170e3b4c38685e717ee0252065cb910aee2dfc5c58b8d085e2b5c2238b890c76165439080ca82eb2e445c682830e522e2434483b106bd03962f282710b6a0b145bf89511a3e06b43788e031bfe1dbc6d4800b0dfe3cf45c58b8f1fbe3df40c0816d049a3cb40ba8c2901ca2c841958b530e1e11ec38a86f7193a2a0c79a8f23178e3bcc76f8a9f08fe067e6e78dd10f9a1f4c5ce417596fe2e2c5128b91171a215c14184491712032c1d886390b0e1a142aa8169923a18aa065cb8b144a12ec33e8169019502e65c68617017104e609c8af3170d04e65c58139171e00e400f869315de22f40ba8941170221cc424854117562034199886a82eb0a34145828502ea067c5bf8b8b077e072453480ca833f007c09c8b8f117a00e4577828d0d262e0443986010cba15040888735033621245c0860110e62e2c03d87b904121f9a0cdc7590b5905d619f8b1282732e44146828b050a119c23b81d916fe2e245c5856f144209b4065403d840a00f42bd41219bea12ac2dd40e781a204e201ccb83051600e45bf80c9018e2e442ab841e80732e2c01c82dc8117191435d4039972200e45c1801f005a249c146828b0d260a1445e88c30242007c4998ed1126200e430a866f01ce022c7c78b91005a249c7be8b8d0d260ebc2bb847308e2161c2ac88e71d7a36f417f800b1c061bfc69a8b81109a37fc3b787091e7a2e0c5c8857711ce3af47d88fdf0a3621043f28e09101612ac5ae8b2114fa22bc1168b891e1237d45d98b288243048422f847308e2156407b88f31711048607383ae81ef2e045c68a210196211c424884110722d4c5ab89850f3e18a447f805702f230b42fe86730b3a03dc277824110be10240b28595033e0bcc570851705f5039e0458f8f1fbe2e444938b8d0072146c6de82ff00162e0c00f802d1efa0a341458693050a30141dd83b117163cf45c48f090c2a0ed4510866f0196380c7d88847108220e437f80e705160a145c88b8b076a0a341d88b891442032c00f893305b9039e5c38ed1160622f44988ebd0fca2e0469a856d095638244ba880b04a21c24132816f0ab221345ae8b2114fa2ca436d86d71bea2cdc32282ac81632e2420583ff05e9022e5c1828d1722141423283e080730a2c146801f062a2e3c5c184a3170605d40278a8b004e105200fc01f171e02c42328b90803f007c06480b1018e155c5c84025867e0ccc4aa401f803e02c44938b8d05161a4c5bf808b170e093c5bf8b910162119400f845f170221cc3498827124e2e347d8828b011601c43c980e71d7a0a3414285070986115c0bb87370e6a07ec1db82290bf6155c4588025107200e45bf8b8b1d7a28940bc80cb080a295425e403997122c242aa89c90071039e349828b124e00b478d80b108be007c5c68b7f01162e442328b8110e6209c7d880710f263b4c5c389511a3e34d407385070a1a115c6dd8bf70e6a07ec11487951ba209c42da82c50016347c5bf8951035a1bc470186ff12ea1c245cf870f1c122d745908a7d1dbe3bcc38989d50afe3cf47c78b8d0a363df47ef86d11db63b143f58da9088e2e242ff8b370129039e5bf86930516249c058801f171a022c1278b86812b3f7c2f28f3d1efa30a40728b2108f629f476f8ef3178e3c8c39286f7115e32741608b8880e32e1c5bf8b8110e600b44938f7d171a0a2c34982490dc2123c22a821f014e15dc12a8071012a215c0cd8999079210b419981fd098614f204acb7f17021b8422a81211e5a15dc439848f08ca3e3c68f851b1e36025441c827c812b34d413885b5058a002c5c08951035a1bc470186ff12ea38245b48b21065637d408f8e1f1e7a2e1c75e833303fa0394286882501290396784844681172e04439882708be1104053808b0932126c128408b970218042a0879315de07ec22b401f972215dc058845f17022e44232847308e21564142869305160a34493802d1e362e2c79e82dd05f22dfc51088390f3e21045ab8b8d16a618a47d88f8f1a3e34d4426801f1d7a211c424808b1a6a09c42da82c50cde380c6ff876f00161bfc3848b8112a23f7c5c88b83171a146c78d8f7d00ae15dc64488ff115e039c4598f090a22039459b8c29164229f4386847b0bce3b440b5825681172e0c5c6877d1702117c349827b08be08bc4c2808b0112166c22b8507086109ee5be821d185a17f42e780f705f609042778659086a217c193816505e6165209cc0dd17e9))))) (q (q (q (ReplayFast.packedGroup 6 0xbd615382f488832fec3a1428d851a1d0a217ce0312e908361068da9132e0b14217870912ea36a44cb82c51c062adc1388d34841b083416285b504e234d2106c20d088210bc22287091c6a0a64701845708a5118e13885b488af2e2c0da82a30fae2e04520801e88a70ab43f085b4889f380c6ff876e888338cc2178444853338242558044841b08344cb82c51a6a09c414c84231c0625d43844433983e00743ed85dc841b36a410685b5058a002c2198241170d10ce1568e030dfe25d4384442f9c12002c2558704885b029c37486788847002c70186fe841b09c469a420b98ba082c1068c8085bb2e0c3b18b8310e623f20c1c4ef05b9041e5c1840d0e6e1ac4083818283bf21b40ef442197062bbc57e860b0451107e046855313590f465c583d107be138a20ac6831715104e2a9854f171222ac5c6440b970a1fbc19043ff867e191a1f6cb37182d0f9e5c58a3d09c50f26348806c80fb01f45c843b5986a186213ac8d71705053613a887718dd051e0a3814d0b290e4e52b8b90871b154c232853e854b31bc5e58ba50e81086621982b9054907c65c0875b10e208a20f5c2a10af5077e10c81f103d6077c3de88510d6d0dce0ce892e86e32acc445436797162904245436588e62f821b1c2b10ab90d7e64b8b8086bb0a4c25f409196fe1a0c0484359971a1c8c3d141ed971a2b5c2eb41e583da07940e682190da625c21a6cf2b13e63cb20c7cfb117223f7c1f18c9d08b2063a1a4c333113101f6232807c868b3b4c5c385e50e1d0cbe29480ca864f153c210432389fa138217dcb8904220bf429b42f991da19f217ac1a705210b763f484d485832bbc5c742ad970636ec3068132851b25d45fd428b971a268c0e889b716c90a165bf868301690a0e62b8b8284fb13ec2808b9a84f729045c04027804e2bca134cbf70dad009e5c88269004e141c1998b4884d32dfc06480c70aad009e1208b9108e211cc2ac8d1f120216d469a8b8112a206b43788bf7003e2e2c5c188731e7a3ec422f8027005a249c349884910722d4c5018a0b04f6007c5c8847108e62e2c5058a0316a620e442482410ab2347c48085b51a6a2e044a881ad0de22fdc22f8027171e249c146828505161a4c13e82ad0f3e28d45218b8310e62e3459b864507e6024408488630d8e09a41e284c5027a1dfc0bb822905061e1c00281870b8614a2156cdf5185212ac36d8e090dad09f64798b8884f709ec5208a3514862e3c5c6879f04fa19141f9810910c61b1c13483c5027a06fc114890b116627d41f6427d9b760bfc0058e030dfe37fc3b78ed317063f7c5c78f7d1e3630a44798b211e120cac54f82051dbe11ec4a38bc71e460d643928bb50dee0dc464e8a831e6a162c13e851084f709ec5c4427d996a0b8a13dcb9107621fd212bc5770762313201cc01700222e44236839a804f009c14683330a061342013c039005a0c4400f843d09322e0458d8027003e29045c540398666140c01c828d09a1082607680e917da08245c1424d970e231c5778ab4844b2e241dc877682e311bc0b8421f8a9e114c29d42058e161c345d28ede83fb16fc5c041fb92020d2a0ecc4ef125d07264278606830329f43878edf08f616320becb8902f206320bac179006505be10487b882db2c3461d413998ca2e1a099cdc518f103de0bc8b0281cb348411c40a5814a2e32071c45f08ca2752066cb8902660bbc2db40cb90162ec205acc0316fd02c622f83ae812b2b145c64089971a296c19740718a0e2d22036cb8510e61292026ca211799011670a8e2a80572e3c5c88465013a00aa01ecb871da21714643402b97222e3c2328b85005606ec0de839a80572e445c78465005613bc269402b97222e145c78b8b007a141434a833f0a062e1c2838b8908ca15cc0158a51008a28845bf828f05922e0412d8a410c02293c05387fb02fa044402681770cae0894129404d887e17bc3e487e6805700ac5c88465073501165c88b8f171611dc1da86950a062e1c3238a41170100f65c88b8f08ca0f8201ccb81003e00e45208b8a807300b45c7801f087a2e1c188857d1636009e5c3846915160cec01382e0803f00e45c8813908e611c45c088730ab211945c786931f62007c07d8070803f2e4409c847108e615645bf80390d262e044398827008a08a41258a311a6a09c42da82c50016254468f81ad0de2380c37f89751c1202243ce8b5d16420cac6d4802d0aee11945c78927171a1e4c7d88f3d1716146c7c7845f1fbe3c6c7be828d050a01b401c8b91027211945c7847108e615645bf8693170221cc413804504521cd41258089005a15dc4938b8b08be007c18a828d05160a144618aef0c021e5c42489230f7202d401e8209169215ec19f802b012a0b0c0da8251053605bc02683c6812b0d1407b8399016101b65c38ed30bca09043878dbb012a1fac46a8487153e03345c48f091dbe1c4c1a683731d8e01b475e4095970e17947698da9172215dc7d88b7f12a2347c5c78fdf170e09046dd87eb153e3b7c77980e3176a2514036c175024101165c8813908e611c469a82710b6a0b14005855916fe2e044a88d1f035a1bc470186ff12ea3824044879d16ba2c84195801f02fa3ba42328b8f117a3b4c3878b8702da0014016857700721a4c4398827124e2e343c98fb108be3c6c146828b050a13bc1208dbb012a) (q (ReplayFast.packedGroup 6 0x6060ce84c682fb2e2c4bb83e6829f00bc0ce84c6826305e416b411f9e1202c2082cb8d14ba0d62081cc9b0b9103fe1528f0e81eb371427d40df9c12172a058c4b109262fec0c0408b971a2cdc45589c8805f2e445c5814f170e00bc5208b80805f19740a780b1037203fc5c38b8b0d0628840818645171e215c02e85770a462e3459b877d169e03d419f8a11020a08bc16d80a7170218d435f86110116010c405802f07660ec43948c1c805f2e3440585330766155c0b2872b09de037c0174105926224d407f8b8f0efa2d3c59b86831442040c322810510ae2df440c879b02620d8408f881a81eb2e2c51086450d06215c0ec8647130a1edc29c823509de0a14118876a81632e1c5c78b8b0d0628842918b8d0efa02c45a785fd170102c65c586831442148c5c685770c8a041442b819d076a007c161829b054602d407a80b10d06191442b8105076a0674161829b054602d407a83f30aee05f416d86bf170105f60be8b7c8163076432380b1071e05e2291c4590a4607643ba414f8a1a0ccc218411f829e08a408f465d971223ca32cc2c3005a0a6a0acc45902b1195e62d849a820b20ec08241cb83963052327cc6f090510665c688b50831192e0f3860289173b14245420791762e32031cb891dce0e9c2c88341040e018a2e5cc5b0b95153662d8c9a82b305642a644419bfa110231fc50d086104160828b8a891711dc245456b989e15aa2eec7390bb914be5c48f0b0a5d131e23284c688bb116447141d98726191a0bec79b071d041622e8a210592067441f824117222e1c0ec8b8f17021b342fe82db0aee05f45c6877d0f360e3c10e4103820a040c04544d78a0a135a142c03f00860a1222ecb8908ba0ec45c846398472155a316c45f174118ae394868888bb1fd45c4435188ba3ec41a8462994ba1242313ce35004e38ca13bcb89119209da312cb7f0eaa1dc410d4623878e03ba193c327172107f643981fc8c3b19fc42d85cf0d7512fe06080c3097d046e0c3811b0451186e22c846518862e3230ace0909561cfa309c80110061d22301c5e518bd177e25584028bb7183462d85da8bbb284c30d45db9c6638242e5ce110b9312ac59d45c38bc63c6c78f45bf90de2e0212ac08d11b9033e16482548117215c04540c5818a03043cd80ce8b733b1c2dc45bb8ade14ca2dbc74f0c8d16d62178c4f14c22f3a0dcc1b90dd62e0a097cb810c0204bc0fe45ad970219d42b644a5894a2e122d3c19d09de1e3a2d0cc890bca2e1a2cec3130afa11fa2c6c3ed055a36a224ccdbb0931122e62f848b0afb2e9476d456b8e0223622afc1a705420a6a2aecb7f0cea2b3216bc4bb05ae08722adcb8310e61d643044031837a00c229fcb8d0e562ccc56a809487db0fb463c8a7f159607ea29dcc4f0e01145e55987930796190c276450196ee269462744fd970234d44a8899489f7235c63c44f191ae313a03ac7e700ea26ca276cb89166e19aa270c5050f31129642d84a484df276c65a826e871b0ec41c6405597061d9402a44c385fa025225fc67b10b6169a25ec027053512e630388de896311a44ba438d8aea0e32256c3bb077a25ec1e68283170912765c8849d08be00e40fb83e1077a1fa2096cb91007207dc1f083bd07990496092812d1695128e132864a893b12742818b87171629045c0449d8a0a2e0c54b849d004a2e0224ec50508be2e0c2818a91093a2a5c5c58ab50f3608bc5c882d3077603be27780ee8937382425584419c220dda03dcb810d2201ea0bec459150a0efc38d40e582fa36ec00580e51c6611040be8dbb093234d2220c46d088109c61388c7914fe2b2c630417d82fa0ccc28684308933118c6e28a7f055a36a4630431f863e2e2213ac42318b636a43068274863f22d459b831f03190a3637e828c8927114c23484418dfe25d422041f183e22e0a0d6c4630359122e77a8bc689073bd45e4447f9dea1c4a23ccef31791081654f820488ef2a7c770446f94fa081217fc2ff1c0111b617f8e0280170bfc00542c5858a3802234c2c51c05114e162800a889f180c36a442f8c061b5a211c6031bfd0fb648085ca879324042da427184e2172a083c107171d02ce0598b8c81ef03dc5c541f981ba07e21b8c55b170904ee311855e822f193c09d40cf819e045a1b2c3ed17110d2e1e48b84868f29741b842f983460d92026c04d1715087e10f8b90856b05943c24293969a2e42029c33500a5079638181e484732e442bb83bd0b0d08ce16480a70c41015e52e805682fb05f40728e33120216d4162842e82fb2e2c1068ebd1722039461a8b8711ce2e0469a8a4104e216d45c3866f156e0ab443985c7033a156c0ec8139171d03960728027003e24845c540e581ca2e2a097c541101903965c8820d1d7a03940be81a7111a2e0c424884b17220cfc1998b87025e01ea0bec94b16262e3c22c83171712154c584407b80f62e02097c50715de0a4c1f040e581ca09c469a40e5807e0ad45c681a7054e26cc119888d1b760bfc55b84231b520d2c5c188411096083475e8b8101ca0d1c0798b8106660d1c5c3845301f903964a580e5170236ec6d4834b156e2e0c4a5817d1a4208e47048b5c81cb04bc0be80e5089d05f65c18b8f08920be4479817c88af23ac4c686a6885f108c21744339b8a10cc63c44538dd22eaa146c6ff051910be3a1842f17f5) (ReplayFast.packedGroup 6 0x2e04142869100de2e2c5c0869110aa1d74318861902ee0b241db406f875a1d7c13f86190f162d4c2df836112ca06540378352875b2e44000821c87172024261822486c31cbc292421589de00fc0ce8201170e02c44638a3917220cfc3c6882f0c5a08544d4865f12ca22b44b382fd170214fc348834b149a04443298b4516f906565c081950b3e19442cb434b970221bc39781cb0d5100062158b8717161df44c6800104a902465bf8a2101210c3632f81890b250b6e48d801e81632e2c05882c3036a2e0416d8b871482007c49f42db858606d4013893e85b32e343c9862b080d0ae65c3865f18a20e2a082c10514a5080601782da82d71bb43644151814e1cb2058c0b1172205441dd83bd023d05465c884650fed047e1e684c6820b15bc2bc40b1816223cc5c440b19716047c5c78b8d17221e840588b4f04560b641de83990aae054411a8a50816334d423180b10bce2e1c5c7811f171a3ec43d083171d7a3b4459b8b910aee2e0428d872b1efa04140728f8f10aa3f7c719834b1b7a371427d84b117f611bc5ad820104560ae41d88f3d1e1211ec1b087b7043a0ed402b82c902d6257a15ccb91023e2e345c78201090208ac05885e717022e1c52087a10d221fdc22f8b37172215dc39588550a7208b41b0880b043a1f9415c849085b32e442bb88330b0e155c051822d10150ae61648b9884032e441008b910aee155c11c80a3045a202a100c7f70732054411a8a50823f2e4422c8577084902c65c8819d016213bc49740b1816223cc5c440b1833a2e440828b8b01620bf408f8105033a12d208fc43104220e4c16c40b1820a06745c78b81075a13bc1208b91171a12041868ebd1f622e2c79e8ed1007e30bc59b851b1efa3e3c6d489971fbe38cc78d811f067e2844503862d086213fc467850b057234d413883e71e12049c2d080b0823f2e2c082819d171e2e041d684ef04822e445c68481061a3af45c38fb114823cf4768803f185e2cdc28d8f7d1f1e36a44cb8fdf1c663c6c204811f033a12d4082411f8c5a10c427f88cf0a160ae469a820104e23b9c10a811e896b13bc5eb839f04720f1a15ccf2b1e5a235464082b905150c365c68b871716290401f8b37116a239c2048911050e0252100c03f061a080435e4481829e0b6a1d6c4f502090e3e0a782da85b32f5c29c4105820a2e2a0cdc735033504ae5c68b3716f21e4c32a4105972204145c78465098e13840db839a820b2e441208b8716fe215c0958105145a15dc16c8b8d0e5611244798b89166e1df410e8b4f06c10b665bf86830a622e2451082d8820b2dfc7ef82410d06347c1e488571c6636a446b819d07da0e3c5c6851b0962124c5fd88f317123c2451083f30c8a04240828ebd1f62131c79e8f8f096a037c18c438f833a04ac1208b8708b2139c2bb879709b207bc0f98250825709045c38b7f0d06215c095814f05262e3439588f3171228843228b370efa12fc5a783b30aee202c1b08b81014e1edc10e879b1482187c164838e868708743db8a2885b3148c51f412b8792114c6de8dc50a9211a437f82411da22dfc34188571c663c6c6d488d7033a07ec62d876f17f60cac0958ebd09de11bc4798b891e1228841f9864508f604245ab8b531fbe3ec4497848105263cf406f83ac825706741208b8716fe1a0c42b8a2511ce23cc5c483f30c8a0244084810508b2139c22e84d9029e244c1a1840914160842082cb7f171219145128b8d020a0d940958792820b2e345bf8b89031a191408282d88c6b3c6c31a463f8752159231ac74b0afa3c8a2eecf1b0e321c5479184871e12122a2bec4790afa120a2c5c58b069a18d225aced11d8a3b6c78d846f16b6172c23d8f231efa3c6c38c86f70da23df45c6801b089612d42ee4635996a25aa2eec6050bb9172e7688b8703ce0f6a14dce1108460a6c62d45179d8e3b6c0a6451586122f6a132ce1f04ca3872011c02300421642225c0d101ba168221dc0eb01da168200dc019003616420eecec50db210ec0ee43ad96b6122c7628f231db61c941d643db98be0c2424542db80c22e42113c5fb0acd077623d848b0e2e1bdc11341c995063f7c44940b988ca1a82030cb8b00c22e042fb8241170d01860e480b905b60d645c38b810bfa308c3008dbd00c215dc239845f06b22e1c3be8b4f0d222cdc5bf803f050a077410e87230786112c42a87b70c9a0f6c30c817704520b24321889088971c8c1e48dc511ae31e42588b7f050a38cc5fd819d08e6116422f8da903f6037c2258f1b12ee14541e38bd70471145659b843107ce084417e85170d59112e7ef83591da23af47628edb16fe03942378b5b0b3a067422c846508e6146c7d8844b078e2f5c11c444b87ce3c242458f230e4a3cf41d6cf7d1f1e1b4437b8ee71dd232741d68c7c87cf2c241ee89a883bb06742778b37045e1b041e380a70862077435e88590e560d820eec1dd0a290d8631e86c107663162030cba1067201821acc3330c7d0b6e5c7850508ca04b214dc8a1028907265c488f283030d0477340b9817209045c385f7170102e65c582db053602e422c83bf0af22e0205cc29b03022e3c16d835917021df445a8b370af217f40bc80b9169e2d4c5ab8723020a2b3c3c98643024a2d2c0e4881a86b315dc45742db84822e1a16bc43d05990a6e5c483b10aee112a142c01f0ec1))) (q (q (ReplayFast.packedGroup 6 0x1e5c08d8b5316ae000c5ab8b53170e1e5c5c8857709562e3c28d8aef1f1e3c6c768886d019e2104130825f1c66164459d85cb05ee0cbc0e48ebd155a2b3c4ac858b04cd000e2258b8315de3cac7968bf90b160fc41f7800305ce1cd428c444b8392172c3808434823710045bf8b8b14422e442bb88f317062e1c5c78aef082a1fcc5c0807b0c0221cc58882dd148223c45be817901ce046a21acb811a6a2544134432f971e146c7c78f1b0b9607245a9850e8007000c2fc832e809b2e2c341804c87b73b445c38bfb16b60f6c1328b3a88672e34149442f8b163742212c22f01dd10666fa864904ee3cac79688d51e3e27f45e784191e1d108e28b8f0e8833185428b440797062bbc04b411b8c76046a18dcb830e6a0c6a200c8f3171109f62558e091bea347c5bf861516ee230421785b501d616aa0c0c55104fa136201eced11db62e1c01e84b282071724081893b03010c067688b870a2a0c021f3c0970ad90f761e4858c876f11b44ba43b58a2219221d6c47108e60c0a1d1cfa908d5011670484b1086601121a1cb930a360d0a1cbc6050c910e3e0ac8648871706d426342f783ce3b142ee8edb0dee31bc39c863505ed0d8623c83610af90dbe189859d06c3171453743438e720d0a000cb9100022e3422c878d06721002194cfb1065104ce46b813286a707f4004434b9e3e112c62240a591ae02921a3c2c90321072638a86490dee07221a1c2151f520ca6194800885ef085454182f700110ca62d981fc85ef291c0fe42d99da22e1c387830908dd0b2e507873a850b3c9479b427f9e461c6213bcf231e6d09be229870484ab1bf4382422588a61bfa005c00b0dfd08567ef86dc84033f7c37941fd9fbe1b7a097c12f170507a622f861a83bb06e425641d593ae09ba059c4e50165016e02d8b86839707f45c041b184aa2e220d6c14f0651065625f8b7e83230ed45c24031867a00c20c0c14f089d05f61a38b8c80a7003402941598c96172a0a7c3ed084504a633d8342814b06b463c406388f61c5a030c95b05b100060008b8b01622e440ce806308ae2e04030850d05ee02944bb8a1d0e620e5c1998b63083102964798b8880c302c45c58061170228f40ce8b91186a2d4c5c388e7118e102441089570e5e244448483e108be1164052406397162e4400080b1171e1194415806317122e0450e817c80c301845c8406f970228f457c406380fa2e3a000cb9100022e3c2638001171e11940d881b70d9d01860a78060800309045c8819d09de24bc0008da9132e34d4138846912ea2e040948f8f00de2e242158f0b09de00fc0ce88d701622e1c4638b8b14723b447ef8b910a363af41068f3d16a63ec41c781591042255426a879907c236f419c845918c20dbc7be8657050a11bc719847b01be3b142458edb0a5e170435e877918de15c4031415997021a44277819d170e231c51c833f16fa1fc4417862d0ca6197c526896712ca0d2a094c00108920b2c0378da901622e1c5c58a3917223cf461a8b531f620e3c4cb846912ea11246de82451f1e2e242158f0b007e067446b8ed11fbe2e4428d8ebd041a02c469a8c610cae11bc23d812906720f1c0ac8f7d050a38cc06f8ec509163b6c2978225030231ba094ca5d09de2e1c46387f1105e22b45a2865f032a259c1a5811080df13bc0ce8b9100de141423284d880df2e045c58b870efa02c400084ef033a231c3988191000236a44cb8449059611a44ba8dbd0e4629740948f09033a02c45c58b91071e3ec45a98c351c123e3c2f18977166e13bc01f88d7170e231c51c8ed11fbe146c75e820d1e7a34d4630865708de072c3918a5d16a630d40588977166e13bc0ce8b87118e28e45c8833f140e1e34218882f05f6084432f8b450c860bf403741cb89c601341c886610b1e2864690872f11f211641e18f7d0d5a0bf414288e11c660e8c06f8c6b03b906462b38b7d177a12d4417412981621cc40ce8b8b17220e3c5a98c35170e1df44bb8b3709de00fc4638a39085606443918a5d085606740588b8b17220e3c5a98c3512ee2cdc2778b87118e28e40e5872314ba2d4c61a80b112ee2cdc277819d170e231c51c8b91067e281c3c6881f105e0bf432f8b45025201ba0e5c4e30cc2163c50c89a70e5e23e422c86ac8323159c5be822b177a138c330882102b223e450c89a70f32117c2bb836f0e5e1ab42c383dd03aa2382037c6ad0b3e1cba000cb9100021414232812c80032e1c5c580b1118e28e45c88201033a01bc3ee87df16fa20843cc843107c20ce41e3845f08b22e1c4638b8b14721f743ef8b7d0cc21cac5c88b810d2200045c58b810d221f743ef8b7d0e5628e43be8567108620ec13f87d90f161652000cb8908560dbc000875f04fe1e2c1c54001972200045a7406f89de00fc0ce8201170e2e2c39588550162231c51c8b9100de06741008b871716215405888c714722e444bb877d032213bc0ce8201170e1cac05888c714722e4419f88f110561e34417862d0786197c3be8977166e13bc395885514722e043488b570ace2d14088819510de133417e89a903d227a44b4827716e106464108661086a138c3cc843107c2064450f83c7045e0a143db83b50592231c51c8b9117021a44437872f0396088c1db406f971210ac10a88210cc2163c21a879908620f845758339078e117c22c836f045e) (ReplayFast.packedGroup 6 0x17541f980b5159a1e4c0eb845f078611342b288df15aa2b443b9873511d20e34411888483af2e245bf8a21077e1c6c589417b854205ec058894c82f723cc68f83c916fe2e044a88d35014a11a44ba826f095638246d4847906ee0cac15081a709de15dc1c28b8d0a363df45c58f1b17123c245108645166e091c2328f8f02f62e1c7698345049e142417d856f0b0e152c11a82371286075c2ab820b0d9617a43138f3d05aa2cec1c7417b88be2e3459b8b7f0c8a28845c182a1034e13bc5c08677070a1804577817b17060e145778b810c02290422f8b8d166e13bc5bf86771022215c1d4830f059215b418d86bd03ae00dc11a863882f70fcc05a879f0212010c09581eb056a0ea42b28bed146e05ec18d448d950611b65c98476848f2e2426c85bb05f5040e6dd8b831e36347c69a820f0206056423d86f70e72085400481fd08ee2e4c541864904ee0534123435195060d42005c2ff00150eae236800a86a703d42364233970e3c6c0c786150c92108c5418f1f17262624119435197260b2c1a94233919a11dc7d2848d06a200220c7cbf90c0a22e429485f70dc608cc40541179a3e0f241ee8469029e08945fd832b1b7607ec5c18103040a37d478d8e0904fa12ac1898c5f08f61bdc0c78a830c9209dc46a8bf91e3e269408b43a78a9a172215fc3a70756008c00d82bf194d13fe32482771e563cb446a8f1f13fa2f3c2b58c448987130c5c4426f9c1212ac13744fd85ba159a1e7cb89166e2ee41e7424d970e28e412644c58d0212ca152ced1170e312415244b597021b8417140ff8b7203fa23fcb7f0cee17b2235c46b18890fae1f584b708fd12460cf89f91461108e7688422861b2e1c45e830c890f3b4c46c416f82de13121c6c5a31842182a1c2cb8f17220e345c78385171a2e442ba849e870b2e3c5c8834907090d4e23b820106a50e165c78b9108ca121c1c28b85170221cc5c38b8b14822dfc5c48a210cea2e3c5c8846509de0dcc001864510ae2cdc2738491072620ca248c4b506e22dfc5c48b8b14422e3c5c8846517021c6c17d84da890f2e0c282812c870b2e445c48b8f08ca0e142b78b8109222e3a184c3cb0f960752152c64f06120a9216aca83065a1ce410a82d50011045e08b8c44816b02d45bf42d5972611dc0fe41039bea040a154cbc5090e23320f8c84b03e22e0a08bc11705aa3b1c1544133879204cc1ee40f58932118c07a44fb9f56150a100cfa9040112367d4848c88ef3ea42a143139d8e11da10acfb1042909fe189827e88ff11fc13f447b88f609fa241c3130e290fae23f8716829f053c3b7430198b61dba152c2a5090500f601e8b8a84eb0fac180410384ea040a1aac92906a910ce42d843284eb029413a44f986560b6227acbfb051a0b62278c7e90d5d12ce2598b7e89db2e245bf8a2112ee1a0c08489ca816f02dc5c4449b88ca126a273cb89166e26045e843a1874219ec46d419596fe2e243228537032a2f7a261c8ab09d912fe06780ca82532df409442e7819e0b9a25cc4ef0fd2252225acb8b16fe1a045ba435586aa19aa259c5cf10e912b63de87c10971029605283dc89370ccc2d4449196fe252c5c58a210e35121e46a898889033c6c243864883e32e04439884903e10d866de8361170507960f28b9c816b191405a443b98be122c011843b187a037a08dc3c907da11a40a7876f17f6122c62f811b0d0d11e60a78e1088d7037c46c44558cee2e021cecb89073a2cbc3334453890e0e92227c2a1089d066615081990cb1113e0138b408897007c5a04435948203da219c7bb0e4e1d6431944159da62bbc0e44401970228f443f40218e6a253c5c14019803200843d78bdd11710dbe1498b8c86c3083c278434396fe19d442d85d4865f3c7c00d8c44865331d427c404d82b2013462f42f78b9a08a2171c65108a909e63f4888084db3b4c5ad42699a3e10d45bf420f9a3e13f45bf41c9970614442c582e2829b37d446a8bf904ca1402026cdf50046006c21d8279187a14ea01ec53916120e4c1078b888007347c1e48df5058a0f740018e35051a25d45fd82d9170a10047688b871bfa2dfc026803d170234d44a88e09095638441348b3b16ee079c1b78ec71db605341b081c904da2b220e4c5e30e2e3ec479e811d11e63df478486f71e1e14740e440b797fe08a201ecf1b1da2347c1e48df5058a0f744ba80031c6a2fec6fe8e091c2212ac59d81e7051a0b645c3836f170a2e442bb84471e12172c13f8b7f0802013408e8f7d1e7a1bdc5c58a211b762e0c7d88b811a6a25444ca826916ee3b1c01e86351506063c0e4856f04da02da0e4cb8f1f1e0d0a026c2931719000e0018b7f080207245c88b8708ca13bc056804d067e25240d5839a83932e3c0018b7f082a2e2c078411b804610ec61e400397222e0c00184ef0ece07240fb80ad023625220e4cf3d08662e3c28d8f8f079237d416283dd12ea08946fe849b06560b644798f0908f60a4c7be8e091c2212ac6dd8b8300061d646d481fb1f623c6c2008ed1109238cc59d85cb04fe106437b8a830e722e4c10a8fa90651046e1de83c68007000c0568b9108ca15cc16983bd07760f1c077400388662e3c28d8f8f1e362e442008b871bea347c1ee8dfd07920b144ba822517062dfc704849b09560a4c47985771c220cac16c8f7d1e1211ec7d88b8b1e7a)) (q (ReplayFast.packedGroup 6 0x2e2c50e82f5018e03242ab83bf01522bcc5c342018f861ac20f5c5d9060d078e784848b11b23c245c4864904ee0d2c28841d798c20e9a0c7c5131da505b65c38aef03c5032e065816c828b0c040a788a1118205120bdc3ad10f9032e06588c1186d04d639885d281f72e0452080fa82332e442a9841a822f2e3c7c7851b05a9043650e863d1371040e24c888e81f3000444d40d3874a170c14240cb9a6a09c414d8b8080972e4401b8b89171625dc5bf8a2117062e0433b80d316fe2e0438d803700e2035402580ca81a72dfc01b8b8317162e045c48a2112ee1c6c1c28645170e2bbc06980cb96fe2e243228037034e2c4c22e894b08be032a06dc73515661eec47440d58542069c25e830e80970b2402540d3870a00dc5c388c716fe19dc2fb810d0571032e1e78b8c816b27741aa40b192f60a42048c09f1d7900de01b8b90808f2dfc51084c4806f00dc149404389de06744174037806e2e2447940379a3e2dfc5c089511a6a02941e480371c66124c234897517f612ac7048b85008602c46fa888f167608142bb8019171a2e2c78d8a21008e15742f38b87167223cc78485cb08f602447688b810686347c5bf89511a6a02944478b3b0c9209dc2888f1f188a108c46c8b771d7a10cc1b040919efa0c941c28b8d0a3613bc1b98f8f1e7a0d42023c04304822e345c08037008623cc7848d1f07922dfc4a88d35014a11a44ba8e3317f612ac7048b85016237d44478b3b1b520c6446b8615062606742d38493040a2e2c33b8577070a146c7be8f1b170e0a94211818f08f6192478f832501b60b2c2638f8f1e7a08ca021cd1f16fe2e044a88d35014a0f2401b8e33092611a44ba8bfb1b76083c5c18b8b0086176c10288f31e122e345c2867710e612945c480911da63df402385e501960e14704851b016a3e3c79e810281972dfc5c48a210966139c1b8409197062e041c28b7f0efa0b74300872d023204a2023cb83070a2dfc5c380030efa28b41b8404381222e0401b8e33095636a45c58f1b008e2e1c76988f3016a3e3c0218f3d02f502465c488f2808723cc5bf8a2109de2e145c188730cee15dc5c683850122184459b84e70086032c0d181b903560c843678399100a2d3c22f8587075217ec11a82310aca0f143e481ce81972dfc5c684e7166e191433b8a21170a18445c183850892215c19984ef09aa130428382fb08be261407c817908160284402863e816b0ccc28183e308ca00e41de84dc808f13bc5c08037170a2e0c4398b7f171619dc2bb8b8d070a29043008aef0f2e23cc02380b5034606e40d586b9025e032c1cc800517aa14a42c382210b1102d61998b8517161e5c5c08601148213bc4398b7f0cee15dc26a84c106f20df41b6847108e60d3c1ad83fd0732075c257829f01a60264178830501a9011e5c1838515de2e043008a4116fe288427788730cee000c0488645166e010c18685ad025e2fcc3b386bc806f2e045c58037007b0b0c187888d089e0b6a01bc8f3006e347c1e48b7f1702254469a80a508d225d413784ab1c1202d46fa888f06ee0cac1348701040a000c1998b83171619dc2bb8385171a146c7be8f1b17123c245108acd022e117c238847308ca3e3c09a85550fe6311c11c839912f63cf40f5847b05aa19247958f2d11aa2f641a683ef07e210744cf89f714c611fc46f86e30dca092c39384cf0c0a0da42668b63008e2bb414e803d070d04d60d380b500060ccc0388385022e117c01b8b890bfe0e145c0803717122dfc5c5867714422b342ad8b8311be045c05a8f091a3e0f244a88d35014a11a44ba826f095638246fa888f06ee0cac1348701040a15dc1508135007a3b4a0f5c15909163b4c2578ebc826b11947c780030bca2dfc5c08951070a2e3428d8f7d1c6a3cf4081403d97062dfc5c08677070a2904300803d07ce1d6457a4117816a2bcc001403d97062dfc5c08677070a29043008aef11ea168c10186b4806f23cc05a800309363e3c1c28b83066601c46d48d1f07922dfc5c089511a6a0294234897504de12ac7048df5111e0ddc19582690e0208142f28dbb041e2e2c33b8577171a146c7be8f1b17123c245798b4908e600dc05a81a700062bcc1998b4908e63c245c4849b1f1e36a468f83c916fe2e044a88d35014a11a44ba826f095638246fa888f06ee0cac1348701040a17946dd8b83171619dc1c28b8d0a363df478d802710e6075c769815908f63cf416a864904ee3cac79688d51e3e27f45e78201188900de71a830f007a09f41648f3d0fe60c4c081839918be3b4c01b847b148218040f582d5104e0c6c1da403d96fe2e2c5c48a211e1236a468f83c91702254469a80a508d225d413784ab1c1237d44478377065609a43808205000617945c18677070a2e3428d8f7d1c6a0c3c1648f3d022e040c2b785271da60bec01e8a410c7619044998b7d104e07a409a88fc8403048462441d7948218041bc837d06fe0d3c472839882f70e145c6851b1efa347c1e48b7f1702254469a80a508d225d41378e091bea223c1bb832b04d21c041028f09000617946dd820f170609f41898c5f08f61bdc39c8b89083231245418c4517263c7c100800903fa0e8c7d288cd131210a47958f2d11aa1d1c4fe8bcf04e902d605a80b105860c3a05ac17b17022e2c4798b83171a1cac5bf88670cee0e145c48a21166e) (ReplayFast.packedGroup 6 0x3df478d8f09170611bc0c4848b0bea11ec1e286f70b1607c20c3c79706fa0de41fd40df80562e140008dbb1a6a36a46308b5716a612645c18e3301be032c6e78dd11a421f343e9864514420d540c386071461080e0158b85000236ec69a8499076d07c632481b283132e3428d8f7d1e363c245c1848b08f61bdc39c8215001207f423b8b931506192420a809c822f11dc0fe8008816b062405a84ef1b5207440d6802b170a2e3428d800117062cdc7be85e302f60ccc2f288f31e12039475e8dbb1c662e0469a849918c2045c0f18ed31e7a0edc5fd8b5b18be018c37b81b3074a311446c80df019623044658d210c8a0f2c5d140cb80562e140008dbb1b5234d46308499170638cc06541e380562e14398800117061df43f7802b170a1cc451e869100022e0c224897715de231c3be8b7d0c0213f41c8852a822f11bc1db8bfa816b07440d6802b170a2e345c88b3712ee05ec19988f300021cac5c0803f09de20cc22f83c3022e190c05a417b972205ec22c832683132e4422c877482f72e440158b8500022e0c0e88b8715de23cc0d68b8d166e112450a877d007e13bc3cb8577170221cc52080fb02f62e0c5c2875912f2033a0bdc14f02f20874088822f02f5053e5c1876512f104465c38b8317021804520887315de087431e8355031204bc3b384d50d7a0bec5f98a070222293a08dc3531e363c240a78bfb08de2d6c08d847b0dee1ce410a800903fa11dc5c98a83013a19242178686819f1cac5c28855166e08745a783710c7a0ecc06741d1971e0f8a04ec8d91e360272065ce09019506ce5c8833311323e3c39c8215001207f423b8b931e7a2a0a0d6cb8911e505ee19c85570ee9056e62485e5188904e65c1851112d630c208aca39171503e66dd8b8314621bbc0d6405991062e345c08059171503c65c086e9039502ce5c0869101e102760f180dd0139024e78d864904ee23545fc8f1f134a11aa03dcb8714822e0c300813912aa22f448c807a810728741b3407b970e1024203811080b3009c21582a7007e2bcc127807b007e28f4199822b0e0e01741b5858500b21fc203dc55701060af40ad837480b3194c02c402b972200ac2a9847c80572e440158b8b01f213bc0d3807b08ca0ba44a583e1067e141c0d9407b81f22e0c5c7807b0a0e2bbc1278b8680f72e3c07c8b8300562e4403d8b8110e62e2c34884ef007e069c15381d102ca15ec5c48203166e02cc22f847108e60f0c2ac8115049e024c4bb8a3d1772084417e80cd13ba26ec0f8409381f22e2c015820300f600fc27781a7054e01d42bd8b9117022e3c0598b8903a205941e18115049e0ccc5c1844910e61a4459b857701262124015409382f6092432183690e9a0bec1c98179045601542fd855702ee0f142a080a304a6085c21e809282f72e0c5f686b905ca2fba08acb83170221cc3488b37170e1df45d5872d01f61804053880d17da15dc42288370fde17bc08a81770766094a059cb83170221cc3488af316262e1c0bd860117e501ee03d80b30a0e093a08bcb830eb221cc04d84490f26237c0458227078902ce03d8b91093600ac07c8b83016621cc5c040b381f22e0c10181170462117c5dc8b9117121cac1e1802b171e11245c589770eb22e043488a3d016618241e586430a82130c113423195e601ea08bc07b066601c4015807b05262e241998231171e0c5c75e820301f22e0c2248f7d17223c6c2f2872b0eb2183478480e51e7a2e2c6dd811701f22e44015820300f62e2c5c187970aee1cac3ac8b89166e11243be869704660b2414480fb15fa10843c983c311662c2c26042338cda0a0c5c041179da61c3c57983c3170221cc1c680b30c121bbc28886430bd2045c3248c5f16b634d424c835312ea195c4ca8d2109ce28842b2861d02f20e22118cb9108ca0f8c2818039045b0ef441a407b972201ec2ba846517122e2c1df83e3170e080c01580f917061d6459b846700720ef44bd83e10a0e2e04396869110e618045208283025e166c01f88b303120a04066407b84062e2c5c48b87171e1df407c8b8315de00ac224872b10aa1d6459b8b910aee1e5c5c0872d00f618044788b7d097e2d3c08a83b2841717a4159811684070a4c5c641f988f6192408b41b3909201ea0adc42d01f902ce5c187bf114902ae547876d02b606ca054c3bd0a41027678d8f091712192413b832f0c09024e049858080572e44015847108e6156417a402b95e600aa022c3a5022d00ae5c88b8b01f20ebc1dd83bd12f60a3c164802b01f22e441d783bb077a25ec1478b8717062e0430082c9008a0fe4528857707c2141c21f8177045a094a015c7e7005618da022caf3013a011204bcf7d022d01165c580f9008a00fc27781a714460bd414782c900572e1c5c18b810c021a540d383e1162600ac283831b02f5011607c8dbb17220ebc1de83bb12f60a3c69a835308c62e0c16382bb059204745c6872b17122cdc7be8f091da202a475e820d1c6a3cf45c5804517f60b645ad8203170e2e0c5c0860107c2141c21f8a411e361df43fe8097123203ec2d08c5f04fe05ec26984eb015602cc64088b30c9208a408b8a9d03f1080e01582a3052105ee5c38b810c02290419f8025149e22f408840a9972202a423884730ab20bd2054cb8b0152239c5798b86815302a45c48b91034e0ec40bd40a99722)))) (q (q (q (ReplayFast.packedGroup 6 0x29c4e186ab04b2088c21b402f96fe23cc5c4864510ae2cdc01b84ed0e5228844bb8b8305da01fc0ca83b3005e06a41a38416805f00dc5bf88f317122cdc5108977032a2e0c01780570d162e0202bc8f317122cdc5bf8857006e191427684e712ee28840308b87070a1edc094819500ad01fe019843080fb2dfc33b8b8080c32e441998061171a11740d5811707322e3422c820680c323cc0308b8a80cf00dc5bf8b810cea0f92030cb89166e00dc5bf831f172209040258b8510ae2e0c1a4864509de0ccc1c28c35144225dc1f98ba316a62d5c27682ed0212241c28f819313b61cd40338cb5072a23a440e839d15ce0f3c5358266808300dc44f8384800f001c22c806110660ef41dd8278800f00ac5c2800100822e0c5c08061000e032c0678577171a2cdc45a87dd0fbe21cc03f802b170a00040208b831702018400380cb019e15dc50e8b8d0fba1f7c25d869100fa0ec45848475171e0f544ef80a30aae046c1158647169e0b5c04f407f8222210c086845f08e6233c03f8393073221a4309822b07521e8c04f8229150e2a34605407f971a22d459b88cf00fe210c5ab8a1d16a61f7c3ee8b810d222e0c43980e1141605e42c185fb014e07fc1e289df0f46137c400836481c32e3445a8b37119e01fc50e84bb0c8e21a41c08613087a04941d482f6819f1f745c086910269032e4798b88800f0a4c020802b170a2e340008b8317020184072810f0222112407086171e12146c2bb8f1b166e22d45a98f7d143a36ec69a88730d2220f46d48c6109320eac1a98e331e7a2d5c086845f08e211cc03f88cf01960e4c1de81050a4e0e64093818d0fd20cec769822b09de348426a83230262051428480f917f60cac2e4834502b211ec10c86f7000e07c2065cb8d170a2e0c30b8b57019e282c4c080ca819f2e3445a8b37119e01fc5c28b810d22112430b84bb16ae2d4c50e887307021d240938405087a04943b285cd03221e4c0674125970204c410e809f04520c5416685f507f627ec05382df0c4104363fb83bd07761fa427784c081c3043c1d8802b170a2e340008b8300822e0403080e5022211242bb8b37116a21cc348883d00fa049422f847108e62d5c08d810d0256213c5c68b37116a01fc2248b53143a1a440868405087a28d422d8b9d019e26e420880e1038a2752095c405032210f43b287ef013e0c54166835b07a60cec0ba8182824b15dc23a411b876215dc50581790b06029c58483d513bd04363608c3f021904465c7835d02e6119444c833d0735043e02080e5171a00ac5c2800117062e043488061066622645c78449026903965c488f2819f204c407868881972e145c6844916a62e0434888730fde08740c885fb1022205c0ff868880c30a4c0158b8500022e0c5c088730d222e1c07d8601148201044738b8d01962cdc0678b8708be11945c780610811033e0158b8517022e1c02081050fed032e5c488f28157034c78f8a8317261cf410a800903fa11dc15484fa81271a642e3408b97022e0c2fa810f099102265d58b8680832e440498041077a0eec044845904f1022602083b117122e3459b8f7d077a0eec3f48f091e7a024c5c58393170213bc01f83330bca00ac5c280e51d7a00046dd8e330692045c260818306462e3c1cc845f0a4e141c284851b045634d410c8499076e2fec23780ab17122e3459b8b850d222e0c439872b0bfe0dc4044855b1156022c5a98b5715a204940938aaf0dda077c1eb40ab8422036c17e89071a42032c24580630dee06cc32480d31e3631140f1848681272e2c0498b8d0525024e0158b8500022e1c08d814117062e0443986010f2e010460280cf077a0eec3f484ef072605ec108809308b21214528409380562e140958f091d7a039471980011b76046c59b8041072613bc5c1814108922e1c3be8b81030e0ef41dd87e902f621cc3008797180a033c10883dd076e2fec2378f1b1b5207ec7688b5b087611ec79e8a41142a00fc7be86f702220bf43f4851b1d7a0ce401283c706823b9c0498a830596085400481fd08ee2e4c7c7849d0155044608b839904560442067cb85170628543be84490eb2033c1e288f10f022f020c3c24d0acd05ee1f084d50672155a0a0c041171e0ef41dd84b9015a0f1a05ac2ff1c123af41db888f09ea0f6c0318649016904ae1d88040823701041d88b88822f11cc2b140df8902027206dc2af190102d637b8a830e722e4c10a811680db2e2c51c897709c501065c58041172211641934041835a23cc0e8817b016a2e0469a8b910aee13bc0158b85000236ec1a98499171a146c5c18449166e3df478d83330bca3c240728ebd1c6622647c78b5316ae3cf402087670eca1d6426a81791b52084463082fd120e34840a28bfb08de061c7698b5b0236317c13f8d4d1a961bdc0a086f5072e06ca020c02b170a2d4c0d681d117021a440008b8310e62e34224806d130226140bc8a0b142217ec09d8541078a0c743c0810b0d461fdc020845f0bd604ac57181bf05e501b679e802b170a2d5c5a9817b035a23cc0e880b517022e442bb833309de00fc0008b8310e62e3459b80e51d7a38cc06f8b91170a1a445c18873171a2cdc42a806d013614cc395845f0786161c40387f906aa036c2568229078a27c43da85fb099a104c1b840df84062fec06f8b91066622647c78b8d0a36) (ReplayFast.packedGroup 6 0x3064978b90817f117c07c40a182062e2202ac15b08450016071810f000a04542bf822b17222e1424f80a9171a22742b78074800b0454071857f17062bbc2fe80c3017e030434688730eca01543ff80a1078a05dc5498a9b021608a400284ef024e0ccc0898b8a824f049c1778b8b14821f9424f81d904a614e43f98bd50a5208842ff8588824f17f42958a411715045605f80c116fa2e2a087cb7f006e2e2c4788ac881c704545c580e311e201fc0878b90822b2e3408e410f91e22e1411580750152155c1df4075970a02a403a40e397220a4c06080c3017e2e345c18aef00aa05dc2fe876510e604f41e2822b171623c409d810b04521e4c45e80e305f21b3a080c28d068900260fe800881f3141c26d40019b7a2e0c0008df505fd00ae015802e81e703cc1e4822481e700bc6fa83c9058903c61c2851b06dd03ae1e484b105320f7416280011be903a607480ed033503561988a4b145d034625487930ad103365c088731755032e1b483828153031c0544007800e00ba058c15100f1025e5c08a3d05c501fe5bf8ac9006d019628383e080af2e0c17c81db02ee0802029cb8913b2169201acb85054602c2019c0fd0dd203ca00ec05701d627d40cf400380062e3408e40039722000c00e80c701020ef4365401d8066000c5c581a70546025c450801d1ba2373c00f833309422e3c032855708e211cc11580c9006a1c1c0298aa501a201745c18b8116a62d5c424860d0fa61f345a4807102de0dec206817704ae15dc5c487af02f205d42f082fd0c0e150407c80cc80cb0ccc5894033800600ac06a88d709de069c01f8b83073e09ac1438b8d171601fc032800d0456004419c8b3500ba032c5a98b57186a21244208297030612e45c8845f0a0e2e3c00f840d00b228cc5c08b89147a00cc2a081ff05fa2f3c356855514ed032e06a807f05ea000a03fc1a7000613bc1cf80cb0ab101965c580d500060a8c0158b91021e0ccc5c3811500ca000c0d384ef00fe02041998b87066e0cfc0808c3511ae2e0c01f82a30722189407e80f0821f03545c88003034e13bc1cf8b13002a155c0408b7280cb25dc1c98b8908560192080c1a7155103563068b8300060a8c0934003805e235c001833301aa117c58940d591ae2e0c0178003066601c44658dd11b9e082401b8b7f01aa0b245c5845508022f3c130894b006e2dfc2008b81147a0dbc0208cb90afe05dc3ca85d1088503e651a887a81d7015c248409988be2c4a032cb890aa602340d883e9013201944d24017818e007a009c50d036a004c26884711549005600880151722155c00880170d9d033e582873716f9032e5c88011002a155c00b8399075d02b62008196813b1a543488494812f1a54425849480eb069c04b801f006e15dc04e8b81171629040268b8300ea18040078011019200c4552879702be1a445c7884915de12fc2d8812e813b155c579801e812f007c5c58a39012e02742bb8446813b2e24151812717062e2c5c0809d08be119423884730aae1d445c7897b154a08ac087409d803e0ccc589409796fe00bc04b8ac91701025e5c48553181e16dc08080f881073c245c4826509fd01ee0418b8a80eb0b24439828e809b0a8c225889a803f2e2c5c0803d003e11940568296808b2e0c5778b810c0221cc1e0855a803f04a401584ab1a6a12646dd83531bea25d415183ab17022e1c5c1860111e63c245c48b8b14823b4479e8b8f15de011416e801f10e60f040598e09029e3c6c44780f7023a0ddc75e8f7d09f20adc5ad804d17062e3c57784070eb22bf42d08511041501366d481a7127e13bc6308075058e1e2402681f8808b01140dd81bd0aae1b3a022cd351b760d4c094802b1bea25d471a8bfb09ea23cc5c48b8717162e3c3be8b8315de12ac1518b810c023c245208ed11e7a0a3c24a82c901921a542ab85410c3e1b3c12280cf080e01ec21f8e090d86168419f8177019603ac75e81e711b2011478487570d8a194c2728f1b08f6027404b404595fa057462283eb0a223df402240cf819e04a60178002824f06d432c894e824b1a7c1ca87ac82372e343c985d705561652088c45f08ca0b045dc410f8e5a0b74468410d859221cc20741098f26237c11487350945040e5bf86710c7600dc4be836f116a28ac57f888709e503461648841081d011e068804681f30ccc2778328819712ac6fa8e3517f634d40658158814f12ac7048df508c60b1414c80a681d738d444d810316750396281891e81c325d427a40cf89de0e7a000c001005d032e07a8402816f3af42f2820d0e1d029e1388440813f2b5c4ad81ea80ff0e7c1e3407d8eb21d9c175406189de00fc0e7405793de27c4518404b8a9e183a000c02b00022e12023cb89006e25dc5bf8a2106de03a407580b6805f2e2c03e8b91005e2e34149402f91e600bc5c2804b0542253a017c03711e62e245bf864512ee28842a389dd166e139c0308b87070a00bc577824d14720ffc463885709da2d3c22481090e521cd4559814b07660e840f48b17014e1fb440582e6805f01845c38037147223cc5c4897716fe28841ff8b83008e2e0c0178b85036a0b0c65140478f1a2e32017c03711e62e245bf864512ee28842a38b3709ce0bb45c18061170e28e41ff8385118e215c2768729156601fc023819510360ecc09f8629005e0b0c1d081b50716)) (q (ReplayFast.packedGroup 6 0x1d645ab8b531e362bbc479807701ce081203bcb891e1203742f44073808a2e2c0038df5009236ec17f8f1b1c6a01dc4ba8bfb017a03a40248029171e00dc78d810b17162e043fe807311e63af45c488e70d1e05e403a40e99da6021a072cb85059e045c00a8558810f2e2c0038df501ce23cc0f38f09010d02f671a8b8b000e37d46dd82ff12ea2fec14680e70409021e301847a80ef126469a40739716001c6fa8dbb001638d422282ff1c120a6447980571e1234d4237849908f6039c24540579716001c2558df506ee223c24c8d348093179c022c029171e00dc78d810b1716001c6fa8f3d170e3b4457782931efa012425588f30aee032c5c48f09170a38cc3cb8e0904aa015c00c880b04be16445c08d35008a180443984631d7a03a41628445136a0a6438785e917f61bdc5ad817f01bd015e5c58007095637d470482551b760bfc14c810b006e032c7198bfb09f201245c2875900522e3c4798f0917120a4c7be8b8715de146c7c78f3d00e62e2c00384ab1bea382412a8dbb05fe0a640858037019638cc5fd84f9170e2e143cb8049186a00a45c788f31e122e242bb82931efa146c7c78f3d059221cc41d866d1a6e18a423180570b8e03dc13d40738c1605b469a846300ad01ae00b829480932e2c0148b8f0216001c4798f09009200dc75e802f00ee38cc6fa8da9132e0b141498f7d0a363e3c79e8d3504e225d40708bfb01ce02d2024c037005e01160858029171e2e2c4798b89116a2e1c3be857711ce0a4c5778b8102da29040828a4f0af2071c3f9898508be05240be87ef121e30b2017c10b170a005c1674029970215cc23282d307760ef401b856114a2152c022806d005e0c44281856906ba0ccc03983e100d60e6c014808705c20124228408786ba05dc02181dc805f042c00f8b8510e61d64017404582161274232857305a60ec45c480af043e0eec1de8037023e021c03685ff017a2e2c02240bd970a007c4bd833301ca2a92043c57308ca0b4c1dd83bd09e22e1a036c0670c450126036846108720fdc024808704e602f203bcb87006e042c5c5801f077a054403b4095812a18bc22f80ae81df0e6444e40db806e08342378f1b0bd2042c24d8b8f0a363e3c01f81a70666179479e8b1305aa093c2388649145e317c1bf826c80ab3c6c281850901be320452f403b9716001c6fa810b171e3b4c01b88f3171215dc3f985870fee117c1ac8dbb05fe0a6470484ab04aa2e0469a8873021e223c1bb832b068a00ec59d807f1c66189c63081a70152227448b8da900ba1d64185877b078900ee5c580071bea36ec17f8299095638244798b891a6a043c4478377170200dc158847108be2e3c08588b51e123df478d8f3d02b203f437b80df150619240698f2b1e5a235402a89f713fa13bc01f803b0a0e132c2ad828a80772e2c0038037049e060c7198081029a0d8c63089b503da36a2018cb8b077a0eec3f483231c12001c6fa84ab04aa118c16288f31712043c4ba888f06ee0cac1a28ed31e123df401b8f1b1e7a36ec06d8e091716001c6fa84ab04aa118c16288f31712043c4ba888f06ee0cac1a2810b171e2e0443983bb077a3b4c7848f7d006e3c6c79e875915ae026c01d85e90dee037c541864902b22cec3808e330c4e03bc22f85270aae00c408d88b7102a08ea06dcda918c201fc0ac80fd0dee037c5418649056e060c277803f0a12036a061c1ed0186117c429403b9e56181428883f100761eec172410f8bce1262039cb8f0ae601ca085c2931719034e0698453171104266de80f51b522e0c6de88d703ad03b60768727021101f60b1807c80c7122c03140198aee0062081c3350e3d03f623d84b700c503e6046842b01f9009e013801681e7127c06f40f188ca141409640eb95060c9406fcf8f171e2e347be851b020502d678d8ed10b96037c23d80f880af3af478d80eb1bea3b445c38dbb055a02d40738f2b1e5a23542e588d901be27f423d83251672015a06ec1c901ba04e2075cb8b000e2e42073ce090bbd035e7048003189e12ac38040cb8152007a055c54d06ed01fe59d87011c66000c6274079807e098c12e8ae915be13dc1ab406d970e0ccc06540678562055c5044065801200da02bcc450155010e5c7857308ca0b4c1dd8065077a1fa2017cb8f023e11941c284ef056200fc25c87e9078e019402b40218aee161c1fc880a80130e14463836f16fe2e2c51c8977144200245c284ef059e069c150830f17021a54164807f0e3610040738b13105e07a416180210252249434f4009971623cc023836f001204a45bf801517060e14510806d067e24941a48aef11e2019c34f8bb9022210943cd400996fe2e2c510806d067e0024232849709c206dc1cd40098a263af4079802f16fe2e2c510835901d61c247048f8f00da0cfc3c68f7d16ae2d4c3418df5070a231c2f184310c5a010c0cc8e3317f611bc4798009111e0fb40998da91b7a31fc42d8079167e035c44a87a51499002676884ab167623640758f3d171603c4784804707b6018c37b8739001211dc5c98a8301a631142bb8019167103e637b80f882071ce408140f98e7203e2081c46d001103e6246800881c707840e6816a80f30e1429a836e80ef031c03c402b854600ac03b40098012085202bc1a300ad035601f80d4808301041b740b982e202e2061c38d1705) (ReplayFast.packedGroup 6 0x340058b8b147a00a45c282a1021600441c9897702c22e2422f847108e6046418781a70ef20c0c03882c9013a15fc5bf8bb9031602b2008c029170a0044006800b171628f40148b850542042c003809900e20c3c0d386af0ef20b2404e8bb90afe062c00a80ad16fe107c552401192962e2c5c48a1d001628f40148b850542042c5c7809900e20c3c0d38bb90592027432380e511f62dfc0238068801f059c0178384801b002c5c58a3d00522e14150810b001a08ac0078011034a007c1988303194602745bf83850592012c4138457013201c43578cb917721cdc020821d0afe111c050404b970228f425a4029805223cc5c440458e6e03143148b24805323cc5c58a1d001625dc08585af005201140258b7f070a011c5a98b5708ae01545c5800b147a2e0202ac4e3120623ec476890501b2015465a89d70a8e18ec02b879b028d0156184869f0f9e1f2c0f2404b8016144c5c3803100522e2c005810b0b5e28744bb8b8f16ae012c3dd87c10f7e1ef41e588a90a8e2cc443d893707a223ec33281230d3d012e5c5804b02ca058c02a8b8f001600a408588b50f961f1402e802902aa2e2c0058045012d01763c9869f1222025202acb5317162e3c0058977008a2d5c0148a1d021607542a3805503821f1c3e7869f0246025a02ac00b17162e3c5ab802903aa13bc01f82b100aa074c025816302ca042c4bb85af143a2e741ef83d1002a240c47d88ed17021fa433280e3045e1224533405580162e2c5ab8029021616bc50e89770f921f443e685f3079622a42a38b3107be0f4447d869f0246234a025cb8b000e0ac4014800b021625dc03082eb0f921f441e588a90aaa17c400a87e8808b2e2c3488b808053002c5c58029147a2e02014cb8b001628744bb84e3120a23ac02a8b8b001625dc50e84e311d6240c02284ef0a262e1c199810b007e00a40dc807d0ec61fbc143869700622e3c5a98b5710862e0457d835f0f2212242ca4029971600a43488b8080532e2c00382b1001625dc50e84e31206144c5c3824109de0ccc08588b500622e3c00a8029170221cc02e800b0a262e1c5c58977143a00a400a8031171e138c47d8903048213bc199810b10e60f142fa848f0d3e1e4c39a82e50d62012c0c1405d878a1d242a385f50aaa27741e587930e6a0b943588183017e30342f8405596fe0e140238683002a036402a8b8080af002c5c58977143a144c5c3833308b2214c49c813700622d5c27188ed0482042c2d788b5080a1e6c39b8abd020e2ab4539886d035d01560058b8b12ee287427188fb1206144c5c3824109de0ccc0858873078a17d434f87930e6a0b943588183026e012e05f822f0b2a1c7420240459716002c2898b87066628744bb810b0bce1d64022804b1716002c51e8b808097138c47d8b8110e61a4404d829301861a7c1e58547091d01160058513170e00c45c740299716001c22c804b005100ee2f383dc80630ccc44c4029802a09e200ec48b02b2063c75e400b803a2e2c00380370052002c022801500da11cc02e8df51b52265c1628225053234d4053832b1c1209c444782931efa23cc7848b8909560ac478d8f3d056e0ccc27782411b76318403f82050062011401b8029171e2e2c00a806d048223cc5c4810b003a22d45c0847300ba21cc5ab8b53186a117c14985770efa01ec06682dd01f60414473898509121fcc0b4813a80633b4c01d8159077a149c1cc803101fa1fa40c185bd08720dec37b832300aa1e2408182131c66015a00ecb811716001c01b8029171e002c022801500da11cc02e887316ae2d4c6fa8da9132e0b1411282991a6a029c1958e0904e2223c1498f7d11e63c245c484ab1e36042c79e8ebd0bca09042378dbb18c201fc24580fd0dee037c541864901a6020c7958f2d17f2162c07f8ed313ee007463581210efa290430082dd1a4228dc2cc406d8016005401b87f7077a01b202ecb85034e2a9202bced31716001c6fa8997058a09c44ba8f7d1e7a2fec08085e90dee037c541864902b20e9c63082411b75002e00582c9006e01244398b80809315dc5c2828f015206ec0de80ee8017011401b8049008a0ccc479800b171101265c282cf018e03242ab8af280173c245c58029171e005402b8e330eb200dc00382b11e7a0a4c7be800b0dee037c5418df5009236ec17f80451e36042c03987e9038602041de8243170234d404d849912ea2fec0738577014601744ef86491e5a14444fe80ec80e700a45c784ef1716015c71987591e7a001c1498f7d00161bdc06f8a831bea01246dd82ff1e3613542838b811a6a182c04d84990a2225d43248bfb01ce01763ac8b8b02b2122c7698ebd11fa024c21a405780522e3c423803702161d645c58b5716a630d400382931efa37d40248dbb05fe0114199809900e223cc08b801517123c245c0809b039225d42bb80a901aa086c02e822b087e129c1e2817702f238243bd87830f5e015c2ca80d101b62a343c88090801701240228029171e00dc78d8b8b066601cc5a98b570eb201dc71988f317123c2408b8015047e01c45c0809b039217a45c580071bea36ec17f89750bca002c05480d506fe3b4c704870f00ae0caa03bc073008a2e2c0038df5009236ec17f8f1b1a6a12644ba828d17f601dc7698345010d01de0148b8f1716001c6fa80491b760bfc4ba8bfb051a))) (q (q (ReplayFast.packedGroup 5 0x2fec2378015170a00ac19980a9005a2e1405482a317022e2c34a809d006a06ec0de84710d9d00b601684650a0600e441a402d971e0124164800b171625dc5c0810b005a180412d8aef118e01d403789d3019d00b600585e3001a3af45c580071bea34d423182c512ea38d45fd82250e1211bc4798f09005617947698010802b005401684650a0608b40fb402d91e600a2015c019021604a40168b871702180400c800b171628f443986910e5a072c1e080b313a2271c5c788f308ca00ac3ac8043015e197c2c7880d030a2e52015cb8b0032002c0598b8f08ca04a45c3872d13a2019c01581ab073500b60658b84805713bc2328b8b17022e1c300800b147a13643fd833f09a500662f3800b1716178c0038df51a6a118c1628b81001e003475e810b1e7a2e1c76880090c022364106857700320a64065889b11e638cc43983c11e122fec59c8c4508de018c00e80d315060cb407880f28053002c5c48f090bc601947698010804b034c0754011801e003475e80631e7a003c0068ebd11b2311424580d315060cb408e80de801f2e040078b8b0d2a1a44167400f801e00a40128b8b000e0434151800d007e13bc015855f058e0aec01681a7007e0adc0088465034215840c08297084e1dc2008c02d1a4200442af82c700162e2c51e804d05a20b3c01f810d171e02cc1998af3049e045c238802f0e9e1d343b8836b01a900be0858b8f1716002c51e804d01660ccc03880991772069c1918dbb1a6a25dc1518003000e0adc6fa884901160f2c2a3808f028626542a680d680572e242a9808d085600ac07c805f006614f4044402d80162e2c4bb81a70abe001c167800d09de00fc08682a3147a042c510871b108e2c4c5a4894908be141c0f980bb171e2ee4022804b104e02cc11483cb024a016419180530a8e0d5c2aa808f084e01e411e40258052003c0128b871c662e2c0038df50076039a012cb851c662e2c0038df5005a2e2c277800b147a09040ce8025033a13bc0604025971e054c4638025105613540f981ef03ea13a42ab80b100a214b4128402d87ba039a014c00f16fe254468f8b8b000e37d42558e09005200444478701111a09a2014cb8b000e37d471980e7014a34d2008c88d07b9003e007800b00522e2c0038df501ce00b45c580071bea002c01480e7005e002c4398b8b000e37d401480e70c0228f457788c7004a2e2c005810b07ba00440ce84ef0cbe135c316843103e616143ec8894805f2e3c2328d350932067428284ef09b100b65c2803d07b900a671a802d1c65003e5c3800e802309041ee400f9a6a189c5c580071bea043c073400d970200a4005800f0666) (ReplayFast.packedGroup 4 0x3e3c07082931efa3cf405a88f31e11002e00580091c662e2c0038df5000600044ba8bfb01c22e1c0858005077a07dc5c7851b17023e3c1178f1b05263df479e88f31e1200345c58007000636f469a80f5001238cc6fa80e6801b172c05a80fd1d7a1bdc50e88e7013e1ecc06f879b150607b41da400b877a002c0278003170600dc2bb880b17aa1bea005c3bd006e02043654009806e00140018b830216009c1518b40800b2e140018b830216002414a801706660012004c003170600dc0058b8900122e1c286824f1709002e5c280031706002c286824e8017042c5c2801f077202145c385530016161c01b806507ea196a005c0031706042c0358b84800b004c5c24003800623cc5c44003800600c4015400397160054006802b0bca001c6fa8d3508c60b1400c849912ea002c2f18b8f000612ac4798f09000a3b4c05b801106ee3824447400597162e043488873001a002c085860101f61df416e800500de0872001cb8b002a003401585e5000e37d469a8463058a089475e8019093225d43848dbb0016178c0078f3d00ca083c76984ab11e623643878f09052631147be801d1716001c6fa8d3508c60b144ba8003015600a200ece3317f6018c00e8024802b003401583330bca2e2c0038df51a6a118c16282251d7a25d43848b851c6a)) (q (ReplayFast.packedGroup 3 0x14143cc83e1036e0e6a005c00304822e0a004c003170609040048e331716000c0008dbd000e37d4005800d1d7a34d407a897501c22fec073810b171e146c7c782931efa3cf405a88f31e1100360068b8700162e3c5c0810b15ae22d40028293171615e408287b302f20f642aa85388017002c0018b8308ca15cc16983bb079a131a006c00b00062e0c05c8b81001238cc69a800d1716001c6fa8003000225d45fd8ed11a6a04240f38dbd1b5231845c38a41171e03845c188d71e360a4c7be8f3d1d7a239c2e285a700b6181424186f701be2a0c3248615054900365c580071bea000c000897517f604240858b8f0a36) (ReplayFast.packedGroup 2 0x5c8800111e62e22000cb8b000e37d400180011b7a34d407a89750016042c5c38065019638cc5fd80e1000a23cc784800d0012144c15b8ebd1da2178c1498f7d17063cf407388d900c6172c37b80df1506034c622802300360afc2948545004100360018b8308ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040400000000000040000000000000040008000480200000a4200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040400000000000040000000000000040008000480200000a4200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040400000000000040000000000000040008000480200000a4200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 50, 53, 55, 77, 87, 90, 107, 122, 182, 234, 242, 251] 0x8040400000000000040000000000000040008000480200000a4200040000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
