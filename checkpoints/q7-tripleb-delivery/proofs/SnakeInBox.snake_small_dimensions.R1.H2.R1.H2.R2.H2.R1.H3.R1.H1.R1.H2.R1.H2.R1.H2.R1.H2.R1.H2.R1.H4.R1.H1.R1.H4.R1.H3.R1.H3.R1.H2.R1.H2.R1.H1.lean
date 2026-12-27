import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e638c69873)) (.fork (leaf 0x14622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1288a0)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de39c678c7)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x117e2826c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x130830)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xcad8e240)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c8a8)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13b846)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x20238440861)) (.fork (leaf 0x17a2744a81d) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ce12266)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xd9dac248)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14167b284)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a2444688b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12a824)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb2d5e2ba)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11fe38270)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x15a29416825)) (.fork (leaf 0x1762744d893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106605262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e4da)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x4f01e)) (.fork (leaf 0x1a62cc49883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfb5ef3dc)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc357f2fc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12f65727a)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xdfdb824c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x146685286)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe7dc838e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11be3026e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722644a889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13866927e)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x110a1f)) (.fork (leaf 0x16228448889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf75e725a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbfd782ee)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13c8c8)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4d897) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1348b8)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1438d6)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12b826)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb6d66234)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x13a844)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xda19426845)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x109e0c264)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4346)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2644b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xc758723e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13365f4bc)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1c22844f891) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x114e22442)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x148e8a512)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x18628c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe6dc6250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac678cb)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1378be)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1025fd3f8)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x121892)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1a224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf55e3258)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xbdd742e6)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12964b276)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239434865)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x154878))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10de14266)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14267d284)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb4d62234)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x121e3c272)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1622bc1882f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1328b4)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0xd45a1246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x13be704de)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfcdf225c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13165b27a)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822844f89d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x113e2043e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe0dba24c)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x102a03) (leaf 0x147e88288)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 43 3 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13623445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe9dcc252)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb0d5a2b2)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11de34270)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e2744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xd0d9a244)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x139e6c280)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x5)) (.fork (leaf 0x1a625449883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf95eb25a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11e80c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12d653278)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x110e1a268)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12681c)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145683286)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e23c4580f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf15db256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8d6a236)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x125643484)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba16c2684b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x10ae0e264)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xd7da8248)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x13f6774ec)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xff5f73ec)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x120810)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x10a16f) (leaf 0x1346614c0)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822844e891) (leaf 0x2bf))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1368bc)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe3dc024e)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x149e8c516)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 40 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(prev h 43 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe65c5250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1a233c668cb)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x118e2a26c)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4b817) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xcbd9031e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x136e6627e)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14224447889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf45e1258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xbcd722e2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x128649276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xea1cc32863)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10d613266)) (leaf 0x3a43c86d0d61a630849052))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x12589a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x141e7c284)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 26 5 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2744688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x11a804)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1398c2)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x620bc1682b)) (.fork (leaf 0x1762744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f4dc)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x5d03a)) (.fork (leaf 0x13a2644a893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfbdf03de)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xc4581300)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13065927a)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x14227c4e899) (leaf 0x1578fe))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0xe05b924c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x144858)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1298a2)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac738e3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x138840)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0xea1541a815)) (.fork (leaf 0x1722844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x140850)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x340580a012223846010) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf85e925a)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc0d7a2f2)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12c651278)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1be27c4d897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x110619268)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x144e82286)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf05d9256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xb7d68236)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x124e42274)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2844e895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10a60d264)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x124818)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13ee76282)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2644b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfedf63ea)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc7d8830e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x133e604be)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1c22844e899) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x115623444)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xde13c25847) (leaf 0xe2dbe37a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x14968b514)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe75c738c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11ae2e26e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xda1341680d)) (.fork (leaf 0x1b22644b889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x102dfe3fa)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xcdd94242)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x137e6827e)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12d82a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11d88a)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12a64d276)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e440879)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615428)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x142e7e284)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2444788b) (leaf 0x148860))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xee5d53a8)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb5d64234)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x122e3e272)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x20230440841)) (.fork (leaf 0x13a26c4a88d) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10960b264)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xd55a3246)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13d673282)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12f82e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc658523e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x132e5e27c)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x14227c4e821) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x114621440)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12781e)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x10c17b) (leaf 0x148689510)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(bitC h 60 0 5 (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19626c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xeadce252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb1d5c2b6)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11ee36270)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x7a0d416825)) (.fork (leaf 0x17627c4e89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x105e04262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d4d8)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x7)) (.fork (leaf 0x1a625c49883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc2d7e23c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13d84a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x145e84286)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf25dd256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb9d6c236)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x126645274)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2744a88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x133836)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd8daa248)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1428d4)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x12620c09803)) (.fork (leaf 0x16e27c4b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xffdf83ee)) (leaf 0x1be33c658c7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xc9d8c240)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x134e624c2)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da394668c5)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762726c)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe45c124e)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14b68f28a)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e634c59873)) (.fork (leaf 0x18622c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe5dc4250)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee39c6b8c7)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11862926c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1308b0)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13666527e)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbc5712e0)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b8c6)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd219c32863)) (.fork (leaf 0x17a2744681d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ce12422)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12581a)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x14167b4f4)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb355f2bc)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x139842)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xea1941a825)) (.fork (leaf 0x1762744d88b) (leaf 0x150870))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106e06262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f280)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x5702e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfbdf025c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xc3d802fe)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12fe5827a)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15787e))) (.fork (.fork (leaf 0x103163) (leaf 0x13583a)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19a1442680d) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x146685508)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19226444809) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x129822)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11c63126e)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22644a889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0xcf597242)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1386694d0)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a228448889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf7de825a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc05792f0)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12be50278)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10fe18268)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xdcdb2362)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x144681286)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12b8a6)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11b806)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xea1942a845)) (.fork (leaf 0x1422744a88d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x109e0c416)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xd65a5348)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13e675282)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2644b893) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xfedf625e)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc758730c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x133e6027c)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822844e899) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11562326a)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0xde14427847) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b288)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe6dc638a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11a62d26e)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722644b889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe260)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xcd593242)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023e4748b9)) (.fork (leaf 0x14224446889) (leaf 0x14a864))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf5de4258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11d80a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x129e4c276)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10de14426)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x14267d4f8)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19a2744680d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee5d5254)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb5563234)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x104169) (leaf 0x12263d272)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1422744d895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10215d) (leaf 0x108e0a264)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xd4da2246)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x141852)) (leaf 0x1da3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x72064)) (.fork (leaf 0x1aa2744c895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13e84c)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c578a7)) (.fork (leaf 0x1c22844f89d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11462126a)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x104a07) (leaf 0x148689288)) (leaf 0x1de3ac678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19623c45883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea5cd252)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb155b2b4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11e635270)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1422741081d)) (.fork (leaf 0x13e2744d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105603262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xd159b244)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d280)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x85)) (.fork (leaf 0x13625c49883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12e8ac)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11e88c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x10a16d) (leaf 0x12de54278)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0xdedb624c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x145683504)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb956b236)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x125e44274)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ae0e41a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd85a9248)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x142854)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xffdf825e)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x120890)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x134e6227c)) (leaf 0x1de39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba354668c5)) (.fork (leaf 0x1c22844e891) (leaf 0x63e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x116e2626c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe3dc037e)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x1458da)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe65c5388)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3ac668cb)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13783e)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15222414809)) (.fork (leaf 0x13225c4a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1025fd260)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x121812)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16224447889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf4de2258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbd5732e4)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x128e4a276)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xee1cc33863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10d613424)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xdb5af24a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x141e7c4f6)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2744888d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb4561234)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12163b272)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1622b41882d)) (.fork (leaf 0x17627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10760740c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x123896)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13be70280)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x6704e)) (.fork (leaf 0x1aa2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xc4d82302)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x130e5a27a)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c4e891) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd219431825) (leaf 0x113e2026a)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1448d8)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x11e23445883) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe95cb252)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738e3)) (leaf 0x3483905a0ac15029442024)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1388c0)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x122894)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1408d0)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023fc60881)) (.fork (leaf 0x16625449883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc157b2f4)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12ce52278)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3345688d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110619430)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xda13425845) (leaf 0xdd5b3364)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x144e82502)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 82 [84, 86, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf0dda256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb8569236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x125643274)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2844e88d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10a60d418)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x124898)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13f677282)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e27c4c897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xff5f725e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13466127c)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1422744c821) (leaf 0x2bd))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13683c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xde17c2784b) (leaf 0xe35bf24e)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1021fc3d83f) (leaf 0x149e8c288)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 63 [64, 61, 31] (by decide)),(inc h 43 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19224444809) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe7dc8250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728e3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11b62f26e)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xde13c1780f)) (.fork (leaf 0x1422644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xce595242)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x137e684ce)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x10ea1b)) (.fork (leaf 0x1a224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12d8aa)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbf57723a)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13c848)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023f44087d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x134838)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdc5b1360)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x142e7e4fa)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xeedd63aa)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb6565234)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12363f272)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba15426845)) (.fork (leaf 0x17a2744d895) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10960b414)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xd5da4246)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13de74282)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12f8ae)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xc6d8623e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13365f27c)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822844f891) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114e2226a)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12789e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x148e8a288)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb255d2b8)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11f637270)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d81b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04406)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd1d9c336)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e280)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x87)) (.fork (leaf 0x1a626c49883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef25c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc357f23c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13d8ca)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xdf5b736c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x145e84506)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e27c4780f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12c828)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba56d236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x126e46274)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10c611266)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd95ab248)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x140e7a284)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1005f93f0)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xca58d240)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13f84e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3946a8c5)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11762744c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x128820)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14be9028a)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x240434b4ec78e8a1d1c7114ec58d421a6c7134ec38fc21a3a760c2c707493af637b8ebc9d7f0a7c1424e0f9c1e1b8475ec6fb1c4d3aee35b86bb1c453ae634a88669c1f21a436e8e0f0dc13ade104820f1c493ad66758cfa9b5336a45974eb39b522cb2758cda916553abe6d48b289d5b36a45934e579cae292a755ce5714913aa672b8a469d4f395c5224ea59cae290a726ce4d14793a8e7268a3a9d43393451c4e9f9c9a28da74ece4d146939467288a1e9d37394450e4e999ca2286a74bce5114313a567288a169d27399c5074e919ca626fa747ce5313793a3672989ba9d17394c4dc4e899cbe267272cce5913193a1e72c898a9cb7396c4bf4e4f9cb625f2731c96f1cc6393c4b04e859cc62572741c85f0c593a0642d85169cff21740d34e7d90b2063a73dc85d00e939e642e80469cef18a43bf4e75852e0a12739c1a303f539c627784f110f139be43586110f221d62736c6110f22190a735cb41168639a631581a510cd36a65918e2f1649392e35686b110f139163a4874b1c45391e4ca89971cab11bc03888689ca3284c7168a149c9b28c42968a329c9328844508a229caf28fc71a8a409cbb12944324da7940227fc44d89d89ccf399c4f689fc9ccf399c6d38e53138239844d98e5d134639644c98e571c9239347288e551c8e391467c8cf71245391672289309c8f391c49f4e559caa2522728ce5112ad393672689669c9339244bb4e579cae26126d3ce531cc2397c72c8e5b13aa275c4e289bf135e26c44d3899f131a25fc6d38e4f1c96257c4b0895b129e36a44a64da792de369c4b54e679ca6398472f89e913d6276473289d1137e26c44ce89951126265a732c9d9138622644e24e639cc6252c714894c9cc7392c4a74da789a62182729c9b51c6626da730ce5f1cba268272fce5f1cc2394c7278e4b12e225cc4b5895f12c2256c4a78da71299398672d89809cbf39644c74e5d9cba396c72b89829cbb39644c84e5b92f238c44bd4e59930e38ac4c44e579c92394c4ba4e499c9a39244b24e4d9ca239344aa4e519caa39444a34e559caa395c67b8cf51241395e722892e9cab391c49e4e539c92393c4b14e499c9a39244a94e4d9ca239344a24e519ca2394c67a8cf3123d394e722892c9ca3391c49d4e4f9c92392c4a84e499c9a39244a14e4d9c9a393c6798cf11239393e722892a9c9b391c49c4e4b9c9225047258e4d19de33b448c4e4d9c8a249a725ce47126939267248e4b19e233bc48d4e4b9c8a24a2724c9371c8f21744994e4590b22492721c00911a2002a720c009119e002a71fc009119a002a71ec0091196002a71dc0091182002a71cc009115a002a71bc0051112001a71ac005110e001a719c005110a001a718c0051106001a717c0011102000a716c00110fe000a715c00110fa000a714c00110f6000a713c85f10b621d2712c85d10b221ca711c85b10be21c2710c85910ba21ba70fc00b10ae002270ec84b0015386e424800a9c331fe40054e178fee002a70ac641000d384e31f80069c2318f40034e0f8c76001a706c639000d382e31b80069c1318d40034e078c66001a702c6030005380e30080029c0317fc0014dff8bfa000a6fec5fb000537ee2fc80029bf317dc0014df78a7a001a6fac53b000d37ce29c80069be314dc0034def8a6a001a6f6c533000d37ae29880069bd314bc0034de78a0e000a6f2c5050005378e28180029bc314040014ddf89fe000a6eec497000d376e24a80069bb3124c0034dd78922001a6eac48f000d374e24680069ba3122c0034dcf8912001a6e6c487000d372e23080029b93117c0014dc788ba000a6e2c45b0005370e22c80029b83115c0014dbf88a6001a6dec451000d36ee22780069b7311340034db78896001a6dac449000d36ce22380069b6311140034daf8886001a6d6c41d000536ae20d80029b5310640014da7882e000a6d2c007082a00126d1c007082600126d0c007082200126cfc007081e00126cec007081a00126cdc007081600126ccc003081200026cbc003080e00026cac003080a00026c9c003080600026c8c003080200026c7c00307fe00026c6c3fb0011362e1fc80089b130fdc0044d8787ea00226c2c3f10011360e1f780089b030f5c0044d7f87aa00226bec3d3001135ee1e880089af30dfc0044d7786fa00226bac37b001135ce16080089ae30afc0044d6f857a00226b6c1b7000935ae0da80049ad306cc0024d67836200126b2c1af0009358e0d680049ac306ac0024d5f82e600026aec1710001356e0b780009ab305b40004d5782d600226aac1690011354e06a80049aa3034c0024d4f81a200126a6c0cf0009352e06680049a93032c0024d47819200126a2c0c70009350e05680009a83023c0024d3f811a001269ec08b000934ee04480049a73021c0024d37810a001269ac083000934ce04080049a6301fc0024d2f80be0002696c05d000134ae02d80009a5301640004d2780aa0012692c0530009348e02880049a43013c0024d1f809a001268ec04b0009346e01680009a3300ac0004d178052000268ac0270001344e0028025000d34460028023000d343e0028021000d3436002801f000d342e002801d000d3426002801b000d341e00080170005341600080150005340e0008013000534060008011000533fe000800f000533f6000800d0005) (ReplayFast.packedGroup 6 0x21b441c85831f6140e62ea846d099540de540856d150540d67668242a0670b4471050318fc640be3df89070f6d3fbe7f7896c9cb339644fb4f0b9e1632fa816cf0b1979391e72389989fb73f6c4d4502b8fb21efa814c13d11460502813cc990fca326a812c0bb1aa604fa811cb9504222e5a7eace2b1fa9408656785af15a1407e5f286fd17cd407656785b515a1406e2b9812f1c4e38dc712501996123fdc5835017972a1a8c5cb50158506225c14650138bd21712808c3690fe2219a807c44110c140363e68fc8a01721a414b82409f9b3b147e68e26a01304344315007851222e414150058fd63e4c3db500390d606241e182f4a0031be437a88789fff21ac0c2831905f13ff614882af05193b462418ed09ff70d9c06e83429ff3151c2a58e229fef21942f688609feb120c26b4f239e4621b2731c8630a563dd2749c0bf02b203b2732c03301d9394e6db8dbf0ccd398610088669cbf156c2ae8e229ccf38a420f4e8f8aae153c7114e9184aa2f42728c86b062e3ba2726c6470f9619c272bc26504c221da724cb9504422e5a7f8cff11c92395c7268e9b145e39447488e8f1cce397c7308e53141e28447328e93138a280425589969d2726744d88e93138a28044d384d110c13a4e4df89ad137a274c4f289ed13f13a3e74789cd1d26369c4f04e919d26369c74889e513f6399c5084e499fc629627f8ca6b14d23fc47248a5a9fe33a6c5158ea31d56396e7f18a569d373a6c72d8e5913f63fc474889e69cb7283472c89ed13ed39667f889e313c239947f9ce8d13913fc67468e8f139d3a367468ff11fe6396472d8fef1cc53fce723899a9fe33f6c4d54fef9fde21844b4844112d53fbe4338fef10c225ac21f89689fdf218c4b5804512d13fb658a8e39162d3fae5a78e3716a13fa65ae8fe916ba073c5af4fe990ce192c5af4fe790c2307c7948c209f4f323c3e98c909e173c2c65d8f9d19713c2e4358f0b19763e9c65c4f0b9e1621b2744ccdb1c8233727f2cce31c863392748ce8f13a63a447ed8e61135d3a3e7478fe51c8e3a227f2cfdb13593f8e52688650abe293a7f0c86b058a3b4a7efc52b0bc6168a7eecacf02a62b427edc9a51e72269a7ecc9ff140213f427b8e269faf2e3c5d18ba5172a2e5c5c488bf16fd3f5603480609fa738cc7124fd190da20642bc880a9f9f06740e481749f9b183c3384fcb8e1e1c2c43c4fc98f7e24243dc4fc78f3e1e227e2cc6f063e31c27e1c7091f753f0635f846908c53efe24c849b1c453ef63e587bc9c0f218423b84d91bb61682705ce0b1c0e3eee4348fb712161b8a7dcc86b0eb223fc3ad4fb78db621a27dac225044638927d9c8630bde14947ba4fb190da2014485880a9f5f38ac7d6806500c13eb66988d3302753eae6a08d3b02753ea63dc88f30f813e9e1da8fa59f3a21aa7d1c3a110d93e8643688370e7a20127cfc7350e6e388a7cec81b077221b27cdc86109b6373c7ccc4e71c4d3e5e06e8f95816e04440794f938ca2194c7114f9186320c6c7124f8f85be0b747104f8d90ce081479488609f171aac35a8e269f1321a437088ff0dc5373e43084db1b9e135a7c3c6dd10d13e163ab886a9f0713e427d88789f031e4c3c7878d0f22389c27984f510f13dfe637879518e13df638387091c4d3dee3e5864d0f713de609d8891027d3dde05c8ee89eeb15944314f7390d60c6c05c82fa9ee311a42634f6590ca175c7b24f0b997232ec785881f10d13dbe2db85b110f13db62b488d90acd3dae43285e50b06172a7b4c5d70b8d3d9e32687490f713d964328541093a17a42e44f63878608e27b0c5bb10f13d7e3cb879b10f13d763a0873f1c453d6e32686689eb307fc4334f57950e2a727aac4e909d63c9a771c5231dc53d4e25a84af1e363d4646d84e09e9f21942a085ce9e9b1b944344f25858e3c9277dc82b1df53d2e19188769d8f20e4291859b0b4611f46fb88391d8e3d263c189010f0d3d1e76787829e8b14442844f438a4e1dfa79ec6a91e7938f66518e3d19493d065f2826917cd3cfe6378c710f3e1e847134f3d89d61ca279dc5d710c93ce624288609e6f2edc5e64f35985a38ec6174f338fd61f0a796ccc51e593cc6395839f076621aa797c2cd07393c1e7838cce9e5b3c1c6664f0f9e1e21a2795c78f0f1a21e2794c7270572219a793c831104e21e2792c3b107453c8e1d188ab07353c8679084dc9c23384470a86669c13381c70486669e43236426f4f1783163c5a78fc8390a461dfa78ec5a90b493c6e25784b509b93c6641885eb10a93c5e30c886a9e2b0ac44334f138932118a788c3b707413c064218f009e1f08f4459823e9e1b31bc18e8c709e1732e41e28cba9e1319a448286669e0f332471f8cca9dfb3bf44304f058fa2191c2a487ba9e0716342c58e229e0314ac2cd4eef8d863bba77fc861096212e426e4efd89ae239c26c4efb906a21e277cc5890b0e388a77bc5d7093a131a77ac5490f7d3bce00c80789de337247114eef8d82388a776c10f10c53bae34e869f10f13ba617c88b305f53b9e4338691120a1a3a707ce0f10d13b962c18ee39072166a770c20310cd3b7e2c1886c9dbb38fc1ec4edb873e21b276cc6451daf18243344ed5837e06e47104ed390d60bd417e8d4d06323892768c83b0b353b3e2948e229d9b099c1318e249d9704244314ec98d26)) (q (ReplayFast.packedGroup 6 0x1dfa8a0ce051bfe1dfa89fcbf317ea3d045ec8bbb178944f60a881369d0b31cc742513b989e319289ccc4f18c1391e6208c151c8d44de5f58bfea26b2f045ed50d397822f5286dcb9b175d3abe7f48b849d5b2dbc5c24feb96de2e2a7f6cfed1fd53aa656a8ae6a1b32b5457650d1a1a22b0286fcaad1581438e5568ac69d2b3a5454e4fe39fc629e2873ca5f14f143a67f18a72a1cb297c5394fe79fce43948748c429fcf3f9c62850e5a1ca391c8738c16a1cb43848728c00a1c343848718beca1c343748708bd6a1bb437486f8bc2a1bb406486e8bb0a03339ac80c8b9c9cd73fa47358b869fd33fa486c8ea91d5a2ce27f4cfe916e1436686c8eaf21b62bfa86cd0d721b22ba286bd0d521ae2b5a86ad0d121aa2b0a868d0d121a62aba868ce9521a22a7a74ace9d1d2a2a2274ecfe31d3a29d27f1cea51fc6298279ec70d1c763cf280dc56f0252406a899c8650aa217a425485c4a2632144318512f909e1462896c16702c944ae0b38048a2530aec0d44f0b857601f2744c37703213e9e1f5832a9d1b0fa41554e9b9d363a327edce9b13e63f6c7d38a069d4b3a6c7528e8913e938f671e8f0aa1df43bc78550f39c7a43ca893d0ef21e544966368c7ea24731ac63f512198da31f288fcc6b18f944766248c5ca237312462d51199816393a88bcbe317f144565f08bf8a2272f8c5fb511197c22fda887cbb7179d44365dc8bcca2172e445d3510997262e9a883cb91175144165c98ba8a2073a5c5bd4da995e636a2880caf51b5143fe5668ae0a1fb2a9455c50fb954e2aea7f8cff1152943e67f88a929d1b27cc7524e9b9d363a344e54e9b938e277a75accd31d693a666688eb49d47334c66b4eab99a2335a87bd0f714f9396e87b8a7a9fe343dc7f88a7e9d4f3a9c53150f7a1ee396c7558ea31d323a6c51650f79d4e299a87acea714c93ad666a8eb49e0f331c7834f0b996e3c2a879ccb51e1540b6659902ca1e332c48164e3d991a38f2877cc8b1c793fbe6448feea1db321c7f74e85990a3a12875cc831d093f9e8748c3e9c9f30747274e8798363a1a79acc191e6a3f9c6134f359e6a30d2874d0e721d2304c7f38c22a1d33cd461850e797fa43965f490e397a643865df90df975a43765cc9019970639ae7f48b6c9d2f2cfc74b4e9f967a3a7a750cb3b1d413fae59b8ea89fd33ab47f48feb166a39ac5a24feb9fd62d4a7f4cfe916c136a65828da89d672c0c7594eb196023ac27f6cafd1d5d3ab686d8ead1fda2bec80c8b0a9fdb3fb458c50db95ca436656990d7957e435655590d3953643465428e9594e23a767f18a5c9d4b28147ed4fe39f4e3f8c7528e9d144a280c74a4fe39fc629427d3c9f11d13271c4ed4e8b92b63a2a7f2c9591d153ad675a8fe51d1233827f2cfe519d13ad675a8fa71d12337a7d3cfe519cd38f671e8ca11f4e325a71ece3d19553fbe7f78c9f1f4e32527f7ce3d19513a167428c9d1f4e324a742ce3d194d393e7278fe71855393e79a8c389d0f3a1c7f38c289d0f3cd461b4e479c8e3f9c6124e479e6a30ca74bce971c8e39ac5a64e479fd62d6a74bcfe916d13a7e74f8e971cd62d2a74bcfeb16b13a7e7f48b669d433a8474f8e6b16913a7e7f58b569d433fa45b24ea99d523a847358b469d433fac5aa4ea99fd22d8a6d4cda91d5240645894ea99fda2c82759ceb31d5240645884ea99fda2c7a758ceb11d5240645874ea99fda2c72757ceaf1d5240645864ea99fda2c6a753cea71d523a645148ea09d4f3f8c52a4fdb9fb63a9c74f8e97144d3f6e7f18a529d173a2c7ed8e471d0e393c7428fee9e533ca443050cf8c3e3f1a866ce2b08ce118a720ce4110a5432e715806700c13f3e7178fce9f0338b416580b3015d3f0671584991f813d167168f449eef21ac18d8f769f071e343c78f831f01390e72188549ea73d4c4304f7189423dc2864cf2905053c4e7158f129e373c6c4304f199c863c62863cff702c539b671b8e6ca18b280427689fea187096c45b825ca18334ec6988258a17f132446f84cea17b0a74720834907be0fca85dce350636030c08880b901ad42e6077889d01e142de1cf886c9dd33ba443550b5873621b2859c3a310d942c671c85f4a15f15a443150ad847221a2855ce2f0c0938fe71f884ca15338dc32150a78d1e219a852ce4107e5428e2e58864a143171c432509f8dc621a284ec6df10d139ee79c8e7aa13738bc0ba50999c621152764cec910cd425e34c8866a12b1a4c433509385ea21aa848ce2d015d423e11d8868a11b08f4434508b848221a2844ce3b0585421e11f8868a10b38d429f50839c560182840ce29005d41fe0858862a0fb0bf4435507b85e621aa83cc2f910d541de17b886aa0eb0bec43550739c6a035a838ce3100ad41be7168508a0db07f4433506b8eb221aa834c75d10d5419e7208852a0cb0814433506383f6219a830c80b10d9417e7218854a0bb2014436505b8b9a219282cc75510d5415e406886ca0ab20244365053900e21b2828c39d10d9413e26e8860a09b38ac231504b89c22182824c4d710c1411e26f8860a08b173c432504389b62182820c5c910c93fce2e288649cb3390c1fe4f9d90d61f5c7ce8f849d333a6472c8a091b4e27fc5008a0b09da27bc4f989dd1fe6270c72e89c49cb327b472c503f90ca171c47885caa07b07240e88e20a077) (ReplayFast.packedGroup 6 0x1f143e48878a5b721846cf84311f354b660d18256a5af389c8c0861f0f09450e2bf858110c6178c29591431c46466c6d58e62a5ab189490952d38d7a1afc71152d1a5924b3e6b28e24a59b00ec0ac915e9e1f21a47668f0ea5972b3c0a88ad0a59309ac1388876a58f1f8c3df52c58382071471052c390da160c41d905ca367160c8d952c185360a2295fc86905363c3a95eca0109da27fa95dc9c3093e271291dc869177a3d0491d52b9a3021cb47a452b790ca160c4328f6b0bca23bc2e252b59efe31e2959c20b041a21da958ceb703364192922c3c324894abe5c0886717462e94956d02317124aae5b58b72a5530a6c14552a7a41a4a4c626886b1702219c5ba8b89174a2ed45e48bdd17e6301c7438c4718ae4a8c6298c451e6a300c5f78bd9178a2ecc952cb9f1742408c5b58eaca547409c6349247224a43cc87692a19e0e43c47969290a53f167447a859a9b4f17942c08da6a53b4a6494dce5f0f6d4a6632286491c454a5e0e1829f05094a5615882569fe31f2c3e050f99fca43e47f8923514d93fc672d8ff0a41b30ec3a18c3c9fcb288405f8a229d173a2c2158fe4a41348249068868a527304438c8c0ea523336475a528f86c20d0a946d03714b54a2e0198347251302f4076528790021ffc3bf52858e123eda792c86d079a3c92941cb81171145c608891709c0f218423b8e070b3610dc76752819e72120c12c527f90721cf4407527d8c0e186c8554e0d9c1a1e1a93dc1a30562097a8f5d1eb10c549e641d8847216536c68278db1209149de27484eb10f149d643084e508ee412a939c8df1e9949c64308e2708663e6a937c86109ca11dc827526d806200fc840526b8562219c7948ec52402463a934c3630685492e39e88390fc2148c9258786a4531f2c91452678cde19c421587d301d93c4e23e8f12a4cb18a43c54e198fb238643c44e418f9e3902931c17f24bd498643387eb087a429a92fc19f213549763e5886aa4b700d4840525990c2120c77e51f380e647ca706ce0d0efd495e0e5925585624052929cd511c4949465d991e997962f748f4524f9d8a389c3088670a3ff47fc338524d842e3892925cdf70b45390e4198e42a49331a489291e1248f31e463d8f0d18be318a922c06f240d490e6318c74a4832b3c2dc8ad0a47f40dc53790e4a47b48d4545523b978a3f6e5ec8bee9b4f11f42cd4e9b9d36369c7ed52399c663b1291bcb73171148d65408119150548ce5f2827517cd48c67129159006e46a2917c8630a421e1c6fa90aea45b314c631522b8b7a389a914c86b0fa6485a901d20310c5489e7558e989b67218c731852b1b65489654085731505488e5548ab09be7218c28f90af1be61692910ce6904bd487e431851f0b4637cc857521d9ba2389a903c0bd02713fe67fc9206a4371d249095219959e16f45684f7d97ca3df45f35217817a41d26f4c5a11bd2166a721c7e71c8548563e887b89bb33d346ec8f86a4271824855521186de218a907c1cd038e388284ac4332129482e9058e22a41b2cc478b8b32a41738bc71052099662185c59951df862e477a903c50b20dd481641d84831da237a42d052038a561f8c7318db39b6642ba900c8671e523b242198860a3d3445c89f9119180e446c74391e8a3f3169c8fc51ff91ae19ba8fec5a9236147ee30a8e4ca3f316b443c51f7979247d65ee8bf2a3e7018c84151f1808645d28f7c8671d8a389c30e9096a3db0a6c14251eb8fc6398a8f4d11f188e47848f3cc5723cb319c63c51e3890621828f0d12721da3c1c8788eab1e5a3a628efc31510ed47762d58e26a3b71f442a187e30f75476614488bb0509475e5588ac4a3ab19ac47d866ca3a73b1471386111c9946e6213866b237236fc46e84cc9be33e146f89068a3a3108c73351cf9bee37ac2d151cda096238c82151cb8f9618546ddc6691b7619c28e4c42709ce13328e3c86109ca11e482751c5876e41428e1c3471ff5470621487d70cd146fe23f904ca37b1c44214846d0bb6131a8ddc52b0906210c2cd4fa5878e3e928dccdbf1b7613228dbc09101263882808d01106ce429a8dac7db0f8a1f028d9c3cd079e41728d8c5230b4546be3f3905ea35b1f6c8d5c7c70f8146a6077889f01e9469e434818704c6422a8a3cec50b6e451a8d2cff311de428a8d1c1330262452a8d0c8630fde398a8cfc4251ccd46760ae90a2a33715442a68e22a33302c40629090a32f02c406c9090a32b154c3f587b6a32737446ed904e9e8b15147a2519188d613942654f1d8a463c728c7ce271d8a187c84b518d8e5e1cc4711518b8c1642aa8c4c5490ba1461e23b85ab230b169447685a0a307046c08f8ecca3031e443c98e26a2ff11c4866517d822a45ee01c90b8a2f315243e687c2a0670b3c819517790d602f41aa81892006230c83d51758066024c06d9080a2e7068484d4f259e4a21b28b8c0b901e545be787916501e545b643683b70b0a3e8a8b5c86d076e04cc7d1516990da0ecc0989050a2cf05fc84d516582220454766516381be3fca8b0c2db05b238828afc355017a457607588a501d9456e07a915982220454712515780de42b28aac15d1ed5454e01c811501e140362a4900ca2a3056405880eca29f129c826514d854a1c4c434514b83a6075471051498e721cec71151479dd616c476251458c4642aa8a1cdfd1c06))) (q (q (ReplayFast.packedGroup 6 0x4f5641f905ea7a721141e6877ea7a302dc09480f2a79f218c7478f74a76b218c21e93b4a79b11dc158926b2797191c43353c98bca127482751898bca12748c453c79cbe179424e85d0a78b2fbc5f8901f17a2434a9dcc5992771403e8078860a78714ac3f1877ea7732184291859727714f0643085e109d2412a9dfc06f02714ef621c843720c54eee14e8876a7733e6482553b7852e0a329dac8630bde398a9d9c46b09ca13329d8cc751fdd4966430872124b14ebe08e81211d994eb67d29056a7572b3c0a68ad0a10f21a4843889521154ea67d28138a74f17947f94ea190da0ecc82850ffa1fe2af45644dd58992375426352e9833a0ac412b505790da414c47c9056a57721844f692bb1d35393e72792e8a237393c88d4eb19d623a8272dce5b151d447687b8a90a5d34ba488e4e97a5d2316279acf3517d6301274fce9f24123a5c5be53a59d3e2de2975ce9f16ed3cd679a92ea9d0f302474353a38fc60dcc431521186da219c3fa9210a31f463c43353a19e92219c3c387830fe639a40fd525f9a0a497a9adcd9726b54e7e81e8e2120664caa931c1c724c54df66cb937ca2af21a41e19156a6373e9498d52db9b3a4b6a96ac64525a94e7615881bb05154e6e6ac822704bd486e326921aa4bb05ec0c0817f24ba19c2900c2b12401466606c9198a73321b440b872d100d4b7e32792de9f6b1a947da86a724914c2e193930a9c871c7c72151a5a34a21929cbcf1710b20632873d0f521cd4e562f28864a7270ac40d1825ca72318543e58668a71f20ec82a538d90da3e3c828538b884e19ba9c4c81710d94e1e05e8136a70b38a47115383980e3a1a9c0c43d1ee94dfe3a1873d20a1497e8b0925ea5bf10d496f52e1886a4b829becd930d6e189c9ad537b8c42480c71353799b6648bc713537785a60b5471053758842399a9b9c6152381446688c911aa6a74d649a988769d2b3a7474a8f57246a29b2807d00f087e218a73ecf171cf945e639587e122f14dc65f7936fa5d6300c79a536d9a7a3fca9b5c7a318e14da6540812315054d9e69d8d4102794d9626588d3099934f62c0857f1c454ad695e8860a52321ac6258c5318d244948938f0725223cb487892b521d934de69b8d3ca6c7179443053619046419a9afc86502ba4d7682088f721414d4e5ca9353172d4d6e7cf860d21554d665cb8b9504364d5e80b8866a6ab2e5445f8b96a6a71a8c10f8866a26f44dc72353518caa2e5a9a7cf7f18c631346294d3d9a7a04ea91ed0f514de29dc91e8862a69b21942ee85d321454d2e2ad87410f6d4d2632387d30f814d1e07a888d01e5416e4328ff311d2416a73bc7e11ced4d160e7864b10cd4d0e6b48e24a68304e469c813ea67f2af48108ac515b14cf68818aef22163acc79b8e9f22222ddc88c8b8d22362e8c88f8bb5224e2f247838bdd25222fcc7968c0721e23a1c99dd0ed23cf4ba48f3533998f243b27ebcfd7255d4cde01b811501ed4cd61db83a4a0031f743f49000a6672b3c568901d0b7e21e27f0c86b0786061c7f0533195be2af4562532fa3021e1a996c8671cc222d47ac4f219e422182995c19d22cd4ca692092191c4d3d2e05880f69f8b31bc6388fc51e954c9e095812d10ed4c2e1928e250f3e4c2a992d2e918ad4c36070930ca64722bc846532188d6389a82cc0bf20b14c7e2c1883b101d4c7612d88b504b148863139220a63721a4151806f21194c662f2859aa62f1e244758782a62b175423684c6a61b0d3498653138b0620e440753118e124604987ce3104de3892986c03b01d94c2e7188e26a613189c855530781624c160ac8138a607087443b53018fa21f0a778cdad1c023bc2709c867202e2e7a6ddc6711b76384c71352ff9072417297ec71905194bee5408a83025204bc7124f9989ca3e6297cc0ed1a9203ba823c8612086238482352f78272352c09e52f5887a410a8b5cd6d1c493cbe43683b11e5d403e022900f10cd4bce43692f322d63e3a979c86d076e42ca928c3b72159483643180c3022241fa924ce351c4d409e95488bd25814276386871710f14a6678b9299215549ce4349273213947868f0902724914786435902718d2449495a91e0a527409c949920d174a2ed45cf92509d4f3f94537886314b648d47538a77151547a68139293241a47a2978d02723c143be81390ee9fcf4a4c9068fe51d1648247f38c60a2334a4c88c4e47a41a4a4c7234e85a04e3a12875d02721d53cd69498f34a1eb3f9487a4feda4123fb27f4cfe524123a2c7f48b8a9d43482475050d79fca3a2c86b8aec9d3f482474f5103a412440a72dcfe51cb54bbe7f28ea69fc73a2c7f28fe2a1ef3f9487b50dd9d1648247f290dd17a939ae7f292091d1639aa757ce8b1fca482475750d19fca3a2c86850d59fca3a2c86a50199d163f949049019175d43a67458fe521d14bb67458fe521ae2b9a74acfe51d163a5274ecfe51d163a72752cfe51d163a9274dcfe51d163a6a87ed0f921f943ee87c90faa24f409c8934e3da04e38f2879d02721e53fbe8138feea1db409c876511da41a447288dd20d22353a1e9498e869c9f4a4c6068e4ea5d7483462252e9a41a311a973c4a10946388a972c71720cd3c5e30b8f1710d14b8e43291330bd2154c71184a71fe534860768d2101e5404e8098864a5c3126c2ab8e66a5bf126c2ab919ea5bb) (ReplayFast.packedGroup 6 0x4dc71290c11cd220e43c44e9590c6178c9f3546186ca5314a67510d8b0652baa48cbab2922443299ecbab29224cf2a14d4912851489ea488bab244d5216a4294611d2943de5d59461290a43dc72392091d163f948708bfea523524494851e1a9224782951d49125454a4e5d5949125254a9ea488bab254d47a6a4891e8a5e352449784fe797565184a4290f71fcd436e5d590da9fd35214a3090f71fd1435ea30948521ad443e5d5910e9e6f2eac79b4fe3a8c23f8a86ecbab28c2521487b90dc9cd75184a428e6a9d5f5184a428eaea1a35184a4290d0a1ab5184a4290d4a1d3518487452eda8c252149764e9da8c23a7274dd4611d353d5ea428f56a1fb521487e50f9a90a43e45528aba9e0f52447834f2da9223cb2a6bcbab17655356a428aa2a9a7521455054d197562ed2a67d3bb10ee0ab414654cd8c4a4d6aa65d4af017a531c2c194aea98f0ccc196873d298e53267d283b320a5531e8498817262553160aa811301e53cce2a987cb0e66191c79954c39cbe1f0aa60c7110856131aa5fc0bd07660bfaa5ec8670c3e463c46d8eb8a95f21b4a578333065a0cdc19a93a31d4202f41d994b11e4645a409982ff0e560f3442288c90f0e1e2429585290a4639a46ff886325ce426c1b38e2110ce38a48678e231b8e52ee43085e51f3252e67a8904ea7433d74294877ea51f219c3908437214d52be199832d066e0cd49d194af251e4e8443354b790da0e9c1e490b2a74321b475080bd28a20ecca588f2322d204cc17f872b079a21144648f490f1214a4734909b1c4238a471184691e262182947c339066a0ccc19b832d251e3fec43185532746178c731900f056221b4a58872b274152d62908793288952be199832d066e0ce419a93a3295e219c7fd928f10c6154c39f82b10bc6398c80793a0a3bb16a48ee53a18a5621b405e83b329623c8c17f88450f2a4e82a59c0b3212152c605e83b3212552be39f92d4a38f218424e8721238e49c280cd4851756518473590db29264062950d49121e64a82a56c0b7268e353c09f4de78bca3fca6f0cde11bce3e12a55cadb1552437aa54c7cd0a921ee2a53c7d301dd529640b806f10d1528e0a48876a94310b48e850d9a1b23ac2a4fc73d207552760618312a9371f2c39987b89adb35b46a98e249a4b34fc69293429cb30adc72c549985de0bc485654978e663fc2a4ac0bd2845524e5bf9355170152466608845198543eea428aa321f54cc65659330a75f21b439e9060a307460c9d78e56a91f132c46a84ce9b7f12744304e539ca636fc483866ea91b05440a68e24a91712744305489879a21149e154878ab2037c4315485952e520454c548390da0ec482854818b0a2192797c86d07ca3cbaa28d4511d4151fe5ca86ab172d515e4369457216951f683e88a320f151ee9928c66a8f3154c818547790d61e4483454759d523fb2a39c86b03120ec483e5471a1a644daa37cecd048551b61d9813ea8d70b341d99216a8d302e4078546790ce0d9c0e59062a8cb1c641465463a8c221844f692bd1d393a967529461938639744e2545fa5d62e32a2ed3832675485e4358347242d516e326864f1c45516643587cb20d1515e4628fa2a8ab14ac3f18e0ca8a70b3475054518b0a2192a27ceb7028e4aca9cfc069273d51361f293d89d4b3a9474d92bd13dd512e3e98666a893195c32c84c6a88f156c83754458f0a240c3c35443817e02f47c25441852a0a1a8ddc5ef23754eee14993baa49309bc3839248a87f21942ea903ea87b3ac456c8aea9f6b2e547da8b96a10b16c4842543ba6de314aa1cd23b26dd50de295878aa86b42b469d908a9d6343dc7584feda1ee3fb2759d0f71d65440687b91009b5343dc6d44e6ba1ee39aa757d0f71d5d406687b9018a86721ac1e180bd20f6230c849543190724f0a924d2491c4950be0cb909aa85b0a8c434542b8e7a1f843e0542998be3a5c63391e1224a314c9788c4d1efe31e2a13c3ad21494cf687b8ab721fe2b246d492232679479e69682569a6b097c69a8256a21b2dcc5c78fd7220a2ed48868bc922222f7488c8bf3223e4e0c8f392f09faf2e3c7eb5425a03e2f42911cadd266240849115423878604e2a10cfa5103204e2a0fc7d30e9a1d0c849541d886a4fca6f9cdf311ca487aa0dcb950d4e2e5aa0cc3af2149505e3bf890f0f0150561828c5ea44f43dc62f90e315b22bac7588b7317122e7c5d98bc517b22fbc9b78e9718ce449486f8ea91fda3ab486d90d3226e31546318c7b21da38f478392271e5a40b4875941398ea31dc7bf8c4d22715046637940f98e21e849fb540d972a2e5c724924ca81705742634e0f9c1e21a2a04ce371c4d501e6a6907c9c1f4c847075405a30218843c450cd88ea4332a01cb951f162e5aa00c52920dd49fe2bc927ea7ff4e8c19687bea7fb1cf43db53fb86d6219a87bcaf902ba2bda88ed11d21ee4fe453b50f7a1ee2a3a9fcca81150629bc4548a6ca7ef31bc9858c70a7474e8c9fac7e110cd4fce251919ea3db0f948f653f18bc621929f7c5e320b54fb66de8e26a7d73e9440b908ca7d3219c0cc825f1ad23b826aac1391aaa04ea9f3c86527cb154c82d53e3807a056407a53e190ca178c2aa8ff2a7bf129c2548e22a7bb045c0898876a7b711a482653d985624eda9ebca5b21ce2a2c546923514da43929dbc1bb276d)) (q (ReplayFast.packedGroup 6 0x4c4aa7dc15f054e5062a7cd4ef21a553de3278f029d5f3abc80c90db29eb408c5b554b1a96221aaa79c2a110ed53c69a994ef9d5a436aa76c609261153ae80791eaa6f7210c431937b278551061569440a51f3e4c94754e9a01e4202a73ce451f6153967c994549e273be478954e390c21c84241904ea9c338dc7cc4fe79fce3cb4742902ca12302d484854cb89ce42fa980c647260146262c19188a9bf4ee4a6f547da8fa21aa723c5811c8d537647693cca1934324a6e94cb10ca1af435f88610bca397c82d54dfa79a49c2a65d0c9299621ac43288170e664c4aa6ec58310c9536e7ec8fed290a437c75450c9a192219424e8860a193432443250e1806a496c07e80f09c8f12049ed50c9a192391c2a985e320b5391e19a83331e46391c87094cb10d60cb419b83392746218c934872b108a4ee49e6828326c653667949270a08b057482250e1866a0cdc4338e4705620a0a7c4cebd08d63e22a66c49d10c1432686488631c8e0cd443688650aa65204a65886b06664e8c85a94cd066a0cdc1588282a99b219c39588f72912533473151458c1a45127f2cfef25413a2e6ed8e26a1934324432849d10c1432619a83332902391c43294cb10d60cb419b833924d21cac1b38867274642d447b8845279a4ee443090c924e14ec638886150cd148f6392871d1e55391e4328e47247a178c9f3523d9c8e48f4a65886b102e1cac9d1886306ce219c9d8883924794ec640786bf0d7a397c7ef517fa466389490ecbe504de2f9a7efc7cb0c8e1f0a90fc1311c7548f6432923d10c60cd41998f23061a532c435872b1c8e4e8c2a988450a564fc46d9921f1fbe383490e859aa54b2e044338b7517124a9282fc72320bd48f67238e5d247a4fc443285531fe548f64308865247a1794723905aa79b367c6d18e94a4e349bc938537d9b3e49c291ec86114de4aec91e94d310ca48d472d90fb29aa2adc87f83350666532c4358e5d1e462af4564922322024aec4f693a30e560c341b38867108a4ee43da83370a92179452d90e51eae2acc562937d202a4f349bc926aa6fb532c4358e5d1c8e0cd41998f2326fa4e8c395830d06ce219c42293b90a920cb42f2919d1f2e4c3c3da917f17f6296c55e8bd1257a1eb491a8c5f195e3dfc625833913b2434456d8af11d663a7c9d886d30d961b44366913128863e649b253b197764ec2904ce3322b14ec65bf8ae321462bac2ea8eb115524e949768b8d1fda44145ba8f371fae2e2488894d11c2644645e494d7223e2f745e2913f17b24e0c5f7932526de319c6298c7918c64ec4950530f97ca2f9c919930f1ef94ee66ce8da11d2945fe39594551cbe40462348f12a6fb1ed41b38867061a1cac9d1937d108e18a473b8721251e531c3c48de320223aec7118db522fe4602723ce4710c93e1e30a8f86a26321ac3099476a8ab183431290aa9c8f160c72353efa1be4bec7ab4d7b8ade15cc7134e47a9020ccc19a8e471f4a4142a56c15d0bae52b2723c8651c8e218c2a994cb10d60cd41998d7b0e56520485a93ef108a23dc9e194cd23414fbe7238863299621ac19a833327de35ec3959481216a372c42293c328aa39a43778dff1d0644c436386c4a99b1894a664e4790ca0cd4199836729964fbc6bd8867290242d4422886b0e564e8c7238dcb10ce15fc7c993b908662182723ce9510c223dc72e847726f3368c6d08f992096236c93753b99b3e15fc6e58e5d26ea4ee48a04d7ba90242d41e6886c9b832b3ca468ad0a7df219419a9481066642d4a65886b27de11ac6e08d7b0e56218c9d1855326f143067cc92db086235fe471904aa6f3218c42288f728aa4de26bdd48106660cd46bd54cd887634f26e0c33506664fbc2358dc11cba532c435832d066e0ce49d1926906ce219c432872b290242d42bf88451f263a54a668d931afd5336a668d3c9aff10bc9bace5f26ea388a74ad1810f123d2430f8d798a46389a6bdc86d079a42d271dc0b121214fbea4094cb10d60ccc19a87110c2a47147c35461908639da9e5c5231e9147168e2886c9f9b47542138fcca6cb4d94266842b01d952f6a5e8e26a07f1ae4313921aa17b3abc86d510d8f321e7443c53a1a742388aa65d4cb10c9531e4338eb911b6425a8cfc437233d43de89b90f7295f3d045dd54c18b2a164c3bf541398be318ca0950f1a1e23cb2a65d4cb093a21828dec46d237a530407654cba9961754a57857d017a531c35f86bd1cbe4282a65d4af2746532c35f86bd1cbe443485e87d10bae40fc431873d06ce4f2c3e150bda95e532c35e86bf1cbe443485e80bd065a0ce40799461077e0ecc1dd93ef27461cf41b2836727ba3ec44338e3b1062209c32387c30f9e1f1c6bd90a0a7df4fbc4315461a8c252bca6586bd0d7e397c88690bd017a35e4196833901da10ac3888333066e0cd48498e950c2a1f2c3348f0928b6219c71682b11f9e0a0c68a8d2f1c4135ee2e98878a8c352bca6586bd0d7e397c88690bd017a0cb419c80ed1a42242c19993a328c20ecc39e903aa8c310ac388909305fe40949a081390e6618543e588c91c4a3954050875f0f8638dc266945b0a1e3e644304d79865a0ce46bc835d01e6218c2eb903ea17b05748504e95a95e02f4199832d21260bfc4648733221a532c35c833706720cd49d18e9501e6354469090bd24d251846bd8d7f0642) (ReplayFast.packedGroup 6 0x541c433837106be223c158872b0e224e8c9ec81bb2aa60a3414e81df052607b40f58ee11cd206749e6956d1f0e486c81784691cbd55b6435872b2ada3c8c435872b02224f748ac83a92a3609c40a781311dba0b843ca82e31f4e0ca2ab6d0b9290e40ba9e6c7cb0e564e8c6c583c9279a219c158888f06be06ec146829d03be0a4c9dd8ee127ba0554734819d2ada4f4ca4380d901b614a43de906f1c41541e3239506a0df38aca2d54e597964f145ee936f222e44fc88c938328514dd6a858c70a8ab160c82d557ba7062fbcabd53cd908a21842f2849d279a537c32886530cfa34f480893a0a79b21149dc93cd28aa218424e85e51f3249c446d92752096389c23e937529ca15fc294906f2ac61ef2a5fcea527ae534c52d92ef223a535455b8abd1592488c5718aeeaa5304ec44e813c9afb1f4c7dc50ab9eae2acaabfc8652afe21b439e903aa1c300d48af539990da1cf4817855d273254743268f029cff39a473f557f90ca4e8cabf80bd07664384323957521c22194a80855d1cbe34f48088860aaeb40bca05d41f0f7543869d188652afe0ecc05e90e110ca1574a05873f1eba34f48088860a8174e8c5fd88652af2361c433888f28161574a43957f2aea29bc8558b6b1afa193469e88650ab6516c80888609afb2e0457189d91d4a4f5ca69923514b643947ab8ab3267e2bac7588b7317124bbc88e90fb29aa2adc87f8da9157a2b249118aef1d663a7c9d28b8d220a4abca68910f10ce0d7c15883b3017a0f746c38bfb17a24e8c6408ff10f82560c62687d3072a531483d8caf1afa2e545cf94d717962f7488b913f22324e0c99292a318a64dbc9e290db1d5a55347f650e1a05e1cfc3a0941f0f76193ca2d8d3d202221829edd4fd05d23b6a855c55d0ab6521c433835f111e0ac405e83dd1b0e0d540dd94c52aa642ac3268d3d0e221934a2d865f25ce11a49ed84c71e72057412d934725924562855d487017a0d54a62917d10ce06ec1af888f05620ecc1ee8d8727463fc43e0958320f6198c1c98d7d215607bc85c827f02224384a94540b8aba156ca438a5b25de447487d94d513b23a949eb94d3156e43fc5718da9157a2b249118aef1d663a7c91a957514de43947ab8ab3267e2bac75893a517022e3488292af29a2443c43382b12afe0ecc05e871107ba317c640838b07120f241c38845195e502c43383b3017a544c1aa81bb298a52fc84992b30f2a5604770540b96d62dcc5c4940b0e561cfc3d487b31eba313483b8d3d25ce11a480893db13de11cc8dc953f29ae2e7c7248711246a296c9528b9f1fda4d649a9955127ba055421591a8a81702f4ac1855d0ab61934a2d8d3d202221828dccc711e7e1e848dc84272616502c9a055839fe21f043e99092aafb219c9528b9f2afa3fb2ac0ce690f1155fe435872b0f9654743df864d0c9e397c69e901110c155f672493512aa153962ad94e51cbd4ff6640886b27fa53f4657557ba6de50a29c0c5e9270134667ab90deaaf355e44324d439a864ddc9078d19050540162f1855320b615fc2c08f5d200955e69d194312aea218aabbd54715b23d5c96592faaaeb178c2a9903120b61d0c39587410b0252c4a2d95738fa61eeaab8cbe517ce48cc92453fd98be21ac6258f7f2a7d50c643185e30aa621b4a1893fca93f527c436556f8a461e847a4556d83da07ac077537988ee4de2ab5d0eb2ad340b47965567a5965032ab2c1ed16d5558e3a78f48aac34b743df555f96ea2e22924c7092491557679c904aaab72e7ca6b8bc4aab32e5410b8b96a79f4a94a6b4f87902e3e1a6fec61528b150c6436873d10c650c46fe88390a563ec477c85891b564f3aaabc035217155561ab8876aaa7219c0cc82091dc1554623489d91d4a43947ab8f71099a175455492ed21be27fc75484fd2a9f370471b9328aa9b2af44ec886113da54c495e92ed1d5240845544d7b95022a0c97d8e331af5552e5e88ac924462bbc75992eb158a2b648848b8d15d62e8c75894d116e6443caa4cb892525551e559933e9aa33544a9a5545a902550e43293e58bc64f92aa0d325195e54b2a55ceb115662bac99fcabd267e2b14a55553f97a22f2ca97553d95d63ac2a9dcd33028554e66878d1327564bec56c8f5715662b12a9bc86b18962eec7bf933caa5321aca8b83b320f654d40cc95291c4954d612f8d3522d554ce0ce8256aa63276443089ed257a4342a97cbdd222e44fc88c9383223e4c94a96cc6718f24a8687692a0aa432f749b79117227e4e0c72794289afb07cc12f8d7d2a4154ae0989526aa5301940399082aa4f04cc1c99525aa463882798c7430e7a3cc2a91c19d213554866b88876aa3f4b24039825c9afb0f246be825ea37b17548de50ab806a078ca8b8ee11c5639a48558e5eaa3b1cac7f8551b87920ea47d155199a6a3adaa0cc15b2831545e43583b3017a0d549bb9092aa2b0f2469a55138e861caca88c86b06aa52c28f2d11f264a4794978550f9ada0972a86c7d32961542e19283271c493f367628fccaa13109c33555078e561f847f8550590da4ddc7504dd98c2a205c6ec54af98de1e5463853c5978e2f649e294af17dd540e0ab80ee9ccf4f7c71184371ccd53f639594fca6031cf498055018e7e4b52980c5492601511e286851d288d53fe29187a10f013f3e7e78e20a4ff207493f54fd902e)))) (q (q (q (ReplayFast.packedGroup 6 0x5514798552baa56388479880d910c64f8669e85e30a5621149f08dc50b35544e3a1873d26fe45a4a895395aa3a21ac05e83b31d06218c0ac87c12b061f4c9bb8f951a4241ec0998067219654d409c81431e7221842bb85af108a4e542d0512f8262544e0998e209aa334846a880f29d0754744358553281651e290dc867273249549d1921b2a3a21ac05e83b32aea4e8c432921b2a3a21ac05e886727323a0c44791752a562b8c1588bfb2a262dac0ac8c5f14b64bbc88e85530aba3a9ca69912f2746547443583b3017a0e1cab68f5d2b0544be79893e90f821f4c7ca8d21225d486e433939910ca3a0c44791752a564e8c327921b0c9a241c433939910ca3a0c447917507ba0ac41af951302b2397c715956d27d243ec05e80b701623884974819d1a6a3b848ac8e251a4603bc1ac835b1e1639ea87dc86705624e644328e83111e45d43268e5f1c560f74a89815921f6219c1af888f1b0e056407d811102260454abc93e91c4a01ac69a92c9033a096c7108d330262465c1c08142a1f703d4079939910ca219c44791750c9a397cab685531d4e534c7158a6f0c9e241ca958a5b21f634f4a9b90e4a1f72dac5718a5b25de447487d94d5156e43fc6d49103157a2b249118aef1d664bac5c08b8d220a4e6401b88670562223c9f483dd17f645d41af886502b2317c897953915d63ac45b992af17125344887927f0702548c6948e20a4ff0ac45fd927f27b64ff468793db06b20d6c7858e7aa7fb4ff412b94d703e62e545cf527f90d64ddc76d907724fe409290dd02f1eba55b47984d298182465aa9bce9b202227ba897cabd1702219c5e894d521f632048bf8e2500d634d40f98b95225e05040a1927f076e0ecc6579536a25f34cc6a0931caadb38acabc852d108a369c430557987120e1ca9191971c4154ee6d388609d074e8c431855328f21d0c395873f0e8252c43e987bb28b621849ef85812025544e6c3886702b24e8c01d951328f240bc431855b259a223c1af886b2a3a516c715917505620f747419553026202c49a380fb022645648cb92c900d60e041c3953b04b5549e0989526aa2b4564a8a93dc9d07554c4338e212a4606741c38ee11a6a456475b80b701e955fe01e803b0cd13546849907b070e3542993cbe517ce45fc139826d264d4e6643293992afe3a0cabc87430e7a3c8aabcc8652af2540443093a31d02397c817539990da1cf481d52a7989a4abca688bc917a22f7488b911918be4a9495394d717ca2f9c919953f0e125042abcc8652af255fc9cc83b3017a4e8c430956d10ca218424e886705623a0cabc957f27320ecc05e82d5225e07d49078257026634a4a2b927f22aa04e2897c8652af255fc9cc886127463a0c43382b1050644bc43288610c9e193469e85e51d02397c82d512f8f821f4c24e83b3017a179489782b1017a520409993771a8634548ce80eca25f515c2c1915522c644baab6d02f2ada560a741c8652af255fc9cc8e83243655f4430521b8c8e486c1d980bd27461f043e994b120f60e3443095010c8e21141d980bd093a17947408e5f233e34f471190450a5250043c3859b0b461e8423b858f26824c2a741c8652af255fc9cc921b07664e8c64088671d064d140e681bb03ea07c45b58b951b161f4c3e087430e7a4dfc8b4950e9b1731341e48d8b076602f4a58907b071e0e349bb8caf14b64bbc88e90fb29aa276475293d729a62adc87f8abd1592488c88091031702442c433835f056248d45fd8bd110c2518c7ab8ab3267e2bc475992eb171a2e8ca68910f237a041c5718a6f15d655347588fed254a3ab4a6b90db29c946f65c6849d076602f43888bfb18be2f44a6291bd29fa532a8dec289237a05740ad919115c621dca8f8aeb1ade0a447588be51776503ca484e8390ce2194abc957f27320ecc74187430e7a4dfca919169026652fa741ca5b25de447487d94d513b23a949eb94d3156e43fc55e8ac924464404abc88652afe4e646c583c910ce0d7c158828d1d0607b49dd815522bd3a0e5b59103050639745c0921b189a0ecc05e8711246a2fec62f8bd12746320443094631eae2acc99f8af11d664bac5c691051d061f043e994b120f60e3c1c68caf15c62bac7588b73255e2e24a68910f2996041c6a18a6f1a5655347f692a51d5a535c5e591e917ba31c488b913f0f421e7c88c93831f3250a481c936f027235549e2815b27993b763238e5f0f753f363888fccaafb54043a092e70c8e3a047ae8e5f233d543e099920ea37b34848de8139268204fc694950ea9fb2b8c5c48aeb1d622dcaa5fce2110c238a47408f5ca79b4d4c86d54cb9cba0ecc05e871118be2f44a62912f02ba056c8c8935325263cfc21394caa25f397407691bd0272345469593769d0316048084e838bca2114326864f1a7a4044a2d8e5f274214a4a008e690b4638342c78def1d063a04897862ea4374e8c90d8860a7334e8c4359399279a2dac52d92ef223a43eca6a89d91d4a4f5ca698ab721fe2af456492232202440c4359507170248d49d194bf1d664bac5c6910515c621aca7e8caf243627bc55e886b2a0e2e043958f7f18961c445fd89d91d4a317c5e88c812a3a51e4817864d291629bc72f90e51eae2acc99f8aeb1d622dcc9578b8929a255f488794d723d1486e395951d205e55b6326864f1cbe34f480853cd90d6) (ReplayFast.packedGroup 6 0x21a2a8dd51b10d935466a8886caaf355e443253018fc24c026eccdd910d1451635b9144a83b1544a0e53c9a79221829adcd9326b53f866888d0d1fc14a666cb8d99253156f616280dd068e49a2796cf2d10c9558e1ee9562a8fb51f462f541986ae5062729cdb71ca551aea35886aa7ff1f4c9ff52638592498a7a2c57f0e6214a47a24e79a01e39e29e2d3c5247535b66a08d6cab373d74acd55bb90c610ec2f191ea9aef35d46bb9078aaf72f145ef8bf3226a55ea83cd07910d554969079524ab73397ca2d87baab6f14a498c55b58266019c09c537b90864deaad9c0bf2b4156c614d91d8ab5f4d8c851503f90ca4b1c81f84a109463d74acd93a30ab640baabac5c32ae944368868c70a633120c98c55ad9d5a436c5e355ab8766414281fc865258e4e8c81f95ab0c9e56b47238f5cab5b19348178e471cbd56aea8e886b017a0eccaba855d2b56391c7ae55abaa3a21ac05e83b32aea15749a58e472b3540fe4368fa10e7a40fc2c68e5f205d426e0ca909aab2b2e545cb8e492b2a31e2a30c52928c156a69ba8c78a2a303648a851c790c217948e353618e2a4d827f6c0db01b23882976d2ed1fd9569e2ec85d31e554dd69ba8c6eab4b1e6463852a198f232bc95055a395b24362ac4cebd230256247134eb1817e04e2860c8611b3e430286bd0d71d61568643587cb0c2a3e12ab3ceaf21b64eacab34f9b876651169bb9050a51f219c314928e9b632184241884324de413c6d89181288a1e2429186211f314dee917937a9aff21847cc8d7f1f35481e1d99206ab3f4e0cacecc5f10d6312c7bf91e4ab37516ca768e22ab3317cc82f5597a6ee52c2acac6b51fa5564e7ab90e2ab2310d47ba558fa1da40b2ac6c72b10d5562e42186270e7e4f0aac4c6212153184c85451f7a9a247dc9c155879fb63a1aac2c0f3111603c2aa8c15d23513a9e75394d2a7af4f5ca6954d79742535a7cfc7cb0ab61574a2d8f9e9e5b12742f295789a4f349c12f52a5852e0a2a92dd2c524b53efe7cc8fbf099954660d195189af710c4825547f8e663fc2a9fd2af29a2219c5e8953f2526535ca3f95591af64a92816ce3d21d63c1c8168ea31e5a3ad283ec86b20fa227c83b51b98bbe428aac0d20f24a9558e1a983ab05420584852506f85aa4ddc90791749f4f4f7c9d353cd822a41c2909c55b1cbe516c9094d559eba40ba78ac647268a3c528f4c8451072515aaa5d0172a9552fe71a940ca81f16942d18f39108a095aa8fd277291d3aa67548fec9fa731bc6388f3f064e0c947e954cba35203d405f8f84a9fb456407554e593b2296c43089ed257a521296bc7910c3e1e22a96d38326de393c74b911f2a5936966d28d9f1b464b5a8dec32520f9540e08995029d033a5c633550f893a218299fd0cf29b135ee7f68d7b1d5334647545079a0f2231483d50478866411aa95c86314de48d486a551394b6218c53792352a25384ea6b93551c2555365c49500a7f737143dd87d32a754e669b18f30a58f4b1c9d193990e7a40baa9cc647268a49544334f319cba3fca9ccd39910ca4b1c9d6886b017a3cc49d1855310c60dac43386470e7a54e2798c86b27461d0c1638f31205e4d242a993fa9b5b0e5c1c18138a75b4e8c399902f1fe2154c32393faaa7354e49d652c790ca4e6443692c727fa219443693a31b5a521caa680bd076655d4323952a9b5b21b46c3939910ca4b1c1e693a31b5a02f41d983dd216e520499f939910ca4e8ca87886306d6541c433533faa7641dc3e9835506060c6418b954510c60dac43386470f76157499f88610e22179424e8e81233a46f476c554da74640bc395886aa37b10ac07a533fa2b24f741568d349c0745648d44dada73221949d1886b2a1e218c1b5950710cd543e2a9950f205e37146d68e0321f53e7e7cf87c0aa1f154c2f1902f1b8a3fcc7018d8b8c9e34f2963d3a30e860b1c43587cb0f82191c433836b10c6154c963557d97ca2f9c136827310ed55264338b7f202e55229fec86d079a3c8a9edc14d20e534a601b80f4ab071d2477c90111c894eb69d69582a4ff3a3c81755399fe254343e0553795de3aca8bdd32722f645fa81ac06d20693c5678a8282a59331bc3ca8c70a8fb5054185947caaf315dc2ea90a2a49309d49244f51a4e23e647a8541987ba0a74a0c4e819d023c2e72f8d239a7a179482d546d817a51b287dc5e31a7a416a9fdd3fb10c5349e69a8d27268555b654594d29b8b1eec48887b6a44b48949945395855a097a8b9d2c522e53cc63a1830120ae3e9483d553b90d60b1ca584d51876e0e7a80dd01b1505497e92f8e20aa032e7ca6b5399a73221b439e903b10c94e6643293992a0e21ac9d18647017a0ecca8095751cbe3a044304e719ce24602a89d0e51ead486e0379034a73321949cc93a310ce486ca43952b27c2547443580bd076655d290dc86710ca4e649d1921b03ea07dca8993a324364d14a8e886b076602f4aba93a327320564432886724364d14a8e886b017a07341d981f703ea15740e38d5127464d14a8e886b07660e241c39583108a3d74715920f212214b4a9d4d519aa21f4c3e0912f1e61544e9a2951d10d60ecc0e681c72a26547443583b3017a560c9ca809126ed4f869a29254aa57521c433902f0e861cac39f874129621f4c3dd864f268a516c71595232a561cfc06d886327c2)) (q (ReplayFast.packedGroup 6 0x36ac9d1886521c2372c2bf95110e861f043328661298e37fc72f8e66a1c341bc9d18865093a17946d590c927ca21acb0190e1093a1c449d193150cca1f043a194b0a1c354441d980bd0e861f0433094c71bfe4384822915f03b207b401a9517050a477609991dca1c321ac72f8e2b233a4384a8b53e1a68238928eecd2b027141be86493a320de47749f0951ca88f56dc4304fc7893a55e28eed0c920de541c433529f9eba1db43b88da6ac1b1afc35e8e5f2c1941be837953b1b5541beb018dab1cca4e8c4328dab27ca21842f2857720de1adc35d84831086397c2d0929f0a523aeca2d93df294247743108fc6a0df4e8c43285771b5643249f288610bca21acb01953902b24b34a5883b3017a0b54169907b236e5844447906f0266019c8f490cb288e050a732c86b02b252c41d980bd2b6a4ddc06d8e649f8f21aca5880bd0e863f1c83c54479e7216bc2d056118e861f043e387cf10c217942bb918710ce3c74b089447231e49ac76287250e3a236ca6394bd23f239a46ff8e5f23a2388c294940ea88f1d0c2bb94470a4647f43d091e90f0a04cc6ff938526ed584643385770bca12a47ae87c10f9e1f1cb0887250e3a13548fc9184ac2317942bb91872c22463c26994471dce37fc9ef4f1d90ce21848c38dc71b923c74b088ec50e4a1c7446d94bd209613bc6db91d50f9e1f1c8fc8879105a1682887c6bf0d7a397c88755fd97b22dd4afe56119e3a463ab07c4830b4147ae43085e524e14d9e9b38e249b57219443693e512164fee436858310724ebaacfcc4b17a22f7488b959ea51f4a3ca86560d90021edaa86c6b70d76210c31493a0a21f200481754319a1634246869230aa432e8ca6855f5abea218287bc9d910c227b4a9892bd204151fe323947ea04351d481095c0ab2b317caca50dda1ba43da735d0191cd6535ca90514196ea3f5c5c494d1228254ba8f0cb6b2b865824adf93c517ba4dbc88b913f18a644649c1932523c15656ae18ead2b7e2f7488b913f22324e0ca14932526de319c9e2912521b656549784de39df2378c76853e5a19240fa76dc86d058e0f3476d50d1ab8243449f25141a02e5402a96cbdd278a445c89f952ca7cb4084a3a521182224d1aaa8cfd31e7e045401c9551232155264338b6b202e2dcc5d194d12a91580e431960324221fcc9f29141066a21942f185532862398c8878dc50f6e1eec3a1950ca21f3804887540ba8161eda8a0d60327ca520443192110fe614ac43285832282218c3f9960327ca372c86488650afe154c3958fbca28321aca2b8845228234f4af38860aa972dfc4338abd16d6552a9f2c86327ca21928e7c8630a5636cc2cd91cf0b4549fe0e39522ac13219c5bf901729dd473e6e891cea423580c431921110ca178cb04927f2c1a154c1f293fb1c0234f46d591eaac1b218c9f28864ac17486480dd2cb203549fe93f9609079a0c2c7914fb3a5ce55e293fd6032c12218c432921110061afc35e8801233649fc1b088671f662182b04c86d10c621942c185e327cd581ea068e3328053ece431843d1f663e9a6f0d48128ae3e8c85a886b1f4a1d0c30a87cb1bc23ef2a1dd3c52875581614f939cac07432481f4e0f8c8e3f32939d2731c1d58064338b81204655327ded45b1f7949ce3079272a513056494451cf8f0e38348e78e26abff4ca4a3a55fd9712556aafdc347017a0f0c17f55f9a6523ad67188dc09e0f3c1c75a55f79c6235b2afac7211b61376641c8dd91d2957ce23e9048abe310ec9f950c19b3a43028c7c8671d8a463c2198ec89d0f2fbc74355efa78a3a1aaf6d2411fb1564643185e92b2157ae9d28b8cabd300dc85c54bfa97e500a7e7cf8f1f9d579e43185e30aa210d47315577a8064c3cabb53ef906e211c788553fa91a04daacecc4b17a22f7488b91192b3a54fc9c1924127564c3c5f9553f9896317c5c0953f2b3a2e249c18b7517e651d4919921d27dd57965c0886716ea570c5c48b6b20465402a90d5bf278a5482af1c60d261157862bb91dd0b2147de79188450a56505aabdd3831c9e55ea6d2cfa5102e414274cc52b1c194ee641c94dd0bca4ee49384eab9d563a62a6ed4dd1b49567e88c913f2b3d55de55e8c4b29a62ac49118ac5220655dc8858eb31e6e4bac8888b8d22322e8c8fb959cabbf20bc2d055dd8e22109498a55db9f4a56d2aecd1c5118e3c42aebc8c720a1451639a9144abab3a6c87255d3971a48965d194d4aaef551cabb8ad91eae38dc91255d1879a42d2ae7c861087a17bc92c55cd866a40fa875cc5518c631ec8768e3d1e0e3ad4ab490eb18ea31dc7868c4b2271572e5b595c2ab933f4c63c552fab7e54baae3cbdf17e54a0e9419500ab8b210482f55c39fd65404a6b901717023ab2816cc75205957065548abd25d946be42091aea21f36ac69e544fa89e05149594e478942391aa51cacf15a23f74a51501ba0362a0274fc2b10505379e72e94811bcd4de69bc88609e27365c6c78f12a313175c8c454478e8215eca23519f8c92126c8cf5101a2023a7a6d4cda91d3d440e88091029d4736a48814f079e0e3a8a755cf071d555346a68910eab7f53445e554d5a9a22f2272dce5b29a9447688e94d49d672bc475954d3951a534a99ed0f92679486e14d921a9ea33d444304fa79f4e219287dd0fb10c9348e6918864ab771574add4f879f0e) (ReplayFast.packedGroup 6 0x1c644308f5d21ce3ecc851929f1b8655b4554815d29fe472407a954b1efa044c5c0935322493b7643386471db937be43587931bde3ee276ecdab21924b1c83787d327462194b0687c10e863b741e68f22aa974de47074edda1924b1c9d1906f0fa621943e08e050e8636acb068caf10ce3204b01923518be1cac435835517f63c8c4228ae31dba363c5b5872b189a219c52d92ef223a43e443089ed1e3a369c94f8e9b155214ac3b194c721ce2ad4a898c710d421a6cab690ff15664ca4751954a9e3b15dc43085e51e3941be9d1886527ca41bc35b90c90d76397c87096030de21bbc39591d906d64e846c88fbca3b3432487093a30e565434433506f90ca522c8378aa92af21794430506f957a580c9d188651b56432464093e520de47641b5835f06e2507497690e12a3a4c545b58f7f291638043278d3d15c62fec657959d157a580c91a8a5b20de276475290e72ada2ac456293a310ca36ac8648c8127ca47641b5835f06e2507497690e12a3a4c545b592ef223a2adc564922317a21cac5c086150f964d14a458f151c02193c69e8ae32a6e4bac87c90ff22062e348828bfb05620a343888caf0da21b4c7a08ffd04560a64a2194a3208a2b64a89953d21be2dcc957947529a2570c75691112b7e2f74acf8bf32706393ca14936f278a436c5ca955926a207cc263951504ba05740798d2d01b603646a19524ab3b2eec91a8a5b13b23a94873956d25de447455b8ac9244654dc97590f921fe440c5c08b8d220a3cdc1b58bd129ca518caa3953d16e64abca6a8e6b14de411405e959ca9b72e348828f3716e62e2494994db29222e545cb8e350d6a3df2735d4d513b23a94873956d25de447455b8ac9244654dc97590f921fe440c5c691051e6e2f7488b8b8910c24af44f690f71cd6570c7569241275644fcab3930f2af555de52d8ea521ce55b455e954725de447487c8ab721fe2b2486f90d921ae490490c957714dd536e5c691051e6e2dcca488b8924665034949531597f60ac49a2828d29161c445c0923514b6276475290e72ada4bbc88e8ab71592488c87c90ff28324f64811865f05262eec98a94a315522ac45628ad91d6644048858f3715c654f49d28b8d1746535491a8a5b13b23a94873956d15622b1456c8ae32a7a07b4657886129ca179486f94db28ea457caf2959ea5db43246d593e52746443c432541da1c2432439593a32a19476686490e10e564e8ca868866abc3367428a95e0aa1b1f2c32387c0abbb1caca6e50e1a7ca21948708e012bba1aeca2355ddac0648d452d906f13b23a94873956d157a4bbc88e8ab71592488c6d5886b15c654dc87093e529ca551ca9e93a52746219486480bd190254ecaee91dd2a1a2f44a6690f921fe44045fd8e01189a443c323864f195e2e0469e8b8d208a428c88292af14de0574a6890f723b22dd45b59594a88f210c327945b1a7a511aaeec64710cd4386b01906f27ca43246d593a310ca4384aee8b6b296250749765125957a296c977911d156e2b24911953725d62e345d190f921fe440c88494d1222244643888c5f10c25394aa390df2a7a2dcc5c495012b7e2f745f9938328524c949b78c6717de44945ec92f1178a2f1c63c8bbb21b631c43698ead0f3e4724aff541d8d6e1aeca5887431cbe1eda976d23514b6276475290e72ada2af4977911d156e2b24911886b15c654dc97593a317f61d0c05e836b2c1a32bc6408bd123ba543455494cd10c24af44f694e52a8e54f45b98fd725da29bc2a9941d208a372c6f08d3d1bfe5222976cea521ce55b4977911d156e2b24911953725d643e487f9103171e4414a688c5f189a21ac9768feb2b2a39ac5c0924124324b2c9aa93f7a7ee4a4aa86d4cd2af147762f28860abbb580c87093a310ca36ac86493e52c1a533443085e52bb9476643580bd0766457c0f6803523b24774a8b55dd83760dc41af886b05620a34a6d81ed22bd536e0ae815521464eeca40951aa1c32fec43393a310ca36ac86493e52c1a32bc435906f2c064384a6d906f21c221946d590c927ca21aca9d94b1017a41e443393a32bba5434b08886aa9b72aa4a9d94b128fa0ecc05e874320f2536ca408dcb0afe55d4a2b8845219e2184571928f246a296c4ec8ea521ce55b45588abd25de447455b8ac9244643e487f8b6b22061c444339017189a3204a5e91912a924742a6dc8672746583465789d929b61adc35d94612539536e9d187c10f8e1f3c43580bd10ce405c5bf923514b63a94873956d157a4bbc88e8ab71592488c87c90ff16d6440c8858c4d19022f44a5e90452a26551c86f8eb325d62e345d194d129b647849209219231e1c9438e9332a3c32dac86c8b7323c22b8ca3a51d1a6523cfcaa55549884e139c26454dba9a22dfc5b5923514b63a94873956d157a4bbc88e8ab71592488c75992eb171a313443589ef15c654f4a6d9549248247e690c92cb27ed411608380ff0bc6154c82280f2a97b2af491a8a5b1d4a439cab68b7f25de447455b8ac9244643e487f8b6b2206442c4338c4d10d6320424e89ef15c654dc9758b8d17465344a6d924124324b2c9fb95492a7a551c8ca9512a9b72f4455e8ab1158a296c977911d156e2b2491190f921fe2dac8818ad92a9654f46388b730f421e7ca6d91e0aa932f44aa450e1a1c22182aeec4a32bb9438643393e52192))) (q (q (ReplayFast.packedGroup 6 0x51265b5864725d62e045c691052892544c4f68e9aa8932e0486f95472a7a2dcc9578b8929a24d64a9754098b725024a465359a6b2570aa47d48f2892394c745540ba91a51b2741d60320de36ac9f295cd28fa0ac4b0680df10ca380472f8647017a0ecc447934506aa554c966917d0cbe19747b8815d01da3e5401a8e252a4e4d02b06d06f07ca57346d58e01274621943278d551a7a36547d38860a8fb36ac3238866a7cb3cb44305597ab2e21aa6aace5f1aa936ae6d593a310ca5734b0193e506ce0dac9a5947d15c62fec52d92ef223a43e45548ab521fe2af4564960d195e317c64092352a3a21ac62683b3017a3a0ca058a6f01be157453b8ebb2ada2f449119537220239943e983550f822dac3a18e051eba4bac83e8d3d1b8e370c6e48ddb15c62af4554923527460d9c3e0836b2a3a21ac05e83b3189a58346578c5f1902056443094310bca486c52d92ef223a2ad45648a6f14ee55b4911953716d64bac87c90ff220227b474d95132a8e437ca9e8b731fae2e3c88294d12a5e570ca3a92412432500ca808b892a962e026edc9d90e223a94a89954721be54f45b98fd7171e4414a688ddb2a5e570ca3a92412432500c70792829ccb2af452d92ef28fa2aa4b01923520de36ac9d193e510ca0d9ca8e886b017a0ecc7418a6f14ee55b4ae6934b15c6502c2ae8ebb0562037c5fd960d195e52c4732907b070e276475295132a8e54f4430849d257a296c977911d156a2b2491a8a772ada488ca9b93a513b243e487f910117a23134435836b18be0d9c64089ed21ee2dd47eb8b8f220a534488b8b75257a1c444ec8bd110d602f4626836b18be0d9c640923514b6408c8a98fe903f25794953952f17763794aa8511796d6570cadf952f17ba31c488b913f0f4244649c193252546314c9b793c523f240626edcc710ec21d8c2cf859b0b82523c2638ddb084e3cfa6f2c6d323913fa65e88d352a6a4dd49d5952f1fd25402a3ecf2d10c145ce8b98e20a6b351d4a80935929454f969d1906f066a54745bf8867202e580c91a8a5b27ca276475290e72ada2af4977911d156e2b2491190f921fe4e8c432906f1b560cd4a3e87d30f76154ca8995471d66440488595cd2692381472f8ae32a7a4e945c68ba329a237942ae8ebb17a22fec6e38d3d14de1d0cb068caf190221ac626951107662dac83e8b73282a2e24a8095bf2a5e2f746389117227e44649c1879f0f421d843b1943b1fb23f346d3859f13de16acae0547da74641bc19a951d2c0648d452d93e513b23a94873956d157a4bbc88e8ab71592488c87c90ff10ce405c9d188651b56573483783352c1a32bc6408b7f1b0e21ac62694b12a7651f41d980bd0e860e1c169907b281635dca3c8bfb2696037c2ae837514de544c1ee8ebb298a0de4aa38ae317a244a4759953d22024e94885886121ee179424e914126f231c47e287a1064a4c2c1568e7f1a694cf63a187b6a7cb4e8c83783352a3a580c9d1886520de57346d5833527ca1f4c43393490e865834657886b189a544444f83b320fa2dfc4339017246a296c97793a30f76154c5378a772ada2af488e8ab71592488c87c90ff15c654dc880910b16d64bac5c68ba329a250540ac80df286237942ae8ebb17a2381472f8dc717f634f4640933d27463c7299ecaa915622b1490d952f2a022e245b9953d15b2490490c8e0ea43731c49ba87610ec60c94035953f0b3d50ee4358c4d06aa4c945b592a32c1250ea9f2d3a320de0cd49f2815910ce405c9d188651b56573483783352c1a32bc6408b7f2c0648d455e8a5b25de447496683b3017a2daca0580df0aa6156c2ae8f95286203b45378ebb006629dc5e88bfb2ada45fc90d8ae317764cf49d1951ca67b3134a58947d07264ddc99e809123e64dd29f2d51d10d543263c488ed0f0936aeae6886d12164fec43255cdab9a41be432906f1b5643249f286bb0d6e397c3278f5d27fd56de42195b6a19336ac864906f0fa64e8c43287c1207e1cfc35d8e5f0f75574e97595d29b5743248378dab10ca580c5e892c71dba47746c293a310ca36ac86492c71dba580c91a906f17a20dac1b891dd06aa443c78a8e0115c62dac52d92ef223a43e4a9c89d91d4a439cab68ab721fe2af4564922322062fec72e864f1a7a191c5c08caf06a6227c9a28c8110c253942f295471d664bac5c691052af2428ca9e8aa902ba2dcc95790df29a2565462682e92a4652dc75091690266388406d8d1501ea03fc9ee8a6f1ffa2eec73555959712317caca947524824864965940327ed361691a8a5b268a4e8c3e9836b10d61cac92a89d91d4a439cab68abd25de447455b8ac9244643e487f82b1051a1c646c2948b17f63dfc6258c5f06e235d4640886113da5394a3192bd2a8e3acc88094db0bca21ac2bb85d508da40e48c3882509ce44c4af054db955207ac5b5910f0c8e18549758caf17022e3488294db157a437c52d8ea521ce55b4aa38bfb21b24eaca5195771ffa2eeaa6dcb7329b64abc5c48bbb29a21b44369929328b247249a893b323015786af08e26a3bb580c76e836b06e236ac86492c717a241bc3e98c812746219491a8a5b2c1a1f0465787431c0a1cac3a0886b189a0d5444f8353296e2dac5fd927f05620ecc750945122d23c8c83e8ae30266483c71091dd108a560474f828d1c52036c95d8d151cba) (ReplayFast.packedGroup 6 0x35d60c3907cabf70b147128f91030e57eaa45cf17288534c61f182b5051950166d18d9f0fc65012a56c5d7295a34c29fbc57d10324182929cd2124a539ae434818922ad45a60bd90aca74f219472f85831cba4e9a765c0411d955156a2a8864a14b0f7c8524ff98a363fe2a5bc06d02755656a4680b7026d474e76286472a12474aabcc8d50cd94fce3278e5f27e553967138f8b2a11443e43483b721593f1e7e388649b0b056405e9289114a03aaa91d5230f754776036826721194e3e9c7886c9f3b0f0c7ce538fa71e244c9615149a29221b276ece690cfe418a963ceb7289e01b4a9452158a92485281fcfa5076e41827c6c8671e523e344478ee09f531f2c7d44f438e821f8c7a153ff8c164c22af6d0d12bda51d28f9ce690c520962742c72d10d53b4e4358e25030a3b4a89cd1391d093c765f8936e9a7301b469c9528abd357a471253bf82b24efa698d17d1c49563e0aa813ea827317c62a8c63282631ecac75523922a1ee276ac17b1daa548a69dcd3b1a62096a991c8692646423a69cc8691a824c8c69c53e9a1ea218c5378a7727d1488e5588acb244534e66a08d39211d39fe9a28282a61739741414d2d9a5a0a0a7e2c7d30fa203ca733cf931ccd45061589129834634d26fecdfd10d535de9a2949aa5770eec95d4fcd90da0ecc1639050a40b17949024fd98ed6317aa1dc115006e532a9c5c6a1271544368868c6ea60b019c9824f718e223dc2a0ac86b058a3e4490b51f98b66451ab04cb6b2c114a8e23a904ca31718948c5508380d2420aaa8c5d5078601b49c3c15d270d4bfe436858325fd37960ae80bd01d93fa62c1905ca22f46dc14d8284a1af219c32387e121ad4a0e12d8f29214d4a2e0ac928aa8d33b348b294689c83176440a8e40a1af219c3148721214d551e32387d3068e50aa7abcea521ea29dcab690e51eae551c5548abd21ad383ea4091a4aa970ac40209534a43721b440b921aaa5b1abca965305817a4c127ebd4a304263f7290dd14920a553362a485d7299a4d72926c2212499566e75d959aa80f501c8494d639eb2358c8314ddb83360c4a702ce690d0e418a89ec06b22794e7614f91b7273939967819052aab30824aac4e4990d61f343958e48a6073cdc88854fb87b653eaa27c209041e513a7eecacf15a23f746e0814904324c0a745d1b70509392643585130f263ee2a27ce0d289d55660cc9064abcb5404af295591c923704a3a55e38e5e578a7b2cf6514dd4dce3889372aaa734f498c4e71818241caa47c0a3291d410e8218dcf1ce1523e04f81369c3b1c442148f089bef175c6fb538f90da160c9c74df7a5ce4282844c2af21114a9e0208f58a6b346dc145552f9a9a04da95dce0d026d4e5e7128eb70082081a744ce89272d38360a7814b1c4946660989198a7d348d4ab6552d8d6621e2ab3cf451c45549e345868721913bc62ce88f70b3d4dae9b58c6ea19704cc8654e839a7a3e9aa24c0ab20e139c63c6878f1ce139661e58e58ac1b403c824503d826204cc81e4d87869a3feaa7dc34929f548fe873956d247e534a7fac5e51fe942460718131018a4242ad2d5a518dd4f96020820f265936ae158828ea4031a8490053298c8e530e3e5872b29854b563a292d4a837415448b9052ac0721b4396903aab9b2194ae6960310da242c9fd510796fe219c8859107172a2e5ca0d8b8d0d4a4bac994906f95b23acaa3ec64f1aa9580eb01947d06d6317c1af906f07ca320457183dd2b9a36ac5fd8a5b25de447487c93e515522ad487f8abd1592361c43292352c1a154c2ad855d14de4b4c75d8a77195e2f44ab692232a6e4404a248abd14b64bbc88e93e515522ad45649603246a219483783e52c1a154c5378a772ada488c87c90ff15c654dc88095cd0ab6157475d8bd125a632bc6d58e011cbe51f41b58c5f111e32045fd93450c8e2e047418b6b25d62e348828ef113da3a6a778d5132a8e54f49578ef129a23dfca93917513b221844f690f7257a579475695bf2ace54b2a93c3b31c56037c9a2952726ee42dc93f88451c42487c2968da710c13bc68378ae3157a296c977911d27ca2aa455a8ac92c0648d49d1886507ca58342a98a6f14ee55b491195371d062dac97590f921fe44046d595cd28fa0ac406f855b0aba3aec7008e5f0c8e2e045c6910529a231345e892d3195e371c69e8ef106d6317c1af888f19020f745fd8d8716e62e249f48e0d05ca4aec63795132a5e437c9ac4e0d95c62af452d92ef223a2aa455a8ac9246a0f942a98a6f14ee55b4911953716d64bac87c90ff22022e045c6910529a231341d9855b0aba3aec5e892d3195e380472f8dc31b8e38ac69e8ef10f561ecc06f8c5f19022fec9a2927f20fa38348ba871110c243dc2f291c92bca4a9c8ce952f17763f4c36886cd022a00c4a654e0d817a0ecc3d980df268a549c71090b7243e211429680c10b36167c3c38e0d0bba179c2e08df7064a1e6470e8fcb291e05649a09230a7d34f9405e9603111e41bc6d5934510ca52c41c3839327d221842f2919d230a3484a05544990d6312c7bf944914b64bbc88e8ab5159248d45378a772ada488c87c90ff2a6e4404158836b18be0d7c4478bfb268a4aec811951321be551ca9e93a52212191c5c09553171a2e8ca68952f2bca51d456792cb1fba528c6e0944f22b200e483880ab21ed)) (q (ReplayFast.packedGroup 6 0x55246f88e269a37346c68b4e899d1201ea8ccc2db23314f6e08880b727b5442614d8e8aabff21b48288743059a57fa882d1052212524c5c652f5a5ea2182b2dc3e52cb54f5e4f68e9b27ae52acaa29512ac57191c31494ed2c55566e723959aaa6754cc71053b58fde4ed2b2dcf292cad439675290e4a28f120c39084e29ec352048514e1f8d3e1a7470f8f61228d490692092192a133b14a84924ea8c304642b5538ba7161a842139460acb339a48645657a29640528adcacf259604d48ad56559ac2359412f565394ee55b2af9c86127be57cc7115651853e3a2ab27cae32a6d52ae57194aaac9b11f4430563f90ce3444689963ea7eb06649fa564b8396592639e9478ac8f21942f290a2ac332b2456e51e790ce068c1e691e72c3155364338b7f202e5532b22c1e116d5590e6998d4104b5586616d91612c32345e68b9062a843219c770906d27465082b20d5cd20c5416682c886aac4f072cb13555985625562b1fc2b125254df66cd937c9c9339247134d7da4664874ab8915900724d1c07780bf1af958f6807934503460ac41b5868520c54b962ec92e4a6fb36749be4f5794de218c52d8f56ac77072c97e50618b064182b1ccfa5294a42b2793cf2710f2204440754378fc650dab1bd5cd10d158d69379633a302432277ac7cd1de9410e8218860a8434d140de8dc4a66b0f3499a5059817e4164489906aa8ef21ac39686111cde51dc05f9420a8b321ac39591811c4e1844a2c5631908a14b46d3518f90ce191c8c7562f8fc24f4a8b9c17b22e549c63c8879324e13b262198ec89a97352c6a780f2a12f36d484b562d8bca120c6f452b18a461e4c3958782ab23218c2909590a13705dc84d52a790ce3adc1b592a7256158ae42193a19c8e4e82b14c7d30f9a3e52ad9c13d02823e94ad95627a68a5472815d2dd20555896434806f076e45a2b11d45b21c158864338b81281a442ab0fc86109d61c6c82750c18bd243028e6d1cd10c1417e41e85eb0fbe417a7abd2351ead58763f194b4ac3731bca0882e726813bde2148ef6a527219c0dd9292ac33357c68d8e20ac2f21a47669322ac2b154c3f187b69daf1c4476b52998e8a189494c561387623b028cfc55d233d46fe36191be9d97218c08a8ecaa633160c98c500b8312402a6dbc17f24fd4bf615892fca70b04448d451fd82f2426aa6cc2b129b2219a8d8c5b923615386a708e24a81f0ac41465391884a4e42a17c179285d47862a98d8710c541a678b818920d14a76213842b1c4e4824a654ee9a7461f8499651bd90d60ec4a8591bd1dd202e471251bd90d6061c8de4f6990ca15247b4546191fa19aa8e8c34d022242e29f4ca6f1cb64fa455b933115664adca89559584c6565476654bd816a341c89783b326814a3e43087211fe93b061e68ec0a6db178c9b64dd18b4637442cd557590d60b1c8ef9074a9db1cfca764eeda7d2150c9eb500990c640244478eeca16721b41f090b2a5af1f8496b4df39dde4c7a780c8631e0211ec421852b1be636cc71391810c421e2a90dc86d0d7a486ab08ce271c6e4562764c6a11d914d5676295789d3f072c74f54899f4a0e0c8304de18ed2317a84ac8670d424252958d2b11c49372e39e95ff8fc21eda978cd931b1e4a6e39e87e1253555ee76291810a461e2aa48d36f1e822fbaa92d4810afa49127e8c86d0e663f428a2c6512289575e43695d71f4535d64358e251f2235d26a1c52d0b35436ea4385532352459443153ed885607a43375417908a0f34a0b4dd5a17e37549f650678e22208c3ea85d920cd39167229214ab3f097479c85e51dc93c663f68f18a08b21b416b83e527f94836807843d24193c663928f18aaf355e4338524582b24912ac2c0b9022256127d0c86d1dde3e82acec0dd24d152de1e194b6ab5756ac43653159bba374c2ce4e5b9cb62a0488e92ef14b6229c54151f990d21c4c15452679cba0252a23c64d288d52b62ea94ac9d6308bc758527390d21c449395005a00a21929e3c583278d47fe8ff92669ccf397c7334ff99b2a3fe2af2d5e510cd37de6fb88649f373e6c43655af9cba56ba9f9cd8f27e547768ee88689c3f387c8fc50838266420a9c3c5d5270d462e397918a9aef072c6bb4de58bae37929ffc72f27fd390638b8e40aab355644334ff59fea2182848c2db212157c62a895f09b0f06f46c353e5a7ca219a788cf1110d95766aec886ca8273c4443655d1aba221b2875d0eb282553b635b94eca0a721b4830890d20a53b769a28edc9c0b3ca4702535da6ba21928f8c1cd23e150262de9408a5ab1af496a55c58be25712723c6bb1c8d48fe91f93d6a5db01b4991541d9a1a342497d4fbd9a26343c97d4e799cf241fa8ecc8690306098c84351ab8fb246aa9b2c4cb02ba4d927efc7e11fbd4ca63f09328a4a741d492980f2a1c31ccc7d44d1fa0ca347c83151259a5634bca945317a302389c3109316a00721ac05e9002a5471194951500386aa400aa7fd4811f4a1ff48285169a2d221a27f4cfe910d94a7e410882310f13ece9d187bea5273adc7c24e659cca21b27c2c8671dc2223c832541ba83621b2758cf17045a3ac47c24f3d8dfe1c6c79e557790ca17a478193e6a1b33c5c83e4fe598ea32b47f255e1a29647b2898c2cd2385461e434806f22ae42b481cc86b0e6640fa84cc6a12131536e14c829127b9) (q (ReplayFast.packedGroup 6 0x21842f291bd0e8a18941f29271069a1f8486482d724d14fa643288630aa64fa2b54c347296154be6a9952ead4f46dc94b4f878e223e1a7a7cf4f10c94a361a38d20a18b21844f690c5251945f606e834d22f95a9663787a518e159d61a69674a78b2f449e25129879a44a29abc86d1dde4e3aa06d40d26ad5a8e43686c125855a86a90949329a146e624e85d323715a7e43493dd29b609e484656679d4a599c52d4e1394da384a836d22529aa524ea498b889cc3398445d906cad3b3614435528da1564a34873569b9b2a365c2c68df6ad330d1c6f253f98d0619e43384d6ba2b2039c0c38d6b20f5534e9a292149d4b3a94ab694d327f24392a24d15928923892769cf731da55a5e53795d4acef59dc8ac55adab5a2f62b4ac861014e127427694b8ad27154c2a492cd10c55a46a3a92fb1a315a3eac990772a79455e14d9156ad1b21844f692bd21d15a2e91a956ca54b0ac40dd92a4ad1348d468c50d990ca4624430555990ce06ecaac5313902e3bb49894f4f8bae3d3a96cc3cd25b1354643683cd1aa13866a9b966ea2b738fc38187011c4d41de55e8d18a10b1e4c2ba9084a0eb41d44589076a2d721948de85831fe551cea39940722d5436e2a98ff2a65744bca294e9b9d3655b4a6993f92ba9384ea2c8a7729a6599c52d95d4a06f439c8558a5b206e384ab32d0fd2cc93c9e3968f269fc751647f154d5974a5352adfcba52b7d53465d294d0a20b2e8cadf53a5a74a441294ed3a5171d4bae9759104a2e74bac5c74eb395b63acaa9ecadb2a79396e72d8ab4a1f3396c87c511da23a2ad2b3cd11d156d438e88e90f8a90b521487150dfa90a437a873d48515653a9675290e6a1eb3a9487a4e9b9d36439a991d3232cf142a66cf924921514bb697688689a0b34148b955b3a05256ca76acd051da94db69b68864a6131cfc98452278aa64fa29fbd3f710d958e640b9638a6a31cf49895453a8a621b290dcd9724353f7e3958fde9ff336647fc4e099c1221b27c0c0d91f01433635d90cca97352e443050118d7e4042a8bcd012a2d453e23e8581229d52f667f94bca9db1934a7653f39b264fca8c5c6452315578e35b95e2abe31924af84fbf8a921f44a915665a1fe59946d454599d3643d2806c7332019370e77792c29c131cf497f4fc78bca3f1aabece5b155243e455a90fea64f4c9c09281272af93bb677688609f83359c9294f2da7ba03baa89c15d22b94abe38e965c9ddb219435e86bf1cbe46f440185e51fe55a063f0951c9f0303147c050d5a1aa4082984c65126114fa62f19454ad0f1ff482d516980de0edc983c131260d55a6a2d92149d7f070c75f53059a0a33f48979304a37b1274430523987ca495a853c4d509a6429a6ebcd531ef137366e68dd70b413c7e8648f1f247246f2756cead24a544e689c95689d5b359c84953b5a76a218a813c2b1204d48ee5e8923aa12f425c8534df590ca127495b4e13a46a218ab00d6011c2654026f6cded1bea3ee2a6bd50129ae524c7564e6b90d20a8c735566b90d259ac897542da85a45a2b42c86115c62194b4284a71b2a365ca4092e310c65a1c4ec8ea527d254dc5378e5b21f25a047768ab721fe44047b493d7274a441432392af29a2544c55980df0f6a32043d98b81120e38ac5fd839707220e641c29345157a11f42f28f2d1ed63f04554815d10d22ef409894d51c121fec3ff86c31b8637a42d08bd105623c549ec8f4125fa2f741468b6b22222fcc8e493831c9e51646d18fbf26a219649138263253951667a08aa901be2b8c432940328b2489c99590db0452456caca4e098c8e2194b4284a7290236546cb92e310c65a1c7b493d715c6276475293e92a6e4abc23e8fc1177a5354796813110d23dac0ae85e514de396c87c96811dda2adc87f9101274a4414a6895131566037c3da8c810f5e1ecc5c089071c562fec1cb839107320e147898e5508ca12fc25e8e0910ca3dac43485e510c6571493c931f0562168470d93b724f212f425a84bf10ca179448393c92c3e412cb2e963d0de6432470c95a70f3243643334e0997a23c549ec8f4117ba44445f993831c9e20e45b58f4115522af443194810b3637a42d0852d2806489c8b295951c620104713907f1c1238441b590c8a2b700c4710522785622f4493d825f244e06740cc8e211a2a456ab43c397268a4952b42d68510ca193472f5685ad022182b41c36b1ce55a0643294810bca416ab3fc86d0d864e3ab3ec86d07663b6aa8bc86b1a0a545ab3dc86b026644bca8bc17d2a2d40462c490109ec721a40348f62acf3423484787191e2e19bab3bc27b04ee4f72852c3c102b60a64852567583860f941a156739cba3fcab38c7d90f8e1f0a815c5d3205659729facecd1c4a4fd412f52af97024abab37cb8110ce441488594f525d54abe9d292aeacdb061471252af971a4abab35c2a32c4948fe91f8a5b0bae2192739c867056239ca91fd23f13da3a6ab07c83b2c1d59a63998fc8accf218c53690372ca5599691195369eb71f2c3058f5aa7ff19349ff5381a702218a9f6cf1727d9352e05b8d4b027d598e7d283b727f535f69d187c0a5db3b349768e24a62321ac5f28be7246645fc9888e311af9598605f8e6e9ee310a42eb93731ee2516a72cc3711cb1597e23e94baacbb174c2ec8878a957154c3f187c29a2f21ac38886152322) (ReplayFast.packedGroup 6 0x5b72b8dd0f11e0d5176ab9913f28b95be6a3d911326e24464629912318c631ecb7c5719a64a314cab996eb2df55c5e061831b062540b6a3d8c7921da444c9b8911918a63a5c631902cab9331345e28bd91d0e5bd4a3d8f352246434cab994ef1d5651d49418d1921da5074ae457159e4a5c4eab891e4ab5b31348f291f51fa64e0ca0e8f252dea3464a8095aca16317848585711990243b2b87cc791fdd5c363be8c5ea88b0ec4a2257079fde5c1ab85cc4b24595c1e6829706ae0751ec7bf9702adef0ec4a3756ffabd62dccb528b892232540488f913f2dfd56b6a3a95ad26e15c06ab993712e014a869c18e811c9e448c9505703a23e5c0ab80ce812e015bd662696f49f6b3ed4a0896f6add33134b74886aa35f179c8d74ed390d60d54769533ba23e2f14ab98bd91e0e3a1c99d52c38e860b1c9615121a24e4482b74d6e9248e43b494196f3ade63c1ab29d2352ca54ce6941941126715c269418f06adf355ccb7c5707a5063aaaaa0d11517b24464ab69540ae0b2f64948955a9fc748d47f156f7a23e4894b7b5541a23e4e0caa056f598a65bd28f2d11123ea44648f25703aae65c0663c96f9adf23aaab7fd57327064cec75556fda6724a0ab7dcc791e0e5be68769282adef55cc8fa945da8ba3c1a99dd33b25055176a2e9282adeb313443596e9248e43b49418eab2de738f4b78d123264a3c3462f56ef98a65ba2b76cb7f10ce405c88551219e0e31e487690f09e6b2fbc79a4e979d2e4482b75ce9718d14c969929120add34c94634556d97be2fd288acbdd222943fe5ee8bf4a1c7438c87f50f9a1f243fa87ed0fd21fd449e6569126a1e732b487950f1995a43c2ab9ccaf224d341665790f2a50732bc878504d9caa413291ed23d10c140ae395902a9ad703a46b5531da63a4a0aa00cf5d2801466e8cd8864a4b733f492d4dc39b8621b2683cd071a09402e80588689d933b2443353d58bce4f52b54d6a910d54bd697a8860a4a349444344f879f0e21a2b4dd69b10c958feb1f8866a1d343a443050858a26421283ad07510d546e68dc8864a44f489c4325485a1ce5212852c34b2149486e6c9921aad6f5adca1450e79d4a439a79ecf3d1c4d5b7e2f2849d2dbd3efe7df91a901d6521cab9559d868e452cace4fe39fc655b2b73c7e30aa61efab72c72b0f8a1f643e056e39e6e444a943c355250d5b765b596dca12b42548f756e19e4a53ba721c5e71c855b7e21984e7228d399e3128e669cdb187c34d8e6ca337466c80955d396d6219c5bf90172ba55b765b9954c9d532af475452b98a564ae27e3cfc710c142162919084adb720b496e513f97a244fab6cc29d07ba0a32821c7351ef544fe89f949317b95a965e8911522222f747a08bbb2d69524e88294932b7d52761e682c71aea3e44a4e536ba6d65a9443c523da47a410a6e2c5530fd63712b6bd481216d50a65bf88672bd650a2b1fc1992c7d4a0e43391f325055b562f295f2a5530ac495456d3a41e50bc71054a7a94e532ab00cb7517125802b68d01721795b3e140825aad9b037c82d56cb95a216e45674daf9a263444a0652919b363674a014f259a12342ca065429a02e48929fbc86d10724fda7f5cb6b2b963facadf536fac12434a9e2d3c526dd51c64348bbd1e8251c291dccaf10d248ec9b78e9728523c949484db59b6a36bc33351e5a70632bc8f256c99c5e4e9ab63c36305ae59d2a39c6850d1a1f02b55cdb52d5559d606e9674ad075a0c43354078562072c1415435a01e14b42b0907e9cef535c5e2568b94ee5a2a6f5c6290fc21e246f58e769dab341c1698ed4a263072c1f29130acef21a414b9676a11721ac43483b106aa062414b908b286a06eca038eb728e600e40f756c58ab63e827fdc1cb1ff55b0e323949aad833c5c0c49578ad7f5404adf56bd8e1a1a7433556bb8a921f443dd56b9a36e56c2a1ac189076250d2b5bd5eb29a95ad65b996aea6131adc984567790d206241d8908b286a59da855d0ab2b2542862f28860a9a7072ca69530ba61642826dbc2d31b6d5ace06f80dd1b955ac69079254ad5f4a74836534b8fc24d2a75ccae328794fde436872d27ed422e43481890762422aabdc3b725d935866b08d6504b949c63a19487067e1edab01c743065e1f4c7e4532ba65621b297ac5e925e94c4e39693132c0543a670990e8a18b3ec4776880ea1d329b443189ed13b24af487490c49fb74dbc5e88fdaa9ab489495694d4ad5b2aa4b475287831207bab09d01f17a22f62928c06f24a14a661a395849e3f156c3dc5071822a010483854c796e645ca99bc159017a0d1c06e9336a803388c72f94009d3f0f9474f53e9a29656f28abd15710d1462e43392d510d21914430918b10d60b349f487450c4a38bc1a387e1298e3c7c94c912f0ffe219c3f094c707ca584c94387891bd63b14b568864a5334a64a584f1f90d61f8406e81d51e3e345472e88652d323daa78fc86b059a0f941a395bd25aa21a431280dd0e8a49b478f4e018a461e843c54dfb96ea3faa8c5c8670c4a462c6fd8e0124e21f843e5957b0d423ae2abdc8670fc2462c70088390e8a189443088652d5a55ea75cd6ab1d715ab643084771b4636848de94baaaf7219cabd94c6ad5736bc33652699ba24ae2938d18b1dda21a49f4886707ca070c14b828d1e52070c43280dd24e1462e8c58866a4e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c9098e5f28b6382c6fc87c11c4e3eec3bc93149ecf2194946964914de2764435886723760ac44348f6714b643941e19743246a02f4430849d22aa4d045718d9b90ce2aa4ba189d921ea592453796531562564c5c08b6b223a488cba3945f177a473c86a91032cde3cdc6408abd1a3257945fd8d9a9a974d046a58d2129c24d927b3c73d1ecd4a36ba1886b10c22194433928d2262527a946d74310ce127443482b1039646248aa886b078603741a380bd10ce4d047cb928d22ba03cc7128d6b03323e12a0ece55240d366e6268c5f10d23d045e891f5177a2f145ec8e8728f6444488d886b205a50e4a08937521d6366c7929137283a53e28ddcb8116d621848dd886d10d65d0c433886522623e8457189d921ea2aa488e94a114b63a94911953728be4354751966f15622feca76901f0e2248d405e849d0766313455e8e47158a397c9af8d23240e4d04714864f084a4b84a9193b314de1f4cad694bf2a625d34a908bbb2ce2320462f8b8110ce473caf28bc52b8e414478a93830e8658548168a6f2ebe44d2b38cd2b2a0952864308865093a5d42a41cd3d2b6d3e8643391bb10d65d0c43288691f422b8c52d94830e8621b48989235177a2dac554974313b243d4a3c8a6f2ca62ac48729593157a3464af28bc510ce2e0488e92232e8e517c8e790d5220659bc79b8c8118be5be27d0c86510c21274ba851bb90c246ec4329319a9da40442c185e51cbe416a8ddc86110d621a41e191bb10ca02f498c52ff8b0617947f996c58aba5b1298cd05f0e7a127441b93190906160c2f292ff27f65a8c8aa85230a521684361813f1f42386ca2d93c71cbe16f4a5096711e7a59728ddc86110d2219c8dd88649ecf175c3e894d30a9248547b394f7261546ee82f849d0e7a20dcba1886b23764c6424185830bca14b42d080bd226245548b1946d284616d42df8e55237e511c8d5909d2392502408a80411f8a35f483f575f93da2e0487b9018aeb73cdca9092ab17762e546d7943d284e3f728f2cbd116d62e0443391e517ca2f9c919973d0e1252fcbad55138e225d0c4358c6f2b5a0b949d991910856544ab7cc869177a2fec5c08c4d1e82571c4f690f72706406489a96f8a84f056c1a98299284d5d76a409646aeb750f4b7f4ed78c9a3b5aaf2cb812a7a48dcaf2575997b23c94aad575790d20f0c0368267211d5d56388871923b95d4e434806d04ce423aac7d40d26a60514ac757518bae15249ae515386aa02f401c915322be037c9af503d90da0b34a29903d0685422e43588692116062414b8f6326ed5d3e435974d292a0e4c897817f29615d3603482372b2d562e2a9958b26d95d2ea2d9522a6d354b47c585bb08f64612ba3caa92e8d3a765548e9b15623a74a42968f287a4da4a51574990da420c7cd5747ab265cda7d1c2551f455d161298fa2a05f40bc9d181e303b23d62b36d66d204b21ac05d902520e93ad69598f84ab772194add8862a1ab4474871574390c62194430974321aa3ad41f2886cae87154c96f96fd21f54e1e96f88650aa6348cb7ec73f28f156a662f8c4d2d6e47d49c1947b224621ac43683b32b5255cc7198f072b5a5bf269dcd3b270d5d0618392292a455cfe8078d62ab5b504479f934102ba5522b8fc15d0bae03ca943c20f250d5cb6792972c9d6b489c4314e57828a395aad4cc4d10d65adc5b991f517124e0cb74947b18a6448c9b8957317b23c1c5e292832a0243b479295a8a0633d7481852b596d62dcc95a5607ac0e3ad4a7753f1852e3d8a9eccf171caa1b5c8474eb5a8ea3ad4a0e4f2188f23c8286ad0d527b22194431886b0aa6514ca4093f120b54ad695a95caa1ab489c4314fe598a644ecb758fe4a56b4ad486a501993b24062886d10d2e3d4f66432886327b221acad694790e863a82ad6d54510c54f669138862a0332aa4a778daf1e4a370480c51cfa44a53546d78f251b8250f28ddd58b23764b7c77c573193b25cc2943c039250d5cc643089ed2e61406695a9018ad1b2764b465143a286473a8bbc86b078645dab96d41d29dd5cf67a0973d10d150765548fd31e7e5074b965691955248cc90e973d2d214ce6af58bfb189a21ac99c8f4127b244445b5911916e62e24a4991e52b5a486479f5339989a21ac4348bbb2d6e2f1488a8bd9223255b49c196f528f64dc48918be517ce48ccab9870926723aaa955d5212d42408c95554e7a022539ab9ed6cb27564c3a7c4cf891c4d5c0e62f9702ae77371432990faae73524c8f255bbab764012b9bd0771d655cd6b6890d2ac0358045e2501b90264312b95d72b20353e0e2958f831e9149ce75e9272a03729b480d88629c3b18543eb8e1cae6750a48f24f938b023e4a8d0c86110c621942f48867087a154c8d04fe598f23f92b2fd65f10c15cbe8fa93831c9e434c89b8bd926e25cbab98d2bd20315cbe62a96eb1efe448280dd0f7203651d2b96cd192e574864a3a572998aa5baab93cf7f18f1448674b9120ae4b1f342a187beada32dfcb688866ae473d049b84e75838639d2875d12321d5491e5b98c81189a21ac7d08bd12d4a44fc5fd8f4117b244649c19246ac172af4562943d2c165a3ab33d0f52ccd5c8690782b105155c7e63c8c5318c63f92b8ec47d29713f969928fe4a12b219c3909094ade758fc7125247a6e2314cb75924721da43c4b795601ac02) (ReplayFast.packedGroup 6 0x53c49e2572d98be3134435938328f65ba48918c532ae64f14783928321da31e4b969374adfb219424e92df0aa65bf49b6558b957a581c86c886d23762dac4308b8110ce5d0c4ec90f51552435488e901f07ca21945718c81093a391c75194ed2b165d445fd8e5f14de296c753935f1a4648d48728ab1244638a432797472b265a3c68c95232cde517c5b992ab2bca1f4ca49974f17762aa468c95e5178a4c62b03cbbd10d2436443691bb16d6218462f8b8110ce5d0c626886b13b243d455490d5223a2af41f2886515c6320424e8ea32ea2296c91a8ea51562488c56295372cde517c79b91cf2c0e219c5de8b81157a2aa44ec90d910da46ec4328861093a5d4452d8ea515622b145718b6b21ea4474911953728be473c86a8ea32cde3cdcba1923507ca32044348bfb2b1629bc8728d192bca2f147a09318ac0f2f447a0911523ea446c9c38a6f21ca3464af28bc517b23a1ca3d96e92246314cab98f351e0e581c869572d9c625cb298ccc5f1702219c626886b22264464ae3938328f65ba48918c532ae64dc478391352c0f4a0c876960718f1562e432849d25be562a76bc42b1dad43668dd886121b21cf4388886710d620e48088865093a527c2c185e522aa0e5c1c58eed22d651b490393192426397c8d88e551cd2186c30491c90562097c71382331f8543665de8b6b13b243d455490d5223a46ec86c8a5b1d4a488c8818ab12e8648d443290932c9229bc87297472cde3cdc5c0945f2b261cf4430849d10d602f443483c3157a160c2f2915510723464571934d20b65a3caf2855d0ab62f14923839728da481c9a091b11caa366c82f84831be63bbc8df85a11cbe516c70d85bd24fa46ac84e91c91c4d424e8dd90d910d20cc419d974306820f8c852886110ca21a443580bd0786424c0c3849d22aa3dac079925300da5a7c0a79550a05b21a41e191dd234e3892b03cc6f18e20c9419387a12c0d46ee5b5886110ce5d0c626886b13b243d455490d5223a46eca40902d10ca2b8c55e849d1d461794bae8e0f20b648fc52d93d701be2ac4911923516e62b14a9b929d2a8a15742ad966f255629bc8728d192bca5be4acd96a5227e40f488d8c8117f64e0c91096f4adf32dac8dd902d15c62af4554886110d65d0c4338865093a5d7491f8ab1158a1794707923514b62764a40905b01be551453790e51a3257945de8bc527ae43d488e92232a6e2dcc94e949321aa3a8cb3792ab18be40f464096f8a4435d7c9e24df980da099c991503d86ce0d1c81e502d90d65d0c43391bb205a2184158948123721cf4432849d0e2202f443385e522aa527c41c90112c8e51548b1813102665a141c891311dda4c6486292131cbe176490788131cd237e49108d351f0a47fc6b4952d22b21f7c7e287c0a05b2ef44ec90f5155243545b58ae31d4644744308865093a21acba18867237652047b48a5b1d4a488ca9b966f1e6e2e04a2f8ab1056221a47a083c3246a02f462f8c4d157a17948aa92272c8e5154562916314de15742ad91cf21ca3464b4795e5178a571c5fd9383205a0d1ca0396991ff634bc68a9032a05b32049238131026636dc9078e2105063454baf915d235244d408a902d18de4dd41769752a3772dac4308c5f17025d0c626886b13b243d455490d5223a46ec5e88865093a02f491a928d10da514c75083b319021d0ca3c8a6f2ca62ac49119103284e1c44a4a8bbb2322481c72a8ef72392296ca8990e52e8e564cb37945f1e6e2af468c8ae32d1e57945b996a5227e2f1488d8bd9223e55cc783928321da31e4a3d8e872bde55c4b4896e0a32352545dd94270e222dac4ec90f51552435488e974310ca21ac8dd928d28a63a843a1947914de594c91191031562320443683b3017a218424e8c5f170231340ae815b02aa464457195ad2a6e59bca2f8f3728ae0f2c1e48abd26a62b149128bfb23c95256a1387112e862194435928d1d4221b416a82d3076602f44308867292a2aa4ba189d921ea219443591bb251a514c750874328f229bcb298ab110da2af4562886128260f2ca8d94270e222dac86a911d2446440c6409235093a2f4462f8b8110ce05740ad81552a922b8cba893532a6e296c885945f21ca5d6c68c968f2bca4ce2a4ad4952682395411a823700d23bdcae695051fda010c158920f1b56358c68a8e02a84f2dac4ec90f51552435488e974310ca21ac8dd928d28a63a843a1947914de594c9119103156221b416a82d319020ecc91a80bd10c212745e88c5f1702219c6268869177a3d04a09951b157a0f2c562942715525d0c4ec90f510ca21ac94694531d421d0ca3c8a6f2ca62ac44368869157a2b14a0983cb2a362ef45b590d5223a488c8818c81246a218424e8c5f1702219c0ad815515c65d449a9953714b6442ca2f90e51e6e473c68c95e5178a5be2a13d495268239540349505284e483cac792fd22163bdc8e48f3714b6444487297471a32517c91291f522362b8caf295c92a9e04540188fed01e94a3643088652376219c9468f67093a5d0c43585830bca458c705949f10d612748aa92071caa51b477683b32e86160c2f29163202220e48c482b10e221cf405e8233236251546a5855b24261f4ca2d8e690f821de4acf4e0b893a1c44a4f9155240e39548e485830e7a20e4a368eed076640448c485e5017a46c46a587d328aa)) (q (ReplayFast.packedGroup 6 0x4d263f08f04ad7751a4a3586470fc22184ba1886b0e7a5aec38892d510ca127478c919f0f823c0c8d5934925365acc3e780bd08d24d9493b8f5520355aeea34974310c251ac32387e110ca5aec39e886b26923b1c3e0510d893a4432763c8690c8e5acc05e919f093a0f0c2f2858322aa4de47638fc522ba3b1408c916508564c8c77c806d2c2151ae43094692e8651acba1886128d25a64432873d2d5240eaa35c86528d621b277cc4e72131411e2739046ad335a64436886110ca51a4a359742a21b17949bc5699977a2dac4ec90f51552435488e974310c24af44f68fe32446440c558946910ca4c0491a8a5b28c65d1c9758f3710d23d04b548ae32d1e5ad48898b7301ba191c78c849d18be3134435858325fe489ca2a8f6b269a2f4453787ad17f61764b4c91f52b8244649c1842b2b8651ecb5e943922195aa68cf8647093a21ac16696a92262462c78b8ef91a4617949bc924b0f5a4d5284cc4332131401643580bd0bca1274b23919d22c616846909253281255429eac7e10e4a4f52a35c5e5093a21ac1f282cd28a2591c0ae85d701ba0d1cb4c842b28d6416abaad2d520224a6aa35c86b017a0ecc166946b0f5a5aa478b8d671e125d5492955f1abe24012a6dd4db205951a6ba1886b10ce51a4a98917710da0ecc163886110ca127405e941920ea0c5418b975d07c25074ba891531da63eac69b934102aa477c95993bb21115d76435886d2eba3f327ffc86d10d60ecc76d5177aa6245dcba1946910ca2184a4f886b06aa02f41638fff10d60ecc1aa80bd283a562aa98d74310ce51a41b5886b2a6221b41d982c723325d040d183cd056242dc099920f1ce6347caa55741a8d245dca98886b10da0ecc16388612e86219c89888650bca391ca7694831cbe193c82d97412dad5ce65b992ab2bca5ce2a41d4ed2906566aa98d53110d65d0ca34917710c2219424e80bd1bea51542c19155202215742ad80df1cbe4b4cac194c923663b5c08a811110ce0ac40d1836b1a4e552ca4f4d279a4e398276bcfc51dae46a2aa5c2b103460dac43582c72e2e552c894927b259e41f2a98d17710c22194a2a855d0ab6566a8bbd46910d245dc433953110da5d0c435946910d2498c16393daaa635d0ca98886b28d22194686886523122182686cd0d290e51544304d0d9a1234348ac80bd10c212747b191551f893d8e433836b0082342468691591ec6218424e80bd22aa03d421596c0a8ab1794a2a4f63818a489c83f56c190d2219c931804106d6068c86c96831cc238849a282210cd65b0438c8f62aa6351a4434917710d251a4433974310d654c443682c724c64f6e4368d5121b244baa98c86110ca21ac434946910ce54c479ac49d0b0617947b5955102a234cc6a0960f272554c64358869078651a4a0a8c812e86219c4329235177a276487a8aa921aa2dac5718ea3223a21847b292232a6e59bc79b8b8128be2ac455e8df5244e17945628a5b14de51548e795312ebe15742ad95e5178a44d4ab68f350bca160c4358f910786120c41d8eef1a86168496193db1ae93cd65e890d306d621ac7868c4d03463d0474391131c9e3cd462996eb293a448286cc86706d6010c0e68e729bb73e446ed8e24a8d351a4436873d10ca40ecba190d92c7e2184a34886d10ca127443580bd10d20624bab91591fa7219495b91550b0617948b193469ecb276487a8ea52ca63d9452d508b90ce0ac4141546990d65d0c4308865093a4364a34915321161c44433941d23923f4caa7913106aa02f41d982b12c7e55c4ac596fd14de507c55e886721b2408c5c089d921ea2aa488e946914b63a9457196652216488ca9b8ab12e8648d4872968f2bd654845e8886b226232044308865093a422c62f8c4d1a3251d49e78b75220a44fc88a911b267631344ec90f51552447452d8ea52cca442c911953715625d0c91a90e52d1e57aca909105222a446c43580bd07664af48019513223e55cc783928321da31e4a3d95ef13da42f299dcbbb2675507e432849d017a391ca768e5f1a464d7c32793f322be548c80781e9283e40baac5c8650bca12747b5858322aa5b349a094aca83b21942f2849d10d60d54a40967b2c8e458c01a8de4a39355248e4815d283951a64308865093a5d42845d74310c24364433908b10ca1274ba8508b90d221ac1aa83b303760a5c845900b250e036c01a9468a3771b0c789575dacf600d44358355093a59ecbae80db1bc9436643590d910da0ecc8dd8b6b10c22e044339743189a276487a8aa921aa447455e958b07ca0ac44328ae3190212742f28ea32ea2296c91a8ea51562488c56295372cde517cb7e8a6f21ca3464b4795e516e64aacb52913f2236581c1c48f6117f634ecb965607989a562c86c886d23762b8c4ec90f5155244741f2886510c21274ba88a5b1d4a488ca9b886721aa2dac751966f1702517cba19235156221acb0396fd14de4394b4792ab2d4a2dcc55e8ac51a32579489f911b017a32045e887112dd22eec5fd95a924665cb269dd6431a755ba6626958b21b221b48dd8ae313b243d4554911d07ca2194430849d2ea2296c75292232a6e219c86a8b6b1d4659bc5c0945f2e8648d4558886b2dfa29bc872968f25565a945b98abd158a3464af2913f223602f464083e107ba2fec9c1972d2dd2342468892cb296e314c7069475028e) (ReplayFast.packedGroup 6 0x379689a9700acf74e0ca1c947b28d3314c63c92432e0d545e5e28bd92e013f862358fb6ae034e0c8898e4f223e5c02921cc5f1efe490aba1c86b2e865aec7f0886d06aa545c4308865093a51a4a4081332cf63fb401a8de52c8d51a6ba194692d763f84436950b10c2219424e886b0bca3ffc3f0915320f241d4b6780df13b243d4554911d2a16296c75292232e8651a4b5d8fe110da218483c8ae32a6e5994558923510ca12742f291af1ffe0f84435915320ea0e1ca31968f274a44344f687e107ca3dcc5fd82d50e86320462f8bd128324af41aa80bd076631342ae855314de54ac8108b75253a5a84b57886d07ca32041f0886b22a63ffc3f08c5f17a250644328355017a0ecc626803522be03c48ce93271a7a444432886252232432483d8bbb1f6a3eac7d6931d04b6403c140925aad5f4ddc7158e5f0c4a432483d8bbb2d5e445488c8faf1f6a487499395712172139c21594ad217d5b3e1f28ff3267a3e4e2bf8f929f5f3ebc7d58fad2d9d41d63f085e5093a21b443580bd076642dc83a966d108a4d7c8ce855d1a7a1cfc31290cf2ade4f4c7cc8599297141e6ba194692d763f84a85886110da2194a8b886b076641e471595ff13b243d4554911d2a16296c752922321aa2ac4ba192352d763f84436951710d651a443091af0766219424e8fff0fc2514ca2b83cb1ee6518cba391010bca4dfc886933f177627b483c8e2b17f62af4640915318be2f4495e8c4d0aa6397c5378f570c4a4e949e98f372c364674571859921a252e45ba84e72d5e3cfcb8955ffabfe194c3288f0a9ee75064a8b886b06aa4fc47b996772aad586ea298c8117f6515c43683b320a2481cb0d8d2b200e091c5f282b12e6541e6436945707960ecc82882d52a3650641aa80bd1fda3e6c96294c5006a533c08b80f0a67f21ac8f48355017a0ecc0c48297267e41e40e290cf2ade5d3471395292bee090a8d7c86d10ca179424e886b0e42120c9e484e9235e54441f290030e860b1c6f5500390da219443583b3200621a476d9308aa231c848d784830e424f2427485e5093a21ac43683b320a23f343a182cd1bd5555e7f69556acdb21ac05e83b3268259b4a8853099c8e210c3f0862910d602f41d995111e2e061498493a11cbe128c8a9935f204a4f827b9c86b06aa21a49f881892b2d542e432950f2ea140d624e9646a0db219424e9750ad135a34b445173a2e641b283dc86b0786062414b907b064e0f0c81a950aa67f21ac1e18189052e41ec146956f267d3f86430946910ca5d0cb5d8fe1233e4b54797d0111e153f864358865093a02f443483c3201645947e953f190d206249f856bba8d25d0c43596bb10c23f8443683b3058e219424e85e5017a191c8cf8f2f208a3dcc435849d0e4246bc72384830e22191c05e85e510da0ecc76d94811ec246e47f9919d22c6176472f860923fe387caef8eea9ee74ff41e683dd07c23b6cba89481233a458cbaa87d324523dcca9d94c51a4255d418a830925a24e52797c86128d221acba196bb1fc2219424e919f0c8e21b405e85e5058e21a4ba88f2f27fa35441f09481233a458cbaa87d31f8a3ddc7288d2129b55d563f087c10ede1dcc6d38f5c9e5f3cbc4364fe1a8d221944308fe110d65aecba186472eaa12748aa9189233e160c05e834722ba10ac76094e7105620d4b5e87ad28a95af632390110e225af43358ed90d3e59749e34fe196d6276487a8aa921aa4474ba194692d76218443288691fc25a6c52d8ea52446440c558886b0c8e48d405e83c3177a127455e85e50b06455456296cd1c864b0c3a182c7232a29bc87297471a324bac79b8e450fa63f14a1991711a4245940c38dc11c4a568c0368b7325e204dcaa68d3327254b0eba1946910c25aec43588650b061794b66849d22aa21a47f0969b017a0f0c96187d3245245c46908319205a0a6492952c3a8d23f84323942a9c8b191ca154e4390c2219424e974328d25aec43591550b0617944348fe12d36467c32380bd1c86583c7228743058e4b0c8d696a31b86414c36193c70ab6386c2e985d92c063bac84e93ed2865391643088650b06120c41d94692dbe5d0cb5d886b10d23f84b4d83c31c8a1f4c914831920093916323942aad37467c32385492d3639127f0c8652e862184b5d886b10d2127416280dd068e42947f0918924a721ac05e88691ca20f0c2f2858322aa494c079806d026e34cc0a88d412c1e5a7c15990c2a48f53b472f9522a5e32dcc94e8583178a4bc49a59246a7db4fb48ae4ec1858a0ecc84883e51d8204ccace4f2f9e5e0f948d195bcad7751a44308865221a2dac4ec90f51552435488e974310c24af44f68fe32446440cb5d8ae32a6e4bac55893490e2251a4a358865246a1f847828a5b28c65a3c5b9929d2d42467c5fd8c8118be31342f293d52c5657c4ad296a514de4464ae0911f2b865172ad2c49d18de31c4ad28f3f0f3a4df49579548a6932184a348865221a2ef4554974313b2218495e89ed1fc62ac487a911d244621aca34946b2d7621a4432934914b6518c91a974716d621b4571968f2d6a2dcc32390d522064bac79b83b31902317c6268f4128224e1c8898a6f2b82570c5e295c72236447cab98f07250643b463c947b17f64e0aa08c8691e7e504435084271bf137aeb0f88430c52191c3f087c11bd643243e78f5f1ea1))) (q (q (ReplayFast.packedGroup 6 0x5794b7f913f190244c4625911b223e2feca5f56ff97f62e0443292912702589c55e95cb1552218495e974310d23dc452d89ed13b2437ca42953d21ea447487493311d662dac5b9929d1776435488192eb1e6e0ac43888615093a1f2c7bf8c5f2dfe545c6258be517ce3a84a2b82eb2392092c92495cd0082347c7309345044255e2a5fcb6b2a7a2dccaf2913f17022f447bf8c5f27063caca3d8be517ce48ccb488c790e1252fca779707278a542a8fdc71110c21cac32387e123f64e2c88686732c65572e5548861257a5d0c4348f7114b627b44ec90df290a54f487a911d21d24cc47598b6b16e64a745dd90d522064bac79b96a517a2179439587cb1efe317c431972b0fc6154c29595cb17f64ed490190af227e2f145c0938317b2393c88f97011902514c6258ded1efa3caab80cbbb2d6a21a462f96ff2e02312c7be91e9245d589eba1938110d22194b8a88609e8f44c46255715ae2a193ca415381955243a443092912e86317c4329381246a3d1c0e596271902541c3f18a6f1f463d0455e968917f62b8c5e88b6b1702276487a8aa9223a4cc4b46974728be435488192eb2b265d0c7bf8de4ae2b1f2cb8a4fa395525d0c432929110c24e047a396270fc629bc55e9689268a072c5fd95071902073491a8f11076e43a47a08fa3049e5c0c8e283b705d65114ba4806904fa090ab81cc4b15c62dac5c089d921ea2aa488e93312d1a5d1ca2f90d522064bacac996ad16e64aacb814f47ae8621949488861270248d47888b6b13b243d455490d5223a43a49989103093a1cac3e58f7f18be3d1c640950717022fec7fe974517a20ac47a083cb051a2af45718299158a54dc975945f1a362e044ec90f51552447487493312a6e517c86a910325d62b147a08bd1246a218495e89ed2e863dfc62f815d0bae296ca318e9d21be5ce49558c4b2a2e481c11a8bbc9a37591c2c0857f28b61f043f18a6f2d1a5a246f2d6ad2bca2dcc955913f2926545cb808bbd17b23dc45e38a5b2ebd5d165b5974310ca3d1ca838b81155243a44ec90f5223a4cc49488861270248d4395947914de5a34ba3945f21aa440c975959317f632048e28f11076e1f2c62f82b11e825d141278283157a2b8cb4495e52d5a2dcc95594931bca1f04b8193a31896418c68d82eb201e51149f980692906423a6f2cabd10c2179424e97431efe2dac326864f1a7a520c8518bbd0bae2f1452d95c72ebe37927a3d74310ca4a4443093811e2221148e283b716d6276487a8aa921aa447487493312206179424e8f7f18be037489890a5065e312c7a38bd10562546c7a083cb25fa2af45628bfb1ffa4f74571953725d649bc5718bd110c2179424e97431efe317c5b58aa9201e010c9f99275271a38ac997864d1e154cbe9978bbd1e6e444488c911f2cf63a62937d4e5265e2ef479b91112232447cb3d89d921ea2aa488e90e9266254dc56292fd056244c46258367108a5d0c3958e9926f249bca338e0527855396326864f0f6a348ab3dc7e30fc229bc5c0968928be59ea74cd7430e563a649c58e949d332dacba18aa917023a64a2f8a6f2d1259ea997c7cb1ee24ec421590b89d331cac3e5852b27863a649978e691b3a53947c2546781ba211439587cb265a519c6b18e692562505c864852d0f2241fc90494e49e8f5d0c432886125220edc9c08f11108a218424e85e52bea0ac4141974510c2120c1b385e5093a1cac8318d1b201e58349c693f3239a49d437686f31c56139c8c093ff1e8d3cae5c08f7f18be473caf291f51e5557d639587e12be94e067888845238a179439587cb10c61f8c2a9852b2786589c7ba93811cd2403c15890630666450c3e05739958a2aa4b568d192e715c569d8842529053cae9c18bc528f62f6463c93712a165c1a7b8cf451ee14ad655489d925694a465b589d921ea2aa486a911d10ca4a44b24886314de594c9119103156248d4ba19507170232049898869177a317c7a0886113da5a3495e91891eae564cba38a5b16e65ad4975945f2a565a848898bfb1e562f448fa93831c9e2b8caf294391d0243ac89b90d3249f2af4baf4f2b90ca21842f28583237a5d0c720872b20be120cb0f934d28aa3cac2ad855d1dde3c9c3ec924ea52320e4ba1872b10ca58ec43092910c8e1f849c5910d1d294a46ba18f7f18be219491388632262312c9898bbd16d6276487a8aa921aa4474430918914b63a949119103156248d453790e52e8e4bac79b88691e824af44f68f572d6a444cb398bd123ea446c88f952b2b262af45fd938315c63ffea3d8c791ffd59ce2f28583237a3904395905f09063a7cb0f967323723cac3d8924fa1921bcc6d8522b8b7248aa9e5c7932795454e8a98862a4d31cb49c592691d2a148c3d3924e9f0f21a47768f869bb321a43968eed1bb1545e5c0886717a254f4af291cf16e644fca8b567b97a23dfc62f953d2bca2dcc89f967aadff5bfc9488bbb10d22f44b7f96b52e294c8643487110c2a1f2c8e586711d7a38549908fb6a6e71c4439a87371c464e46a2d9390ae072dacba195e52926444c88c97032706571c5e28bc7177a5d7c9b98a5aa2a70454020907e9b6b367c6da8d7e9fff2ef4ba18f7f18be5794a1c8c5324863fbc71e8eab227244dcbaf90d2a1d3218495e89ed13b22ac47f190e8ac17296c8738aa92c163d5aa85cc532485) (ReplayFast.packedGroup 6 0x3464af2913f21aa3a8c97592ab2d4a3dfc62f8c811e822f44baf8bc72bde2f64727911f2ae63c1c94190ed18f23a045fd9370ab1f4e0c727911f2ae63c1c94190ed18f251ec7408c4b278a02f4ac794ee9db7597c1f297430e56362c9b583cd2cbe219424e83e52e861cac76d85e50562068c12b8f390f965434a39868b20913b6eb2f97430f961cac1f2886522aa276487a8aa921aa2dacb2f8ae31d4644745379653244654dc9758ab1246a219424e975114b64394b478b73253a5a8455e8d19158a17949b583cd24f6098c15881a322520dac8cc8bd1076e5d0c86c95e52ebe524c89f8bc72bde2f6476d93450c9a347c69e8f0b1c4a467471592f7045e497a76dc8650bca0f3415881a304ae3ce41f2872b0f961f049a683e519023d041db8edb18964b245fd9718a2ab157432787b8a69b1df4772536bae86597c1f2936b2a0e219a9b5d7430e564daaa48d13529214daeba1936b10c221942c191bd269a39041db87cb0bca120c8aa945520be4814b23960f2b6e15747778df327fe204478591bf2546413425f84bd2a52481ca3b8e271c62392ca46866704c64f629b5c8611552597cba187cb07ca21949b596e710c6276487a8a6f2ca62ac455e8ac516d6541c5c08ae3223a488ca9b945f21aa3a8c97592351efe317c640849d2e2a5d445fd8bbd14b63cdc8e790e51ea63464af28bc527024e0c727911f2ae63c1c94190ed18f23a04baf91352e454daeb2f83e52e86362c43188612cbe21949b585832e860f946c585e52c1e3b44b2f886528aa15742ad8eef0b061794b66836b090620ec6a19153093a591c8aa974323320f941db87cb2c3e417c3be93ff2b4e35548269529240e04e4a469059033646ea9b5d36b10c1362e43285531f52550c7bd8d8aa6d7597c43283e52e864dac2a992df1ef643ea9b5d65f10ca179424e83e52e861f2c9b587c10f7215747c694730cf246b43f391472af213ac30586111a7a3e6472690a29f1b597c43297430f960f949b587b90aba2fec7c6948317793e36b2f8ae310ca1274ba88a5b246a29bc1f28c811f193936b16882f2cb94e067a095c69f1b2af455489d91d4a2ac45628b6b21ca3464af28bc52e865d7c89a8f8d2cfa312a7c6cf8d18de1e546384f8d96d63a9455890e52d1e2dcc87a911d244654dc94e8abd158a3464af29493178a55b486a8ea325d65a849c18f412e314dae432849d2ea2296c2f286470c9a193c5fd8d231a7a3c2c3d791b9214657142ec8abd155227647528ab1158a2dacb2f8ae3246a29bc8728d192bca21947238bbd178a43d488e92232a6e5a3c5b9929d2926179424e848307ca3204ba1975f2c3e44d49b5956d270635a4b3e8c4a9ad343d486a8ea3223a3a94911953725d62ac4872968f16e64a74b508f412e313c6e7238f0a9ea73d048895719a2264dc488c9718a377218424185e50c16397c71591bb241e4f647a98f1b1ad23e32b2fd7432cbe21949c08e4d270221a438897430c2a1f2cb2f88652bb2218424e95d727025d0c432965f2bb24dcaaebc3cd2cfa0ac439581a32bae44a493d82571f4a0ebc6fe8df11a5a472c9d895791c2a345c71384bd25093936433872b10d218543888e4d0d3a1a7c3e58f091df64114a834efb90d239047c38583102e12b4862934d1df534b69a2828d1a5a35bc73d91f91d1a01da9b9c8691c8e4dcc43084830bca127438886150f963f34aeb93211f4a1934327945b1fc237f4ad08df11bbe36d475e92731c4e554c7db8e110dd612cc827532190d218543e58fcd2bae3e946f893211bf957669898868a7035d0c9c095d92a0e219aaecd38110ca597caec97430e661f2c9d686472cd25434a398f1f0aba1a2c33c95790c165b529d6d74310ca597caec9381244e218c9d68733076e1f2c430849d22aa39fcb2f95d92e8621949c0922710c6160c43085e52d9a12748cc93ad076e1f2c41d84832c1e350c8a993f5268a483c6bb8e2b00d2397ca94860b2d5650229fad74310ca597caec93810b0621842f28ed10e661f2c9fa965f2bb2489c43188610c9a576499a90d92116458471593a6a7eb1df43e04e7f879a4cd415890d9034645048f391611cfe38ac03487c12936397c97b93f50c160104abc82211cc15b56b6a8860ad575aac273904aa703597c16b93349fc321a437d8fe0acbf597c5dd938110ce405c5bf8b6b13b243d455490d5223a5d0c4348e1d14b63a94911910322163cdc8e38bd10c8e1c443e5924115622af4562906f2ba64454a2f88652a0e1f848e58dd928a6312c8d092351efe317c571943d16e65b7489f911b223e3c4439587cb29553c4653790e51a3251d4b0495ef28f631e4b83924318a62fec9e2565fa702219c3f086472e862194a83872b0f96597c78891c5108a0cf49e58861221a542471ed26b28c9597e9c088672e861f84aee88652a0e1cac8de918b10724ca49e5965eabdb2aa44ec90e51a322ef4433901716fe5d0c7bf8c5f16d657b4b0490d3226e31549218fef1c7a3aac7f39139248257e46258719234d471e432938110ce5d0c3f095dd0c52210c95891c6aaef4b7cabb864d295548562a48f7b242a53dc7b4538195c64e045dd8b6b13b243d455490d5223a43a4998910310c24af44f6974310ca21a47b88a5b290a2af486f8eb325d63cdc8fd962728c64a447bf8c5f2a7a2dccb52929d2b96)) (q (ReplayFast.packedGroup 6 0x59249fb97432cfe541c433567facbe2194ba188612cfe597c43293f72e865a8c430886d23124af44ec89ed1eae2dac5b990f5155244744318a6f2ca6488c558968d246a5d1c94e90d522064bacb5096a5157a296c5e88bfb0f961ccc6408f4115c6415c87b8bbd1fd6570c5e2972f2ebe5cc4a868683236a1f9c84e567fa0ae21a2b51d65f10da21949fb97430e661f2c8aa96a32cfe397c6918860ae7f21842f2849d1c6e35fc158973ea7ef21949fb8fc72d754fde9fb88692cbe527c43252d7a8aa15742c191b90bca127440887cb10721cb497293cb1e324b5c7758f992af2182c3a88f0b2192549c23e868909c54fdeb2f886527ee219443085e5093a597c436917310721cb4972970b10ce443478c938f0a5610f495c8f831e92426491e538fa71e2f447a0970b10ce405c5b589d921ea36d452d8ea52cf2438c4f68861257a439c9989103155252148838b7f28c621948d092352e8e517ca90911122e62fecb2f8a6f1eae2dccb6e913f2706393c969960915c65702b85c86110ca597c436957710ca597ca4f91731efe317c7a0938f17a2276487a8db514b63a94b3c89ed10c24af4873933110ca2b8ca9b94632c162dac5b9929d10c648d453795c11fd647d4871910325d64aac8888bfb2706393c88f95c32cbe2ef4a1c8e812e1631e48798f0721e23fbc9218c55226e493c869517390ca3f1c8b9886110ca1794b2f886d0b064f9a8b9d17310c22194b2f905790da205c39990570ab65152972c8150faa4b928b9cdb514b627644f68aa910c24af4a428865177a2dac87a8ea52cf2438c91191031e82597c4368583271e2f445fd886314de3d5ca95923516e63acc8b992eb23ea3cdc9c191111c9e3e0443396dd28723dfc41c8f19275e39047f2c86d1022219c32387cb10c24af44f689d915c646e4ae08eeb2c1255e48698753226e312c7f24f819e824e3c5e88b6b13b243d46da8a5b1d4a59e4554922313da218495e94852a563acc5de8f5716e645cc8fa90e322064bac79b911117f64e0c7278863246a29bc43285e5093a597c436858315c62af4ae095c328723dfc74b8f51233a5d7c86c90d3226e3154b758c7921e63c1c8788fef18ea44ec6258f81017a4e7ca114f5190da218478c88390bca12742c18e410f964feca7291b9233e204477595790c22182c785847d1bd23d42b85c86d1e324e0c7278f7f1d2e160c7408c7921e639043e593fb29ca46e4783881121e23bac7f7957918ea1d4cb855099884e15c484c54ab8f9652aa969cf7f18be447c5e893c51d0231e48798f0721e23fbc9218c5528e221b47ef855b0aba1cb440b92d525a639929c7d65f10ca21b49c7967f0d82160c43085e51cbe416a75ec86d28aa59fcb518e5eaaef1cb43e595769b6b2194b2f886d0b0637c66df8f68a0ab244c82a4f4d90d21c4435c88170c2a3d346f88db51d7957be15882829bc71b046f18eeea7234e6c1465047a08e218282bc71110da415c808939125a5520e29587ef0ad53be62138ef89e3f1cdc78f558797a23d04ac356818c8e5a02a34d47b264a51a296fc6472855597e4328fc72cbd5c9e9b88e81224655cc78392832e4e43b2b2fd65f2e864b7c43383e52a0d4b7e43292df10c13b6e39596e6a5bf597c1f29743093a4b7c76d8bbb16d6597c57183e52e861f2c43494830e5657bcb738a6f0c2a1c449fc849d19020f741f097512626296c5fd8abd13b243d4554911d2ca6488ca9b90d51d464bac79b8ab1246a4394b4796a516e62e04a2f9593239e5d0c7bf8c5f1a32579489f8bc521ee550296fc8630aa64b7c6c5873526d955065e88bd9270655047278c4b223e0eccab98f07250643b463c8e8126e22f945f3923304e6563aaf7d48317a23b6c5dd92352cbe1274ba88a5b2e861f2c43486150e220f9439593f9079a0ac40d1825713da2e045718d8b14de4af44ec8f57256a2f145ec8b6b16e643d4554911d21d24cc4a9b945f227e5ad42f290d51d464bac79b8f3906d645546408abd2ebe57bc83393450c9a58f468f8bfb1e5e412c964967d09ce312cab89718a0cf2dacb2f849d2ea24af4ba187cb1db621a430a871107ca520c39593f9079a0ac40d1825713da27646c58f5716e62e0457190f51552447487493312a6e517c91a8a5b14de4ad489f8bbb21aa3a8c9758f372d4a2f4455e975f2bde393c2f28f391902419c9d895791fe21ee470b92c92df63e1c25e8f6aadf759f462593252df637843be87770ef61f7c6fe8da70b36484c41086cf0b86547ab7dd67d2ae6312ca3d96faa90721944308edb10d2597cba187cb07ca1cac8aa9482a7f34fe4a864f1b9e362192950d59317a25a3caf28b73227e50e49504edb90c2597cba183e51db6597c43283e52e861cac3e594ef2cbe2194ba187cb0e560f948aa936b1ef6348aa77d6e710c53b6ea838866a13b2b3c568901d248216fc84e536b96d62aa44ec90f52cbe5d0c9b5872b0f960f944328edb2dce29bcb298ab115c648d42a48a5b21ca5a3c5b9950717024474911953728be564c55e8d192bca44fc86a8ea325d64aacb528c5f19023d045e894ef26262ef45e28bd917f63a1ca1c8e4f1d0243ac89b975f21a553be76d965f10ca5d0c3e583e526d61cac5b58aa913b243d4b738a6f2ca62ac457192350a92296c872968f16e6541c5c0911d244654dca2f9593157a) (q (ReplayFast.packedGroup 6 0x3a0463c97072486315471e90dca3f75d0c8e98865242a47ea78cd74323a64c4c43251d39d7a21a47a08bbd10ca5d0c90a9507202e3dfc62f8bfb17a2276487a8aa921aa44749fb948116d621844f692bd093a474c5bf91a11fc6488c881910b1e6e444478c886d23460f94b278abd15c6574c2f291f52706393c88f95ed14de3d3c52d93d721be5b74a1c8e8118f238f4b8394752d0a490aaf6d743242a3dfc62f8ebd10d23d045e891d3177a276487a8aa9223a218495e89ed10ca46847f1922327ee3c64436964f2ba647d480b8b7f16d64354881910b1e6e44445fd93831c9e447c5589507157a2b1457183e511561274a4096892a7a5b74a1c8e8118f21f2c32387e12c8e57742eb923514b657b2b42d60928e2315278cd1d32e863c64a8352d7a46a5ab28e9c86510c2127475e9743242a541c9fb948123a62194ba192152a0e21849fb948125ae0f94b42963b221a20e42f29268a5af2194ba1921525ae21828e9c86d07ca58ec88685e510c21f2c39586470fc2591c8e9938b1dfa4f2cb198f39108a39a494a52d78c8e1f8496b93faa42b4fdca40921527ee48fc43681331d7a4ca443382b12252068c1e682571cf63bcc04b80771d1a49ec098920f2aee43647c2916124be499c6b893fd04620a2c1ee91f8a42b550c431523fae86219498995779d7a21a47a08bbd2652219c0d182b1170255dc64089d921ea2aa486a8b6b15c63a8c4328bfb17a244749fb948110c227b495e849d247e2194430849d257a27b475e88691e822ef4994886705622e04abb8c8113b243d455490d516d62b8c7518bfb17a24474ba193f70e66485452d90e928c65214998960b2a6e2dccb5a92eb28be5a8488a85e5244e2af44318a6f2a56436491a90f7203257945e3972f026204cc1e696852a66525c79c934ca47f21b40988133079a44a455e920f252a591c73d85d7247e3bcc52d93d72446593c04b948521be2dccb5a92eb28be5794b50911523ea4e0c727923b0726551443190d927b6497c933939b05154ca6ba195772a0d3bf6a5c84b9096e19ac33d86751df955de43293f729022184abb85e927cd55de82295772652219c43088652e864fdc43190d92022415c74f96c9225d55de82288652e862184abb8ebd10d24ca443381cb05624fdc43190d91eca04c409983e5079a44bc9c8925e9ecb2fec75e88691e822f445b5932917022b8c4ec90f515524474430904510c63d94911953728be219c5de8ab127ee219455e8ac5239e47d49c197431efe29bcb4495e52872435475192eb1e6e44447278e970bca127415883610396068c68f9481246a03747b4919d14b65d7ca388c552dd631e48798f0721e23fbc63a913b18963cd41a391712bf54ca6432932927ee41141cb8f512e854ca699490451e3321944308f190bca443480b89d921ea2aa486a8b6b15c63a8c5bf910b223a46847b292232a6e517ca90849d257a27b4ba192e517f63af45e893f729021f2c79986471ed21f84b23931314de296c7ab8869177a48d45b996dd2d4a3d045e2913f2872561c7278fe52316530c23e94b91dc612e48e94fe5ae863dfc4328bfb1d7a2f449fb94811fca4fea994d63b208a2194ba187cb0e66191c9c58861221a460441c91d30fc2148c6d3878b0c4a4ca2a38cbd128e138f63f086470f965b2c90c8e3d24813af675e954527ed3af643297431d7a21a4b8a8860a0873d148214ebda7ee3af443297431e9a5424a838c5f10c25c545de8f5310c21274a4096470bb21794241961f20be46e4a8388670e561f2cb4294552dca45546f18f26aa135424434974310ca5c544305509a7ee3af4a84839307120e5c5b5886313b243d4537965315524474911964f1dfe2e04a2f886706d604c4099920f1e9a32045718abd15622b145fd88652e865204430849d0bca120cb2396892ea23fcca9e95e514b6521c5b99493246a5d7c5e3938127063dfc4219715230a350c6f48bbd22a65cfc89a8d69291a312c85d95511bb53d4e5b5886313b243d4537965315524474911964f1702517c55e8ab1158a2b8c43096892a7a2dccaf294931e9a219424e975114b648d4baf8bc72702219c86a8ea325d64aac7a98bfb2706393c6409743226a3d04b935509a7ee3af40998eff10c654249fb8ebd10c221942f28eff10ce3d34ba194812d0a525c3be8ed0aa134ff486c91609dff5d0c7a69506a08715248218df69e9b3d3443393f710865d0c432948110c2127477f4f4d9e9a21a443297432e2a21827a6cb6b10c6276487a8a6f2ca64fdc75e8aa9223a488cb27974310ca3d34a848b8128be43545718ea325d62af45588ac510c25a24a9e95e516e64aaca4994911b7e52042eb9646a923296c89892352ebe5d0c7bf8c5f18962fec5e39381270651ec63c8f532232447c4308ebd07ca2194b8a8bbd2922314c92196732e0d54266df884327ee520477f4f4d9d7a218c8988f4d208a3af443193f72902219409891a32e8654241f2836711560b5c93c88610bca58b46df96470bb253948dc813328aa1ec4ae282b128ca43640d18fcf225e41949b4925c9e9b5d0c432872b0f96218424e85e51e9a4112a84c8ab29020b5c1f28dbf24f23bfe32387cb10c244342f284830e42591cb168eff2a113af6432974310da1cb475e8860a0ab21b482a905ca7ef4fdc7e38864a7ef4fdcb2f886d10ca) (ReplayFast.packedGroup 6 0x5afc9fb93831c9e447cab98f0725064454a3d8c4b03124a1ca37806d2b9a55647124f7593b2296ca31934f13da218495e960b2e861cac7ba4f0da69e541cba154d1a9a241b443054d193b2296ca318bfb29a22eec4348ebd284a408c5e890f5269e2aa488e89ed10c24af47f192232e861cac86a886515c654dc6d4960b274a3c345c096b71e6e5ca491991f52706393cb68937117b23dd4aad5729a69e5d0c395947910c53dd6aaf94792d1548ce158934f2e861cac75e8be517ce48cc987917f0e123adc95392931b3a01047348ee92c653c369a796812e8553469a788691dda5d0c40b935110c950969a788672a0e5d0a73bcbd11e825bbc81195209f3f1f2c7cf87bea2474e0c8915725a69e5d0c4ec94632d1a296cb928a6ea80b12742f49040a26f3abc89b53cd841e00e49e6574b8f965d2aac8c8610946157443187e30bd210d4ac88d7ea96b1f8c39594b5280a35fab88d1f52e354d3e7e38864a247393cb6856ef90ce405ca90556ba7ee556c9c18bd928f64dc4ab5571ba2324e0cb8d556b90d6312c7bf956a9edb3db443157258fc61cacb9256d1ada25bbc4354f2190c213947904e81a6e2393c7409123224e3c1c8789115269e5c426fdcdfb1ced5bbe62696eea227444ca1294d0ade33dfc436929d244a3cdc8fa93831c9e447c8938f0721e24454740937117b2556caaf8b810f964b7ab8dd47b264a5c6ab77d6ef2de255cc7868f06ac032dfcb00571ba24e4454b8d5137a1a644daa30d4611ee935ee2738d7a9e1b4a0c88a97111e1a317c9164f439e863aeaa07c1bb281d44de89b9729222955ae9168c752ad5400637c86f520025582ab5d1232e2255aa7c4d6bf2ab63e249c09708a3733d0488951d38e66474c8dc8878aad755ac8778f069fdf31d47f74f899e825b8a86fcabd21bd36864348da11b460ac47c487130519444694e922523ea4e0c727955f2ab62f649b88e81224655cc8888eaaa28b218443285e5228a49649de8f1aae1344649c19708a24b0dac15881bb0346419486c944f224a4582b45c86314de5a2ab68ce81224655cc7839111a5063dfc88a568ba46a5702b84d47b264a341488a9708a5ff219497f886c9c27384ca2c968aae2331ecb884fef98f63fba682cc791a09445663c9710a53b2dd494e556b990255aaab9cc812ae5449e6409126a1df320487754d1a9a2445279bcf3722295486a909110ab7f53448885113a9a2444aa6bd4d72b7d5406a808bc69d5f3abcb684f0b9e16219281bd03725ad52ae39594aaa80334f4a005751aea22192a2ad45510c9443688688609cc3398443350379fc640dab76d1012dd9474e4088829101d341ea2792c7016e04fa6a8cd511a0e44bab9dc2d71b0d3e267c488689b8b154c6e286512e76219298fceed0e66205c98f52eda3b24bb2b20c1db2c81594e554886313b243d4537965315625a3496b5667a01e38127f1cfe32ccd5cae52d8ebd21be5caca3a917d1b813af675e8fc710c9499629188430f261f843959264a7ef2f447a091f4ae57437cb954ebd9d7a55149fb50df93b221844f692bd21bd3af675e91d310ce2e04ba192151efe317c4328bfb13b243d455490d5223a4fdc5b5886314de594c5589223220637c4b278abd15c64baca2f8ac51e8e3dc4554886313b243d4537965315624fdc6f8886d157a2b145b591d317024474911964f28be435488192eb10ce2b8cba192151efe317c4328bfb1d7a0f94a66968914b64f5caf2923522622dcc955913f2ebe312cb529383278a4464a344f7199023dc491a8a5b27ae43945b992ab1a325a94af2913f2706393c88f90ed18f23a04baf93c4a1db55cc87697089e8f2aa443189d921ea29bcb298ab127ee37c455e8b6b23a62e0488e92232c9e517c86a910325d62b8cba192151efe317c4328bfb1d7a2f44a408869177a3d0479b91111e8e3204821923514b6439468c92a09e8f3af48e988671be221b41f29743242a3dfc62f88691e822f44554886313b243d4537965315622af45628b8115c62dac88e92232c9e517c5de91cf23ea435488192eb1e6e44445fd93831c9e447cb448f471e5537c64329743262621946f88c8116d6276487a8aa921aa44744318a6f2ca6488c8818ab11d7a474c4338b812e86485462f8bfb17a24fdca408869177a3d0455e8ac5246a593c571904325d6517c52d93d71e6e473c87296a523ea34649c195e51c9e50e474090eb2ebe51c26f8d74310ca4c4c6f8568994de5a244314df19d7a21a47a08bd1177a2dac4ec90f51552435488e886314de594c911910323a6219c4328ae32a6e4bac79b91111702517c5589743242a3dfc62f8bfb27ee52046f88a5b246a4394ac991cf23ea4e0c727911f2d5a0f948988abd189634647ff56ad90ca4fdca408df114b65d0c90a8f7f18be3af44348f4117a22dac8e98b8113b243d4554911d10c629bcb29922315c654dca2f8867177a2ac491a90e52b26473c8fa90d522064bac79b911117f64e0c727911f2d5a27b495a94391d0231e48798f0721e23fbc9218c55249e51c28e9d3f72902550cba192151efe317c4ec90f5155244748e98e1d14b63a9491193f71e3221b4b2793d716d62dcc94e8ebd23f65b7489f90d522064bacb5096a517f64e0c727911f16fe218c91a8a6f15c62af4a8383e52346405c5e8886113da43dc95e9609278a))))) (q (q (q (ReplayFast.packedGroup 6 0x5d0a727cb811eea5afc9fb93831c9e5b44158836b21b2479c6a856d198be5b449b88bd92a022af47574dc59dc2343c6898e091e3645649a780b71d7a0a5ca0783e110ca0ac4b6c85e5093a0edcba1872b0aa63714aa296e720824d7c3e9971f1a0e0414083932ca3d74d3c43297430e5651e44314f938f6e3e4c82d4f1b9e3621848368ebd1c12408c43491eb1702276443092bd13da3f8c87a934f155244744328ae32cca442c911953717a25a342f2849d2e864c4c5dd8bfb1dc24eac7de8e351efe296ca3190372d6e3cdc74b8ee11a1e344cb469159269e02dc75e8e0905625b644328861093a5d0c43491eb0e561f8c2a98ef522220f84b0a96e726be58a4082810702024cb476e944ea22321a48f58865269e5d0c9898861093a1794b468ef518be154c5e88ebd1c12408c5c089d9257a27b47f190f515524474571966522162eec911953714b6518c81b96b71e6e0ac4b6c8bfb1dc24eac71a940f0e32444429587e31dc2343c6899159269e02dc4308e352e861cac75e8d9f25b610c42b58db91baa05749a38103020a041c0808e591c0a513c99651119efa444486f94749d2f29bcb458e972abe3df4aad84e717b255b49c18e4f2aba317cb688f1d21a62af4757555d8562068c1e6968304ae403caae544fa89e43243ca90729deb154c7708d0f1a26456405b8ebd2d0604149af9346ad1b3b84704886113da21a48f58b8110ca218c536968d0bca154c3f18db313b243d49a78aa9223a4af47f1922321aa3ef48559737220259bc78d88691c6a3df43f1934f2e864c4c4ec92bd1fc62eec75e902327563ef43958f7f15522f449818ae32b823a5c77a8a5aa3d721847048ee11c6a4d3cba182b110ca44dc8f5836b03460f348a288611dc238d48f581a3226e0dac2f2849d1a164d3cba18ebd04be095c79c94bb0c3e1e4485482110cea583410351eb90c212749ea910d0fc24d3cba1872b2bba47aca5d8f991c4e1a0434395270e3a53043e0878f2b4e4b7485f8db9216144de431855327693826433934f2a0e5d0aa86cfed268d57068559076aa7b2b8c83bd0772a793a5e87a8aa9223a3f8c911953717f63a5cae0955e9dc33b84a868e0910c93a5eb5b91f52706393caad8bd926e23a5cab98f07157a44dc941550daa1a573c77094d118be3af415892650562534462f81a32b9e2184770848310864d3cba1872b1d7a5664b4192a71f0a21948078e330422179424e905f1fea47349e0961f0de61b9c27391812b12148c3c587d9253e38fc96e92772cba4d82932c869076e0a5c43291dd254e579a71fc5b71c7d5666acc8862ab9f3b84ae7886310c21c849a7974324ca120c75e88650bca127494796df221a4f24a5d960d0cf613b471b9589279a55ec434550da69e219cba187e10e565432770cee129a2317c75e948503460ac4add836b10ca4feca4f8fa510d20a5c8ec91dd272d56ee770886d244e218aa42d34f290a5d0a6d7cdaf1e4a3702770d4d118be0f34430934f2e861cac75e8ee103460ac48a08eb704ae3ce4432849d2b7617941b59293272e081c3f0937929724f5471b960d09ce13a427594bb0d021a1c8c085230f825b6c3c54ee1a69e5d0c39588670fc25432addc86510c617bcadd8ee10aa653aaa42d68110cd5346430906d29a252144328e0990da2184241934f2e86179424e905f1c124fec2c1961f0d861b0440896c520564f1aa42d34f1552276443092bd13da296ca42946321ea44747f1922329a23c6c80088652bce48d4b9b8d7b17025014571960b2bd63dd486a91012cde3af44339023052e0edcba18f7f250e579c75e963f10ce0ac41f0934f28320a5c43097431c8e4a949638de71cbe578c3d78f9ea58f21842f28483093a587c82f8867269e0edc42197430e563af49638f851cd2068c9588f9f27461f6477493e5201e38948e68d7f278201b42738791253e51bca9490692812456c96e5287977a4bb49438c4b17f63e227cfd34f2e86391c3958f9ea80b534478d8d7b10ce3af414b940eabcf21842f28483093a587c82f8843269e5d0c39588630fc6154caf3940521f6569c3139436a00335ec43394d11e364d3c1db886109065d0c3958ebd10ca179424e905f2626160cb0f922710c640041cb8ff31ed634e42ae855b0bb2569c77791d30fb20ac495396592525400675e8297281d35ee9a795072e853c6e4348861269e5d0c39588650f964554a768f1aab3321842418843269e5d0c39587e30bde5664432849d1db6154c6bd961f0f921f149ae95a70ba640aca1b9001253e38fc31085bb1ede389aa68d4d110da2184ab5918910c955aeab58f0d284a534443092bd13da4d3c4ec95cd1eae296c5de8bd113b243d49a78aa9223a27b443092bd1fc6488c86a94852a563acc88093a51d7a408c7a0974317f65bc4571968aab9b489c436556b90ce4d3cb4097429e1b5344a4f8864a84b5344434949f10c95346430906d13b2296ca3194d1269e0edc7a08ebd284a408c5e890f5155244744f68861257a3f8c91190d517f62b8c14b88652a6e36a4b0593a51e1a2ef49769303250e312c88c956b269e541cba1556b97023dd4b5b956a9e1b276487a934f155244744f68861257a3f8c9118ebd29a25094571953714b6518cb0590d51b524e94432829717f60edc7a0902317a25d0c7bf93131e1a2e04af595211eea) (ReplayFast.packedGroup 6 0x50c44314d4d9a9a375a73ac86905364942ba1d0a12e853f1e7e38864a343468473a922710c539d673a95e72d8e3af28d0d5e7208a39d64328e7510c621842f490a123425d0c8f0872b0fc6154c780961d26f621a44318861093a430485091a12bce3af40e1974323c2368c7908da12b221ba43758f429e034284ba191e129023c02b0ed0a12e861cac8f0961d21824284ba191e127de36fc98b55ab859a56aa73ad1e11cea21948509743263e2b8c4ec90f521422aa488e8861257a27b47f192232a6e411c5c08e7510ca579c43394cd14b6518c81b95eb1d7a361c1668c4b246a45f41b396652cde12748f0901f18be070cba18f7f0bca2fec9e18a6f2d16557ca7a91132232447c55e97592bce513475e5759977637ecb09938328f65d649169371226a3abcb1f8dc0a787478442190a12e861cac3f193c3296a599c6d850479cea21948f088610e42127485097431086391c823928f221a10dc8c693cb1d2a19dcac44e75a1425d0c43288691cea3af4af391e110c21794afa944d10cd39d6af38ebd1cba39d2850d0a110c2127443250a190ca15dc43285d52142428a682d47b1a0936fe8f08ebd1b7e4edc7948f20a1834784430849d21814c5e98b91e0a9eb557cb5f94f529ad5486a9092ad2b7d3416682922d1fdd5d666828fef9fde5d629fbd3f72e095c469819710adc75b8cae391192706447ca3d9573222a5d669418f06ae0b48dc5e89704a1ff154c8094dfbaabe37eca7a955a9b3b0d3c07b5705ae0a367487f51b9a44a46e287fcbd1177621a48fa90ff2eb255c2b82cbbb2d6a48dc5dd886923ea43fcb828f7c9f8b3f149f191d49d5b21ac1a380bd1d5a485a8dcd1b92ab64e04b8d54e9807a53a2b09d5c72c2655b2afecbbb2bfa21a28f0c86523c221b4430918910c221942f2849d2cea3f1cba191e110da160c41c872d2626579c75e834d22fa21a414b903f233a3e5c976502396fe57acb775675a3c221b49138862abfb47d487f96912bf943e672d90f8a3c3579c1f28bfb17a2276487a8ebd10ca47847e38aa92e8644747bf967520465134a07886917762b8cb9d8d87299a037462f82cd14b645f443089ed18963a94a3192bd2c16488cb329537274a5d44a878b812c7e57aca6a8f372232447c55e972b2abe556c5ec956d270651ec6828eab25065c3c63a922d26e245fc0f691d0aa1f579c43283e52cea478475e944d10d2361c4308fc7281e533406e832f0bca5d4457189d921ea2aa488e8a5b1d4a488ca9b9463257a27b4b059235059a312cb9d8c5f2e861cac5dd90231efe543c5fd87e127aa4434537968b253a489455e97312aca3f7c8cf90b90ab6046477c91812c66549c31286892be55cc65e889d921ea44747529665244654dc9d28f372232447c6fd8bd92ada4e0ca3d8d051d564a0cb878c75245a4dc478e973d2e62434aba8cfc726265d0ab3ac8652cea543cba855dd8fc25774724567590ce21948f08fc72e863af4af383e52a1e070c8be96c70e561f84b3a82cd10c2533ca6e85e521aa0a5c1db828d1e525364a6f90471c6a2114b1a92ed1d9a45b4734928120b646143d68deea1ab2af45dd94cf13b243d443291e11f8e2aa486a911d14b63a9491192352bce5d0cb3a8ebd07ca518c85597372dda218495e89ed059a312cb638c5f10ce03743f0872b1efe543c5fd8bd115c65704a148f372232447c9ea8a6f2d1658045ec956d270651ec6828eab25065c3c63a922d26e23c74b9e9734a7ab21849ea85e52bce3af41a68553087a14acaa1904128c215fc2c085d30bb242e491e842b1cce4322a67d5e710ca47847e397431d7a070c1f2886110ce1f8439596c72a1e533c14b828d1e524ee2a67c8651f8e5d0c9898868aceb21844338ebd2bce5b1c06e81c3069a1f841f2967506ca0d74aee872b2832543c2f294cf1d7a579c2f288672d8e1f84aee872b2a1e462c41c94552796397c7cc971ca99f3c8c42283c92796533ca6c8113051a42e414b81e52c6d4786432950f10c647842eb854126b9478643291a123c2579c75e81c310c6178c43082cd10d60b5c3a182b1069a543c19f83330aa61f8c820815d0a5636cc73193b51eda403c9e890631eb239a475b8e332c65478675e95e72342513443482b107ca503c4318865038647843f1943f2e8647dc4328863287e5d0c75e95e7234251349898868a3ef41148fb8e690bc6398c80786892c825082a1fd50f0aee50faaf3d5e71d7a4d3c0dd88670fc24d14a8e9742abcf2184af3886d1dc23a0468788649d03489c4314e87ad6e48dc79b955b17b255b47438e80abcf3b8443288612bce343c7de8ebd1c123c6c57189d921ea4d3c554911d13da4af47f192232a6e599414b83b720462fecba18f7f254a0ac4a07906d1b8a5b641f08a5b2ca65a2c05b93a5253a3e4c5c08f75241a0edc86c91251aa1483662f920d177a3e2462593f120163b541aa8fed049a0994a628eb4a41b391c9a797430e561f2ca7691551e153e4e43085e5093a4d3cba1872b0fc24a3cafa8f9306d6521c9064d0f893a344c6878ebd016e45647e955e79f7a579c4324fbd9d7a382478d8ae313b243d49a78aa9223a27b443092bd1fc6488ca9b966510ca12748118bfb1dc24eac7de8d131a1e2f449528f4120da296cb9280b72b824e948f591591fa63714537968b253a39dc727934f2a0e)) (q (ReplayFast.packedGroup 6 0x34cc6ad8d5923e6096441c8d49212e38048f75449a892436c0ac95e6a8932184a2490db2bce219487f86471caa01bc4348eed229e4b52a24d0a121b6579ca24886b260a02f41d993071b5a483c92a544990ca160c41c944921b643fc32395e70f9651fc862867910d20a6c9288f172af143fe432858321fe21942c1883921b63b4443590c510d20edcaf3829b23ba20e486d95e710ca219c2c18ed110d643144348d4721420edc14d806f204e50c4ad888611e6245a48db8e2f1cbe39748b191a524a23c5c3e5873302b238948ac8e31006e50ec07a87fb20b2453c6e69180a1ff218c87f85e32b6321942c1883921b63b4443590c510d242841db95e7053601bc846925110ce51243e5873302b256c41cb8eb10ff65a1c4309035098a130c2608f5b1e26397aa18c5e510c13b4643088671da20ac4a1890a121b6579c98288652c92218c8f89377237a02f41d981590b0620e42f2916b22c6156c2ae920b2c1e04c48b48e3b28da21a4296948d218a3b940cc8f3904ba358483e560fa6ee42841d988650b06219c86d95e71c424d447769694a0fb35b483e4ed1a862428486d95e7260a219c432964910c647c49bb91bd02b2160c43085e51da2583c8b1852d243e0ac49078e2123fa40541cb940aa863436c432964910c646f4af3815910c221942c190db2bce179495b91632861512643285832142436caf38865289239ac96691bd1ed143fe72e90ff10c139ae4328863237a43fc4305449a892436caf3886b1cd6205c434931b053e5294432935910ce403401d93672c4a3e9498391b7014e34fc887818322b2349405b95b52a19349686d95e7053e21ac7358817294a443c4348183263621949ac8867201a00ec9b396251f4a4c1c8db80a71a7e456469288611a3a075c85c85e5290e416a68ed0db2bce0a7c01d93672c4a4c1c8db80a7221e21a40c18e2501523474b2883972cc65064b615449a44e218a9acd0db2bce21ac7358817053e5294b128fa521b6579c0dd829f260e0ac49ac541990ca1524a0c9307290e5124b2883e126dd39ae735886b0e6620e440750ffa1fe2192735d36721b6579c14f88651dda21a4b12806f007645a48db8e6b0376071496288672cd63f5479c93629cd7436caf38eed10d201bc14f83b7211a4d9c3fd88011cd639d4b129169236e21ac14283970f963ac29b3d0db02b2579a97bd2f726cd35e601b8d84a3874c148cc8e20a6a3483c7108e2f285e397ca46847d209a04da905c5a30b4214b423e921f2415431640b87332189436e8d0886110ca17942c190db214220e41f2935110d60b341d991c310ce35e406e81591d5a4c1405e87e12bd2191c719806b026e595c8d8926a9af3219486d935110d60f948e1930110cd57ce43085e51c4657cc6d384331af14d464329351262621a29a8d1a126a2219c1f29256a6a30f9492b806f076e4d4414d908d04d20f9488491ed01223e3c9f4886110ca17942c1883922ce47b404890a122d2452a8b3d0151e52091c1d29167225e38bc73691931d9237a423e93a69d93218471386471d91464e4308477232616828f6c3e5221201bc1db9351053642348f682892346091c12483a521063e3a9f4d1bd10c94d468509351102e21acba1916724894d46776935110c9459eba1886b07ca4424037829b059a0edc0998131234644bcb2b916702fe09141215027a04e4232848d0a121224c149f450dba1b621926a4cf29202957a643583b3059a52f4af450db90c6178c2c191bd21b557a607095e89e3b4dc480f8f1ca1070244841510999fe34040ea9108abd35d0c0ac8eac9d7f46840488ebea38b21b4434966b23893c0e781886ca4db024c9364f9782b203747cb95e8a3430f948d04fe990da1ccc7f44f9d8a223e727e2cf2926854c9e99395710d423f1299ed523267a48a26b2d3eb1aca58e2a97d2a910cd598e43483bd027a360484650279aca4942a79c285288253ca742d29b10da21a4742908c9c6b21b49f59060a53721a41db908ca5ab4b5494d53a9817e4ea2767c8431d9e554a8e1c2cd0396470a8bcd34522f14ff616b93fc9fd321b441c8fe8a0c321b441c90609d7b21946a3cfc710c6178c2c193e69a8b35148508d471d0a04da7e3cfc710c140e61e190389f8f3f1c24e8ebd016e04447e94e8587863a1481f4fc797f63f1c9d5806f155217942c18e351072409c0ac873d2cc64bdca978c6f1a924d14b2581bb039a071ca698a6f1d4e2dac8978e5b21f2488c8818abd15c6527c05b953723ae2ef409b92eb287a5ad40a685a3230a583c23b8bd128063d0491c87cb24521f4c4358c4d2b0a5c34b884d498b06409c7e3806f2cc617940ac8d4925ee3e5472e92a89f2b45bc8d280b722c6495409b8f95072e351c0a28d8320123624863912d07cd5c36b869270a4731cf496f87c117021df4743cc5f1d0d44b689683eca04f072c14d8fc700de17942c18839204e495c91c8e5d1a620f7c6a791a51f2e02dc39e8345207640fc72b908c9a9f05748514d499a92353a7ebcfd7042a3f729a1cf851a3e4d0a8b7c8650bc6436a72bce57026d5a56434817f22ad353e6a78136a6c74d8cb4a549990d2526405e916ea4db0754072926ca1b7436c4325289868e4a22a0ac86b078650529b7c87727ba0d4485c5691a90e526a982c3b326093c765e893711e3a5a449b74dd7a90e) (ReplayFast.packedGroup 6 0x21a403795d11dbe418492894a51d9a4594a4c8ebd1a8a39f48958e78a91721a405b8ecd27d6522c843552fabce4d14323952e9f53579c0ac886900de00cc7d4886b0536024c8ab92bf014e061c69f95e7006605644329525295e4e1443054af90ca579c0ac8e2510c2375ca2a4de190d23d045e88bbd252e41ac6f094af2e213ea694b95e710d20a6c0498fa90f96579c8f892df10cd3ea64318fa9268a191c14582b110cd4e16432849d1ed24e14431855320254e1606d9384aaab0d44aaa505190d20edcaf3905128264a6c12392c11abe4052960c8692826579c12391b72581409e434806f076e0a6c81355db817e576aa7dd1e10536529483051538a5a158c8a9530d82b202c49864d2982b204546944ee79dce037491a8a5b29f6467c5fd90a110ca0f9443089ed1b1a074c0ea91a32b5621ac7c791a107ca0a6cab9910921064bcc8db825105113e3e7c791a327fa317c5718aa925de447474d92232a6e072c5dd95d307ca56ac4358f7f18964d145b590fd1d464bac80b8abd067a36947488f372232447ca5596972bf93e3e8658f8f229636947168e3b0a5a58c48c68e230c4a58ba6c6cd8d07ca46848a880a52341454604e82849b1b3b9c8d0815901ba3634077811722a23a4ca81928910d633f48cf88650f961cac73783e523424054794951b1c5e0b7469e94011b4a365442291932be5546e8d09015056644bc8db951b29e5363677380dd23424a2443583e519fa4054794815910ca1f4c1a587e10c8e1cac1978da5108a363482282ad24020f2412882471d2a4f74865929b01ea185405894cb1c4253fc717919299fb53ec5b58ae321422aa47738a5b25de447487e8ea313da3a6c911953725d6218406e9017233e46845fd886507ca33f467f91f124da024c94591752cb62dfcaf0886b1896403ca2f886917763dfc9129045050651041428c5f05660a848a68abd23ae3b641a294a3287a48dc889955b2232584c88f93831a0a54e48e590d72ae23f6a76cc0dd00664a2c43587cb201e1f847498ed92daa3654a0050cba1964682884c3e523420edc884938c9dcf468443283e51dce40540e981d5265645e44354ee7a33e21941f28ee71b4a0b7c166886b2382445c8a58e2b2acd445e1f28ee71b4a0b3443582dd23420b7ca7d91171c3a21a28e0c3e51dce3694166886b05ba468416f91b729f6191430591c107ca3b9c19e8da4a3830a148a691c09dcf091c94d886510c221148d083e524ae53ec794919f1dce33fc68080e50126075474587d1229a3d1416694510fc23b648c9918f232621848078433210200f4784860f2be653a4713518fadaa53a48c74ee7848e4a6c1f294fb1dce44bc8d083e524ae3ca44308865108a520471791930bca3d7423e8de91c0d3d764328f29108a5204717919310c246841f29257233e388c3f0918f1eba3fe2773d5ab1c3a21aa865c091219553a63a08ff89db3189476c94e91dcd3d168d083e524ae53ec12381d51a0233fc745914d01ca1f44049929b108a3ca4822919f10ca3d1432286251db200f4840900f1d853d1669e8f44a5374684434829b00de4a6a703c7e1231d464e43085e52326129c7034f4590c217944358f452daa4f7c21991932bb953ee8d0886507ca53ec0e1829f1d7e218480a8285012639747c78da51b1a361c87f85e507920ab4707815901ba00ec1a68f2ca33f21848cf8864abfb2eec4348b6b16fe2aa4ae095fd246e4e0caad8d0517b23c72ab9cd03076e0f94098938cabbb57744355091a3420f9484850f1a1e255cc89351b9a37251247c453fd87ca51249fe5251a4a2461a6ebc5491bad470e85091c2a94b52946b2886ca0730edc81c5521aa425bba81ad03510c9420e84191a09d7b3af44364e759cea46827e8d5d11fa142ce1e59449216537ee6fd9600aac7558c8d0d1a12bcd386691196651c3140a6814958d2b654a0ea3d8f07a23e55cc88a90f1a1e23c1aabeca6f214255f272dca6f21422aa472d50f1a1e2512494155aba89256aa87fd44921fd35166a2886c9a0b51246825039a07221b2ae8c83910d95b8ea2496e2ad235a444365123a892448aab9d4492ae5378e6f1886ca5bf4b7c4365455a8aa21b2913d22710d95496a92886ca6575124995567da89259f2b1cd63910d9588eb11886ca91352244365045a89241128c3d18710d94e9e9d3886ca1c343844365547aa8e21b2a4bd49710d93e6ea248f9aa8275124a09551ba892546aa52d4a510d9526ea4d886c9e4751247915451a89251429f5d3eb10d94e36a24938ca5e7512497952b7a56e21b26d2d4491e4542dea2490b69ed73dac43651c58e7221b2a29c6c310d94a5e399886ca0a35124828512ba256064aad5d5ab10d943fe43690ff10c653ec1f28ebf03860a7c1a6803b01ba056494b94532a360a34049886b05660ab47c791c50e5618543e58da527ba510c07b50ff90ce43fc43688650aa60f940e1829f2ba242d443088450bd210f43f79483050a0a34a298e5d1e5221ac97a8dcf1b7a1cac74a50ff90da0f940e1829f05ba0b7c8db8284a83721b42c686bf2835436e2f2847d0b41375e2a98dd6a893512486d90ff0c8e2194af3873d28561f84b4096492602372c3e9886b10c6521cac290a1260a0ecc0ac80bd1af2361401993772b2e48a46b38e251c6601aca5e93411b5a04dc71083911ada))) (q (q (ReplayFast.packedGroup 6 0x579ca409399214204c46c8934b10ce218476795ef05625c841c4948f1aa654d276dcfa710c144ce3278e5f1a462182aa9cc5f0eee1df4aa988609af3579c3e987d11af143ee435872b292e1e3c87d5031a46e556cb5b96e2a1f720846fe5293a5262daa9d4d4972752527c43253a9a7522194a4090fb206244cc43050318aa640c29d4d3a91db60ecc87d852b0fc6579ca3c87430e821cfc432947d1d1e56e42f1933d0fa6476ca588159017a359c8508d4d9a9a4f829d4c72b28f351e44324edb90d61f2c76d8864a303525c435872b0f9618548e591811bfa4ea483551db8fc6547443585532bce548c8ed87d31af2056405e80371f7e04bc85750fb90ca154c6cb8d8f21f54efe1db93beae872b8c6e05211816e484295fc86b21424afcab19743260a466416383b310ca59f443590a1257e0ecc432974302b202f4a0a8d091a2201ac9a0813729025234a185415a82a21acba190a129da4afc84882c7076621940ac80bd1f223aa492393450c9e191c43391f1238647f443085e5090656dc76791851d763e9c9ef8dd7209a54fa923c86b2122391c923567d879a59f4859948125763e44b8b864710d60b1c8cc974321424c141e683b32ac642ccb3e948125765c5c84895230aba5d54430571790ce0dac907927b03460ac4b8b9342a57742840ac80bd1a1234440358861228204dc95d85e510ce52346a08d332c86461432387e123e6096498e8f29055a429c930830f0622403c9ee916320fd50c6a1891e323093aa6a768d3d0b02193c92352bf90ca527ca0ac86b21425d0c0ac80bd10d2525c03783c3266e505409b8d41257d3e46ba1886b0fa648a46bc8f90a66f5d0c99b886aa507317c9414dc195523704754569dabce1f4c3e5969caa73521c2a480f4a92f218443285e5292e21a443295390c9e1934af391370f965b9c8db8863214239d478b8d810c8e219c395908d1a7a3c947188f7f15c6396c5548a6f13da384c91195371c3247c45c0886117f60edc0ac806f18962ef4a94847d1e1554a68c2952907260e24897966b1ab22daca2f905b290e152469493d7017e48dc83591b90f2a317c7ec8d4306d60c4aa94d52902725984915508da36e218caf395390c8e219c8f88869292e21846c090a1076e0a6c037908d204e056443292f729020e2489785e525d2525caf390a110d2056403783b70536565484652e9a30a3ce424192e8aa73525c43491b710c6428473a8f17076e579c14d806f211a409c0ac96e7226e1f2c432953910c21caca8395232a3a52a443391f122a64bdca40912f0bca38bc72f964d2b2a46128a9d3a310c6428471891531a523b2c05f8ff720d61d948c084771ba21674a4085bd2a5154e689b87cb290e548a6c0c861292e21a48db8863214239d478b83b72bce0a6c037908d02b245a489b87cb1b0254e48289165290204ccb238f3b2bce356c6ae8f23048e405279dd12f1fda00cc79d80ef098a130c0f386689b03127443251b7a26e21943e58edaadcf44dca4b886910ca541c433872b0f96579c6db96952dce218ab4ad0a123e244bc9225137a142525c89b83e110d221ac1d895632bce0a6c8b49305248a01bc0ac80bd2d2a520495f8137236e38846c08033014e550c6b98d5710c64f7443b8fed1b3944de435949710d2579c89b8867214245a4b4a96b8a26f21ac4308865226e525c43483b12bce4284982924500de056481380bd2d2a3fb4a4092bf026e44bc6a0803322b240d479d91a8a92f525c43588692bce2194a9293e7292e21ac43495e722ae061c03792bf10ca54941e180bd02b2218c85081371a8245649f5915527d6579c434806f292e21ac95f8159017a0f0c43190a1026e35044329157030e549443085e5256e458c9188ebd2a8e219a8aac86110ca179495b916301e54f9e43285e327cd4fae432849d10c1525e43292972bce21a4037829b292e4fac830549790d22194af3829b252e0564a4b803b22aa36646cb864d0c16588cab4969110c6459494b95e7294e42e40f39638a2ab21943e5929722aa3c0caf39497007621a414d815900de099c13188611c4638ac6ca886910ca1f2c94b91551e06579c7d4806f094e4b8c43191591fa602c4710942d1f4a41827e9cfd310d9388e7118e5f1c5a3c7c7e48fb3268a196ca97953910ce39748db8281033a466ca168d1f20ca218c7ce948b03c253f2a4bc8650f964a5c8aa94970c9a3c0caf3886910c22dac14d8fd120c23fa455494a528b2514c785545995c6579c43489ed28b2447487e8ea30c8e219c75e886110ca17945c0864d17f62ef45e88f4104ce54bca06962125f639749d395af22de469423e84bb10c629bc52d8ea720965754911963d21565cdcae08e86a92f2dac4328bfb2bce1f2c94b915515c605645de949729364384b4894a91e3e218c5378e5b2afa296c75390a1246a3a8c55492232a6e4bac81c8dd71a52312c05f8d0b0c1627b4aea95c12d6a4d5c6f04d0b90ca4a5ca5490e110c65a44af390391a5202c4a4d949727461f2c8aa8e5f1e063ea47158e211a16342443488652bce0a6cae88fe924a2371c6e48d591ab621847b585e50976413ca5c8fc4a073428443287cb293621a4af3929722aa0564037903910d2579c14d8e2f293140e672f8f032ba240e4aca90db10c152668708863292e4e8c432929729525a447d495e702b2) (ReplayFast.packedGroup 6 0x3ae481850fb8e22525ab0ccabd292e44cc39f864d2a3a2b8c5fd87910f261e5462587df2746541c5c096e51efe4ea443191f12332317c85095e722d22eec06c813102b253b45e886091b2e3664554957d1cb658643889496ac3358643e595e72752218c0ac90fb1caa01ac85080b12bce5bcc7bc8fa51f6e37746dd81bb2c7e4f948ac8e711c4943ee87d93a910c64284a4b90290b6a16f40a8922b029a3f2c7188e252c7e4602b0ccad12c3254dc880966f1c26475ca1e96b71e6e4464783947b270647d49fb930f16d655a49084e1394de27b470956f3a92e48ac0a68e312de6472a8f8d5e72752218c8508159292e44cc326873f1c5e47c49ce8e21225e4c1403390cb10d643ec8148f392a3a5b943ef95db0ece1d9477885b50b7a3f2c8c055db90d61f2ca4b95e71bfa576c7dc5133a266363c6ca8d3d1d06218269ec8612266363c69e94971a9a21aca0d8ae32752218c91a90a1155215247538a5b14de27b4aea95c11cb6488ca9b94871b52579cb408b811efe312c5fd91191c5645a40589199177634a462f96b72c5a3c1c5b5947b2706584c6fd963f1b8138ae2f2913308fa363c69e94870a923534435968110ce579c9d4886323e242840ac9497283618543e5872b1c5638847c28bbb22f6510ca1d93bf2bce4ea443183b710ce38ac90795812552461484d96089f0b3534435968110ce44cc715920f2bce4ea443191f11c42525ca0d8c4b1b522fec88c8ae3246a428455485491d4e296c53789ed2baa570472d92232a6e3864a43815917023dfcb5b82b12b0206747c283e107ba59149d4886321423534435968110ce44cc715920f2bce47c4710819d05623e147eb85e508fa129c91a949728362b8c5c08f7f18962aa480f86bb229e5b8c8998d8f1a7a525c86688431a9a21acb4088671c56483c710819d2752218c1588f85283618543958c5f2aa65a0c1b583cd24be0b646a1900f2c1a0c4c0ee904b0de61e547008dfd1f161b547299588adc75b8c6fd9475157a3462b22d64527064c94878911528f6317c1e6914124f64b6492f96552a32078c0f092f8acab59541188e891cf5426e1c9909aa2f71b64368914eac8b2f449fb91f516d65914908917aac5b5adc91b84a72752218ca4b919918be3c1ca3d938327ee584c42190cd2ab658b4a014da9a752218c850923515c62aa45378da91a46152452d8ea72b8227b4aea4da9957a44cc6c78d95275242845548e5b1a7a2b8c6d4953724463a9c2a48df69b5344cc5718d8f1a7a353443596811702219c9d4957d2bce36a4b3795eb22262dac9cc94972bce4ea4431815910d61cac2a4948724224c44a908e4717a14e669cc9604a22735344359681170257aca4b8ae3275255f46d4966f10c648d48508aa914de48dc88994d71ace36bca3a8d19274a152452d89ed2ba9348e9d48863246a44cc5718d8f1b2a42845548a6f1a46570469e8fa713de4b9a691cd8f14de384c69189eea8374e24a0d53a5a266363c69e8d951f4e21826a6cd4d2266525ca4f8ae32752218c8508abd1552396caf393a50a925a4c7538b6b24465994a9b92eb204642845548ea723ae525caf3943d27ae5cf49228bbb1c8e2f449815023a046391c5e85023a0463d045dd96b51e6d4e969d48863246a35348998ae31b1e34f455e8d9521422aa45378fa713de384c8eb93a525ce41da9d2d49727324e947238bd0a5cf575452d92e71ed14e969d4886321422aa4a4b949f15c6396c53789ef1c2659949119537274a579c8118f4117763cdca1496b52c0a2daa811d30320462eec6db96949a9b44cca4b949f15c64ea443190a10766363c69e8abd1552396c53795e71a9a024c9cc95af10c227b40ac85492d26170423e8e1314b62dac8c28bfb2446475c91a80bd1bae575489e95372a7a4dd4a6390172c1238ac9bb90b7225e05e493f5017a752218c91a8b6b292e527c85095e710ce2dfca839017246e3134b5f95012d6135368999497293e42841d98d8f1a7a3654af38d4d02b202f4430847d1f4e17946eb91852ac62eec037829b026e52340a6818728dd558eaf393a910c642840ac8dd7292e527c1d980bd08fa17948c2913d26ea521c5718aa91d4e2af48eb956317f63e6c1f095d31c56579c8f89377214205646eb84a72ac602f41d99497056242dc098912f241e4d44b90819d285e0a54a46948f0d765454a9c55d3a752218c85095e7259a2dac5548e5b1d4e5994911953725d602f40ac9497293e219c5bf95d30fc2191ca839017189a4afc993911918be4a0c8189383287a47d4b659219212a2f427cdd497293e2b8c9d48e5b10c642845548ea7244654dcaf392cd16d62af48eb923514b62fec53789ed2baa54f4b5a8f9b10ce2dfca839017246e3134aad96b0ac13579c850913d22b25234a9c809b026d5406aad950117765824037829b2e86344c0c396f69af34ea443195e71bae35e4a9150b79c564ddc85083b328da42dca469631232e5b4ab58d1192c264e0c9414f9babce4ea44319497293e38ac8f88f9b02625ac27cdce2b1f354a0e9d48863189a4afc94152298fa61f2c9148fc12b2d35368998d8f1a7a36542a48df69acf5afc8895133a92e527c9d48e5f2266548c3e888632142579c3e5886b1af20ecc05e969d00661f4c982959726ee48a46b381591a9a44bc6ac8d5b29020ecc72f8edb1cbe)) (q (ReplayFast.packedGroup 5 0x4e9c95454e39f2e2194a4f94e310ce3b7c43085e5093a3dac82d84c3098a12eca5c847d1eb6397aa71d49f1ed2489c4318f9710ca219c43094e30bca127423e8f6b097652e2a71cf9710ca3b7cae8949710ce21842f2849d1ed6416c25d94e31cbe3e5c71791c524364c34a4491d0a93f2194a4f8f97244e218c7b48865275203744359289014a028499b92991e1d4bfe4328edf2ba24bfc7d84f699ed2218281fc3c3207e45244354f6990ca3b7c24e8f689f2f3e5c4305497a266525a9d4d133275153ee89994fa9f8f44cc7e3886c9c6b44cc71a55d1a266574282ad13320a9378e8998de2a93f44cca4f52ffa2661cf44365227a266489aa44d1332911486e899921aa74f44cc9d35149a26645227d8d1331f613dae8998f6aa38b44cc8e24edfa2663b7a7cbcf9722664bfc8f04f97893a21928acd1591f2d474606e91e110d201bc01d91d122fa585a899c86522665a9c43192571dce219a92bc3e524ae4682b53d6a710ce3b9c432855310ce4ed443056a7a3420f9492b530da61a5a9aa4bd497252e4e2483053a9a93e525a899d497293e44cc326873f1c5e4ea443190a12bce365c43387e12a0e1f0443587d12d3a0ecc019888b017a4c1489793411fda4ddc9144d97a92e44cc32686090e7e365c6cc93a910c64284554957d1cb6579c0ac91f11a0633fc0989169233203640588bbb18be46ac9d4886323e2466462f90a12bce45a45dd80d9026233fc6818159292e44cca768bd10c9a1cfc6cb8d991552396ca83951d2dca2e043ef961926ee51b4a5994bd157a0304ab48d7922fe50347539231259a2b8c91191d71c3238dc5b58bfb2a6e4c0ca2f922523ea448c9b88bd92ab648dca1e8ad1203a16fc7e596f2ac3344cc32687cb2752218c8f890a12bce02c40988159292e182439f8d971b3258646fe8fa5268243ecabf8f7f03324564a9c974a9eff4ea443190a12bce47c48b48159016204c4899873f292e58646fe8fa529da19345718e5b15524d041588bd11776466462f8f7f2a0e312c55e8bfb21f6384c91195371c32475c5c0935b22661934a8e87790eea186c6ff949729da4ea443190a12bce45a40ac80b102623e9409f93071caa4d043ef96e52a0e1f2c06c86092afe427cb798ef11e72374c12b825d07960f24136826f0e0a456494f80f51e9638e484295551b754d6e9ad86c917ce4c0c88c8f0728f64e0c8fa96b7239e50f4a2f93ab252546ae4358c4d07664ddca5994bd157a0304ab491ab1af245fca068ea7245248c496693752446475c3e0819916d64e8c3f087df22062e04b1093332afe19c48d4924d01f23982999d4970e1e1c2c9998bfb20de) (q (ReplayFast.packedGroup 2 0xd9c06e81cb1dbe57446988d932552527ca7188651b2621842f28de322665152954d2a90132027485184c3098a12ec7e38dc71b4e412ca1a91831d093f1e7cb949710d23f1c037829b1dbe57448a4903f29f638d48e890ad23ba3b3478b915920e20884a254d939f2e364c6c78865292e4bfc43488610396) (ReplayFast.packedGroup 1 0xa4f922710c5527e432949f1dbe574482a8f9710ca527ca4b8f6929c64bfc43490a500de0a6c430849d0bca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088004002000008000002000000000000000088400000460200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088004002000008000002000000000000000088400000460200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088004002000008000002000000000000000088400000460200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 54, 58, 82, 87, 91, 157, 183, 205, 218, 231, 235, 250] 0x400088004002000008000002000000000000000088400000460200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
