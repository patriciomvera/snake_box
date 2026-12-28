import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63b47586b)) (.fork (leaf 0x19a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd65a5348)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x108e0a264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e2744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee5d53a8)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11b806)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1398c2)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a224446889) (leaf 0x144858))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfcdf23e2)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc758730c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13065927a)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10de14266)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x6704e)) (.fork (leaf 0x1422744a88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12d82a)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xc05792f0)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x128649276)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x13e2644b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe75c738c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c728e3)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x10616f) (leaf 0x118e2a26c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19226444809) (leaf 0x136e6627e)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2444788b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12581a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd219c32863)) (.fork (leaf 0x10f1a5) (leaf 0x152874))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ae0e41a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x85)) (.fork (leaf 0x17627c4d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf25dd256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbc5712e0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x124e42274)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x128820)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3946a8c5)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x115623444)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf825e)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xcb58f240)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x133e604be)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3ac738af)) (.fork (leaf 0x11018f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110619430)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12e8ac)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xc3d802fe)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x108177) (leaf 0x12c651278)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xeadce252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb355f2bc)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x138840)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x105603262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0xd2d9e33a)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140850)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd85a9248)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x109e0c416)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10ea1b)) (.fork (leaf 0x1762744d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf05d9256)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb956b236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x122e3e272)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x340580a012223846010) (leaf 0x148689510))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe3dc024e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762b45588b) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x114621440)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c868))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf625e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x120890)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x132e5e27c)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdedb624c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x134838)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf85e925a)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x11e88c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x12a64d276)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1298a2)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x11ae2e26e)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1941a825)) (.fork (leaf 0x1422744c821) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0xd159b244)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19623445883) (leaf 0x137e6827e)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb035e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10ce12266)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5602c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf45e1258)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x11d80a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x126645274)) (leaf 0x1141df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe65c5388)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c668cb)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11762726c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1308b0)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xcd593242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x13224444809) (leaf 0x134e624c2)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x16224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba372)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722c454889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11161b434)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4d897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x11f88e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13d84a)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422644a889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb5563234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11ee36270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xba15426845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x106e06262)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd4da2246)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13a66d4d8)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x124898)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbe16c2784b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10960b414)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12b826)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x121e3c272)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a228448889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe35bf24e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4781f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12f8ae)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xc8589310)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da394668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10e615266)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x79072)) (.fork (leaf 0x1422744681d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf75e725a)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xc157b2f4)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x12964b276)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe7dc838e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc758e3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1378be)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda19416825)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1035ff260)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xa21342280d) (leaf 0x122894)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13766727e)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 7 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdb5af24a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2a4538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1338b6)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x87)) (.fork (leaf 0x1422744d895) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12c8a8)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbd5732e4)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x125643484)) (leaf 0x3bc3f8700df1b43384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe5dc4250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c678c7)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1368bc)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1005f93f0)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121812)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 33 4 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3ac678af)) (.fork (leaf 0x12223c46889) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b9370)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722a452889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a432)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12620c09803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfb5ef25c)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xc4d82302)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x12d653278)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722644b889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12a824)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb4561234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x11de34270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xea1cc1a833)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x105e04406)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xda1742680d) (leaf 0x123896)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x139e6c280)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10e18d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd95ab248)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2b452825) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10a60d418)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf15db256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba56d236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13a844)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c124e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x114e22442)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f725e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xca58d240)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13365f4bc)) (leaf 0x1de39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23bc738af)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdf5b736c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a453889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf95eb25a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xc357f23c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x105177) (leaf 0x13c8c8)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe9dcc252)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11be3026e)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x131832)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd1d9c336)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x13866927e)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10d613266)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x5b036)) (.fork (leaf 0x13a26c4681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf55e3258)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xbf57723a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13b846)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe6dc638a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c6a8d3)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x117e2826c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x114a27)) (.fork (leaf 0x14224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12789e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22e454889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x111e1c436)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f88f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfc5f13e0)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc6d8623e)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12f65727a)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11fe38270)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10760740c)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd5da4246)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da)) (leaf 0x1da3ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x124818)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x10960b264)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeedd63aa)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb7d68236)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12163b272)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023c4748d1)) (.fork (leaf 0x16228448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x113e2026a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12f82e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc7d8830e)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x130e5a27a)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10de14426)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12d8aa)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc0d7a2f2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x128e4a276)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1141f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe7dc8250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x10716f) (leaf 0x13783e)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f899) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe3fa)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x122814)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x136e664ca)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12589a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1cc32863)) (.fork (leaf 0x1131a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x133836)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c828)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xbcd722e2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x125643274)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1288a0)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c678c7)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13683c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xea1541a815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xffdf83ee)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xcbd9031e)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13466127c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x11318f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b924c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622a452889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x11620c05803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfadee25c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x12ce52278)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11a804)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1388c0)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844e821) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x105e04262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x1408d0)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd8daa248)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba16c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10a60d264)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf0dda256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb9d6c236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x12363f272)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a62cc49883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe3dc037e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2bd))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfedf63ea)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc9d8c240)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de33c5788f)) (.fork (leaf 0x15229c52889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf8dea25a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xc2d7e23c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13c848)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe95cb252)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11b62f26e)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde19c17827)) (.fork (leaf 0x1822844e891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x103e003fe)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0xd1d9c244)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x137e684ce)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x10ce12422)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x5702e)) (.fork (leaf 0x1ba2744d88d) (leaf 0x159eac556))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf4de2258)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11d88a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x126e46274)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe6dc6250)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63ac6d8cb)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11762744c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4e891) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x101dfc260)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13f84e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1a224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12781e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1d22c454889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x111e1c268)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x160eba572))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfbdf03de)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xc658523e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x13d8ca)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722844c889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11f637270)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xda19426845)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd55a3246)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e280)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15a2744680d) (leaf 0x141852))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd7da8248)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x109e0c264)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762744d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12b8a6)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x12263d272)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a22c448889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe35bf37c)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x120810)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 14 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12681c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2844e81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf7de825a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x11e80c)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x129e4c276)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x129822)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x10a16f) (leaf 0x11a62d26e)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1376674cc)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdbdb024a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239434865)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10c611266)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x4f01e)) (.fork (leaf 0x1422744d88d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xbdd742e6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x125e44274)) (leaf 0x10d1df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x1458da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe65c5250)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x116e2626c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x130830)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121892)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x134e6227c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 5 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de39c678af)) (.fork (leaf 0x14224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d22a452889) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11161b268)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b866))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x11f80e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12de54278)) (leaf 0x1da3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb4d62234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x11e635270)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20230440841)) (.fork (leaf 0x10e1a1) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x106605262)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd45a1246)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x13a66d280)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x10f18d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20238440861)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x5)) (.fork (leaf 0x17627c4d893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf1ddc256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbbd702de)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13a8c4)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c1380)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762bc558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11562326a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xff5f73ec)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xcad8e240)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x133e6027c)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10d18f) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdfdb824c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a453889) (leaf 0x15687c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x110619268)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12e82c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x106a0b) (leaf 0x12be50278)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xea5cd252)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11c63126e)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227448821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1318b2)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xd259d338)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1386694d0)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10d613424)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x5d03a)) (.fork (leaf 0x17a2744d81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf5de4258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xbfd782ee)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13b8c6)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe75c7250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x11862926c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xced96242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13666527e)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023c4778b1)) (.fork (leaf 0x16224446889) (leaf 0x146685508))) (.fork (.fork (leaf 0x109151) (leaf 0xe25bd24e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762bc568ab) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13583a)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x15222414809)) (.fork (leaf 0x14227c4781f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfcdf225c)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758723e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x12fe5827a)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee5d5254)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb6d66234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x139842)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xde19c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1328b4)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd5da4346)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280)) (leaf 0x1f63b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1862222c7750889050e0a1889a88ab15e44a2857a889712b449b84aa833306641724449913215944a28562888f0b7447e82de888b1dec3c188a3048609e211bc2371145110e450822111fe0872110c22111410ee619283b888830a94450443f88e2227221ec8990c4e152c21dc899080a20842b241c3838606f415842178e7e085c3a2443985ee13fc2a384f8886f19ec39f44358e8e255c3a2413f827e226a216c8771139109e3a7842688570a4c13c8429849a093c1584237846e1cb4213c75305c9109644d8583128215f21d4c3a90bb510863878713056508de4518729046e1cb220fc24504820ac2125c24b04920ac220ec227045a0b2a20ccd3f1a9d0e2e1c58b8a882f0e2c5c4441387162e1a205c38b170910261c58b8286630cc454f43f586622a721f7c33115350fb61988a9887d70cc454b4347868e2a421f4c347151d0f9e1a38a8c87cb0d1c54543e3868e2a221aec35d14e50f861ae8a7087bf0d7453743dd86ba29b21edc35d14d50f660058a6287af0db450643d586da282a1e9c36d14110f461b68a06879f0d344f5436186c2276a1e6c36113b10d9e1b389cc86e70d9c4e54343937a0dcc1a189ae87930dcc4d543c5912219aa1dec8910a1d0ede44a842c876b225421543b3912a10a21d7c89108150eb61458278873b14742c0439b8b0e14142b540bb8176225a1c6cb9d0cfe2e7a1c5cb7f00022e021c3c13b11350dc6418889b009a2282013c1fd004e08121b4c8990ad624842b4435f93c6279403ec45f00fa228a1aeca6705ee29a21a3ca85150e0d06294889c866729d44738a7686632a4c1808a948653123444f40b594a6294446f8a26816328ec0588a3c8017002c5268a3b147a03fc005836b06da293405a89fd141a287c005836d069a293405a8a4f146628d45138a1b14160e1c4fd40ff9422237450940b5947a28ec4f988d513e9002e1c580b506da283c1b58a0106d227c41b089e101fe0cc41998341068e0ca40058d4d1a9625c2005c00b12fd0ca6194898c868f0d744cb4341868e2692199c34113690cc619889c481ff0d7c4e940b586da0dac1a6836106ce288c5128a11142628344fe89ff13e627d44f689db139a02d41a18333135a26bc4d4899d01fe266a05ac9bd136e26e405a837087170db41b5834d146e28e45138385143e28344ff838793d6278c46889e4870b289c50888d914250dce1b9899905d6266a1b9c33313390dc6260889686db280c17c8a0486d70d341b489ee869b0dac1b6834d06860ccc4df89c1137226b44d789a9133a03f44cd436d86ce273a1b5c36113b90da61b4836706be27421b4c36113bd0d9e4e3800313910d864ea82f513ad0d7e198834d13850cc61a0833113650d061a3834113450d1e1ae834713290d761ae835f1a9635244b7435f801625f21aec32913150d36198834313610cc61a0833113410d061a3834113250d1e1a3834d1a92351c4b6434d801625ea1a3c32913110d0e1988333133d0cc61a0833113210d061a083431a8e35144b54343801625e21a0c329130d0cce198898f06660d046a18d4112cd0d06005897486670ca44c1433186620ccc6a28d4312d10cce005897686632614194c8931301002e44789728013002448f800a864f002448e800a864b002448d800a8637002448c800a86230024487800a800f002447b800a800b001446080068603001445f800685f3001445e80068007001445d80068003000445c800285ef000445b800285eb000445a800285d70004459800285cb225444888ac8597224c44788aa8567224444a88a88563223c44988a6853321ec005429790f2002a144c847001509b6422800a847f20fc005423d8f36002a11dc68f000d08e63468006846f1a2c00342338d0e001a10bc685000d0856341800684231a04003420f8cb6000a0fcc6550005077e329800283bb194400141d38c96002a0e7c53d000d071e29d8006837714e400341b98a6e001a0dbc533000d06d62988006836714bc00341b18a5a001a0ccc47d000d065e23d8006832b11e4003419388ea001a0c5c473000d057e221800682bb10fc0034151887a001a098c439000d04a621b8006823310d4003411787de000a081c3ed000504061f4800281ff0f9c00140fd87ca000a07dc00707c6001207cc00707c2001207bc00707be0012078c00707ba0012074c00707b6001206dc00707b2001206cc00307ae000206bc00307aa0002069c00307a60002064c00307a20002063c003079e0002062c003079a0002061c3c9001103061db800881670ecc00440ad86d60022052c1bb0009024e0dc8004812306dc002408f83660012046c1b10009022e0cc80008113064c004408782060012042c1010009020e07f8004810303ec002407f81f2001203bc0f7000901b606c800080d7024c002406981220012033c08f00090196046800480c7022c002405f8112001202ec0870009016e042800480b3020c00240578102001202ac06d0001013e0358000809301a4000403f80ca000201dc063000100c602f800480530174002402780b60012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x129e24384a687370e6c44c438183221912090c4af125a12d208fc899023e238c090437d914a0e04486837c88bf117c44f457d8afa226a346c38111490de61bc88a487070e0c45245dd8bba22722ecc5d91139176e2ed889c8baf175c44e45818b02226a2b6c56d1131094e12988a28cbb000432e431b86362122192c32510f90f1e0028692864f0c9c1e3447f85f211fa345c72f11451a2639588a2833700040cd46878e5a228a338c3110f3d186617b80dc84ab0954451425784ae228a12dc25b11450ad618882b484b30964451406f85ea01ba2b5c2eb005505060a0889a820b0c04082436f86360dba09ec13d11350496092889880c3000c030411b823622622b2c1211131048e091889889f30bdc27c421b8436228226ac56b1131134e2b288988447088c45044d18432228205cc0b9112d02de05b889686f70dec45244cf89a2225a265c2f508990f7e26a889687a7132c44b43cb89a6225a1b3c619113d03fe2678896801300241e5409987be026452d80b514a2294c52e84e1147a2904515836714220ca450940998ce20f4c51e8a3b01fe0f4c51d867101320d9c5168a1507a219441af83cd06e619ac1e489a7118a26a207fca27145603fc1b34099942202645094685988215a4621411d823a2262341c0a1013e0ac2340c62308ba12c233ec8990ace06dc33cc5a1084d1236202848c8cef2b5c2c78ad885870b0c15840bd817a225a1cec89b0b0e0e72335c66b13750f4e1e98a44872b0e5468b4673872a3452338c3d3148d0d7e1af89e68ca319444fb464199e620cc67a463f97e208bc5f945eb965217ac59545f198821d5462145d5965217c459545958b2a055c1728551800a0b2a2a6cb6503222d8a2a3c5d5113912e613b88d705010d461a888a08933081424ac8c3040110360c886370c72226c44b8355009a0e1a1f8c0f5113a18dc44d43d984fa240c13b43d5914206fc1528040879f1d443a688b08613068c18482dc870b0d3c085832a86db151c2a682b286d722242064191913e0dac0c8863f11350dae3208896854f0a94153889708de132a1aec49911490d3644d85270af1098e13187551145087e10f88a0868f15642ad82b286670afc19682d886630bac1f840b18aae154415940af913a147c2f285d880170ccc3388331068e0d84541835d07aa0f3c005834d06d60db45318a5114ca28441c280af1426294c24a89e4815f27ac4ff80b1142628445298a5113e627d405784b9112d02c650689fb1416288451980b114910f3e1e78a1b07b202d451743d587b202d41ea8a331496002c53246718aba2ab2199cac1157e19c45578333156119c61b08a7f07d20fd41f0c55d15550d861f0867107a6292c1b083d5146919c653083d3148a28ec51e8a5f14a6238452843d386c228c4517838506cf0d0c50b436186860f3c50e434387a619c4339836106ce19ac1a1467386be27a2338c65113f119ae45086710cd6225c4dc8423136d19c644d89b900a626da335c9b700a226e2003cb71000e2dca32dcbab000a2eb232ccbb9039a2eea155c659112e31dc1558c788cb331dc3c98c78874333a419e8cea872b0e8468983951a210e861d088a48caf34bc1938d3087af34dc0048d3887ab0f3c51083d70ca20dac4fe43cf87aa195c1af83ce8caf19444fd455d9542227c2ae8aa28cab227429386370bb9194e594817b165519464f9843f13e9193e5288a530c9b13bc27482e48c970fe4256464985f20b2a319c3ff0ad915fe28e857e8c5300040e2819f033518963fb87dc8a730a54145853909610c3e664830f1995187640e88108c3712041fc83f08c2f206c40840718e4e228a02dc2f500ae01c4037405780ae016c0b3437f86fe2292309c8970926183e31e84ca8083228420e82cb0082110a301c7a90f560aca2b3c5671131173644b84cf0b9a180626d82e48bff081401382e105b2024c04182ca8bfb0c2418582ca85a30b4c16882b08bdb228410f822311961e4c44b45df8e0e1c2c17245d391461cb44a8872e8b9b225c267818b0995172e39488a28b7313ac2d9c4ed1161168e3f387e30fc21f9417284e50b3f139c458459d99921fa4665459b8ec61d941724597883a08822c6c4270e5d16260b388cf02d515e62bc889a80a3014445044f189e213cc45844a788a612b209dc59f0b3622c2046c89b1142129c1a7813f043204ec046858380fe0b2a2b1c89f0c4e158a1d0cd111a260e8442a88a28af717cc2f688b08ad31d7c3ac82e48ac7227c29f84830c7a117a2b0c39f04a514f63f587f1116114ee3d887af056514e622c88a2843b0874450453795ba2bca29ac67b0a671d244998742817f02fc44b4531913e14fc30c452f8e62228a24ec2b9093914b633d82b28a570c4c45745298a0213e228accfd063633fa287c2bf070514366648ccb0fee1fe417245058c4e227a271c27b121609da26bcc15185113366428311190d129668e84a48983177c44e44bb857e0dea253c8a1069e087223ac4751a4d129623a8d24893f1f8c3f088b0893b0e441c14499870623d41bc447d88fa1342246c627090612ba23ec92709a511ee44c86270a9606de44c8567036e159223cc39706fd11c64388470827f226c1a7813e88ef159c2c4858d11610c36664830d19950e8668883a11a2511d669083251a4511ce486827e88e3149c2ea445f929a)) (q (ReplayFast.packedGroup 6 0x17740dd85808f23064c172478f81da05923c6cb290bf22caa2cdcc410b36310a3c4c0ed05bd06ce2ed81b30a8d1e160eb81d105611e0e60c8c208b272b5c2c98ad88eab2e340d48b8e860f0c1c3aa47818a4e20c41a685e9826216022f1c5e30bd11bfe44e85e50dfd17a62f488b08eeb30943b8cc39189d1dbe15288968edb012c35341af835e066a3b5c28f04f11da6269815d09a91d9e40b881f11611d8e418834c8ec33304669475b854a12e2131c26305951d5e35986a908ea1ad41f084a507ad1d5618288ae8e8f179c172427d84fa241413c473b8bc60f3a39ccb071639066644b846f0e8a085c0cc84ce88a3114426543f787ee0cc2398c89d0a3617942ee41b5839e06d42ee40ff87be24cc07f472f8802136c259472d884e0b94332868a8e57225c26c8465099d1ca61cb837a8e4f0cbc1c24725914619a442f85ca8e471dec202872188ba18b4256471d91460b94213845b0d151c6644e852708de21c42a34707833e0ac229cc29309b214e2381c6210a611c0604d809d05611bfe28f85dc8dfb0fec19846fb8aa6153c15946f9821a0ac237bc5a305ea1bd61ff81208de70ff419846f1857a0aec15846ef81c203d430c46ed81c2041c30c41ff83fe23ec10146eb8326065c26745458a8a14a2374c45909b212c2230c4c11286176a17ac7e50fce0b92161c46105e90b0616082c28dcf06740cd46a7805e0274084856a893b127445246a5914a0e5c0ad837e8d4722941c9815906f51a8616782cd0561046e44c833b01da046c476811c8d3b05140a482ca80f701ec1294699834e0cec0fe4697913200dc0a4856483b307640ed82b0841f07e410787d2889b33342264695994e32fa349cca71971102e64c8c6d08151a466238c5a8d1f307461b466d983a30c2335cbf71819001e0038be08a9b2f2c5f044098812153232dcb2f168519665978b488caf157458c465196062c62322cb03163d0fae1f58af28387070c56744cd956a2b3a1f2c1c315910f3655a8ac8871b0e343538cba871b0f341c686a519350f362668ca8871b0e3420586a318dd0e361c686a118b90e361c6869d18910e361c6869918650e361c68697183d0e361c68695181d0e361c6865b17f10e36003865917c5001e1c683cd07ca001c5ca438d871a2f321e6c645079a1a4c5ad46458c0e1a445a246078b4e1a3c59845a78aba19ac58d455d8aba195c582455d87d6194457a43eb87b6157456f43db83860fac56541c387420f6c55b402b801e00341758047038600aa2cac2af0f2914562c981550b29144e41e8512886720f421944f79116181a218c88b08610fa6444866c87c722242d34365911213da1b1c36506c50d0e1a183e886e70d0c52083730c8a29621d0c34307c61454521439587420e5235bc3a10d6d1ace35986b68dcb331c66c46e3998a3362370ccc719ad1b7e6628cd68dbb328465a46db994232ca36ccc63082d1b5e61e8c548dab30fc62946d3987a314a368cc1518551b3e5f68c028d9b2fbc60246cb87de2f5a1c5cb4f07151b265a8838a8d8b2c9459d46c3964e2cf235ecafb161d1aee57e8b108017002c57543f580162ba21f4ca4107c50d0e1f4834314310fa650a8a2c87af34a41eb43e19a5234b204cc09915a50f2604c8ad0801702640058ad486c30f2455c40998d760f841fa83e901320d8454046bb87922af235cc3c915750f5e69583d688eb347c23a43959a1e0e5235bcd0d072919ce68586728d6b342433943a199ce0e82359cce50741113e671844e8d533384227444d99be1132353cca5099b1a9464b441798ea105a209cc7308250aae63884cd055631fa266c4cd19191a9635186a518d60aac63d46a5899a3222351cc590d43311434ecc2f0d33306c34bcc0b0d2b2fd432dcbdf0cb30e345e443ef97360fba1f6cb9907d90f9e5cb83e68a9b2e4c1f2438d800e153432c8b91071a2e8232cc65b175d153632c8bbc87172d841c543dd96be0f721e8cb5d07a110265ac83cc800f1a4c204800716ae15345b34007800e2dd2349cb410d232cb4347cb170cd72c0432bcaf10ca32b6c2aecac707d70f6c55943e394ae0dca1edc6450aba0fac1f18a7914aa0f6a2aec55d1549191651f8515942a28a21afc9a906bd10664d3835e87af10641eb86571a690f5e1eb8d3c8833106428a86571a6514561eb8d3a8743145467d83a119e1145628a8d04889f113c67c83a119dd113e28a8d02889b113467b83a119d9113628a8d00882f105c1558c82882f1334648441388260aac6404413899a323a205c40b055631f2205c4cd19150fbe1f7840b071a2ea2205c65b176d0fbe32c8bc487db0fb41f7838d174d0fbe32d8bb487db19645e143e787ce0fb41c68ba487db196c5d943e78cb22f021f2c3e507ce0e345d143e78cb62ec21f2c659177d0e2e1c583e50a9a2dba1f2c00716f90f7620b83dd0a9a2db21eec00716f50f4620983d10a9a2daa1e8c00716f10f3620583cd0a9a2da21e6c00716ed0f261e483ef013229f41f343c98aba2aa21b9c37307da0f941ee8a7a86e71574553435f87a219441af83cd06e60f2433542af8f26225c15788a088831a74350844104ed0bd617a844f089915fe44d85870afd037617b82bd01c60372319c8990b1618ca287c8a50722143a30dc2eb0c3514a617b85288b471f843f185b90b450c4618887610f3d) (q (ReplayFast.packedGroup 6 0x4c6098856c90ab0a44457483b85160a0236ec89b0c860d32259c45909b212ca36dcb2902ea2caa12cc8a304b2234c12d46c38d862c4c5904195895e0654256445f88be0f0c45246d98db21b7220bc4170db90f9e20b86da87a30f441f343c987922b923aac09915cd1b7642a86dc87df215465843ed87da1d541f78bd88eff0fb45ea462f87da2f4a1acc83106b2226a0c2c1850c5e22621a8c44306a1086645087db0fae20ec33f82188cbb0054470424183a209043bf40d781ae197203dc8a3073e01ea20cc89f0c7a1062428c0e910a120e60c088388ddf041c377482987462182240c69f09010b3606c8828812b011404a41bd859a06f22a0c41b0a8121d618b8874909f213c45141438286226a136c26d11390f160d483c4899b1ae426648ef8d5a1aac15948eb914a0b441bd48e7809613420b1c16301da2262209cc6108252386350823a91bf23040d748dd880a101c0fe48d98e22229246ac89907f21d5a281c50309f1120620d848091a308cc172465d81921c3c33d865c919f08a410248c9808e02fa462c6750f020b92461c8290565230616282c705610cc61f9833085070a94141482981a6031c2d58828817b225c05e88c9017d22fe36c86da812b0254084802e916f0f6c1f585370f6e2b0a211c8b70be2228a029c0530846226a433cc4b0557219c62f82aa819b03342708896917b101c10048bb8962248425947f18b161fc233ccad715b2166433c48b98b6e16d415948b79882099c621406794a629440668847112d017e02f80668d2318e444b465d8c06198c32e440b8d22102a033c06702cd22d62ed893f0bb116b62d6846d08a1024604882ca91670594031816a915b227458985eb163a2cca420c899080a2102455ccd30d5122a644d85870a361602453c89d103e06cc0cc447188e222721f8c3f1081909265948b2b0baa17ec45841bd849206740de823a912b2ce45898b1c91270bd43ed447d88fa225a448c3f90661186e234878d05c915062a0861a911f0384093452b9992332c187852a90eb0c5416587f710e922366278cd318c23304209888b90aa32ba43cc899021a21e2444c8f904ad220e22c82e4892b0cb40e0841d092a17fa43ec6390a8d04fe3ee89410fad023644d808d1142226c021834f043a00c409f487b8c461174256487991320cd443c4351843a08841a8867f0fa521e601c811c90ef03940b2487580060b92437c67b0cb90236026808c906b039416c4189831205920abc07904ad016605d8059016d055656b8ad902aa055c165460189b218023f6c1a7065a07f23dac0a505951d5e44c850b103a134a25dc8a5072212ea029c05311411a960d182d6870722941c182d30d4a0b421c1c8a5072e1a341c1815904951a9612586a4883f107c3b5468986520d9a297c8a30a5e1a22320c6410fd91066241836686c31ed4562889b11322ac43db8361159a2b821c6c6410ead0d7e41a841906be1d543da838c8db320d436c440b883220d4205444d8c821132155c83505551ae63da86b888131d5420443e78eaa0f9a303c7b506be181c5a443ed8eaa0fb2365c7550d950f263da83c890db1ed41b041c386be1ed40e140998f6a0262003c35f0f6a1d5400346578f6a0d7c32b45a78f6a0d7c2d343e586be1ed41f2486986be1ed43038b4287d71ed41af83ea87b71ed41af83da87431ed41af83a0816b1ed41af80b48abb1ed41af855d163d1af600586bc8d77002c35d46b38c821aca1cac64107291ade32086b6889f190422746a98c821aa236ec4190db91b6e20c86da882720d42094417906a319420b48678832327242ac419193d155e24384890565120624085570df9214e40988191161214644b80f1082a1732426c8990c660ffc2c5884c841f16d42db889b0c6e149c10782b30df6040c1a642b584520ad4457484f8d12253c343456d913215b4426c93d0acd050e09e88ef0285212e5948179165507160e281cb056121262338742908f294c2708a50908b1d4c0c58744908722641fc88418c5a134a41fc35f0f6a0f6c29b83eb0cee2b12114c229045622ba41ec41d0356088a41cc0ed00720cec0934833914218fc5ff43438c7e2fea136c6390b6e0d0a11fc23f04da1f6a1fac3c3114a221444f400b8f6a0fd441c8ac3106e20cc00548398792002a41bc7b7155d106664987b319290d7e41b835f080e106241bc899083200f41af483598d20a74633483386c20262396c72d114520be1a4832a8bbf177c221482b8cee2ac2119c2330fb51d8e3b1889a90530acc29d85250871208e44c82b306da13fc3b4402f805e15aa40fc4cf02520f4a40bc4dd09be22c2231c89709b2118c1ef452f925a14ba401c89709b2118c267479d90361e723fdc899080a20841b681b68eff068411dc1ad0335085611d82150e850a7614e877f11451fce019856a88ab115444d423384661f4a3f8c58705c91fb666186e50eae1f8e6698cd5061a32dc65e47cd8cbe19720a9cad702a62b62234cb290bea2caa1b9c677158a0f321a1c4690a8d02d61a180b506e51f2e5fd87c7979e2f922cccad70b322b623dbcad7029a2b623daca7701de29d20e3c89b0a3a1f6c0e385808f4732ac65e479f8bf20b923cec821067a1e2444c47818f02226a2f4c89b069a149c2f4479b95fe2c1a3cac89b113a146c2c081bb09811e4e44d889d0a36) (ReplayFast.packedGroup 6 0x22f62db89068ad722642a1881d09aa21343d082e50cea274224ac39305b203ac24a841d117a12b2203c51d0ff2255a106c89909a623742038269040215ac10688a086d322642a1881d109a0da24e8c2e505ea234c4e887dc86d31e842e98427036322643f3850712ae06c41b449d39132162c1ff856693a310b41d1868c939f1fdc1e349b7936e0d424e6c1970bad26fe56189bf113505460a884b085430a84143827a8f972f744508bc70c7e1f2a4e5c773095904ae01987f302561592483c46d120d27260f5811e938f06141b349bf87ca26fa4e2c42708b2174a4cfc4830916267a4e1c29d0ee609ea392c45d0e49270639e88f48f27221444f479182b2038232ac7930caa08cc3c88546937f14dc415838a86872f744508bd117ca0d0a4dec99b11a6220a4ddc6630b9526e6594898b165524ce3008851082a0f7e49983de86630d1c19882b281c3038430c49b785f21072394c8a504861ca24dac2f905c926ce2138732936319fc4c34985930a0a024d3c129095526363f787f51161261e4d382b2922f245c44f497b88de21c439f46b58d6a12924b7c3a310be0b624a8c67b11e9245e4428916916f261c4bd483f931a25421c5c98712de22da123c247131a0e2a320c98d0c811d564c3896f107d0e364c6838c86bf261c4b782470eaa0d7a335c2470cd5181e4b789870c0d1b4612386d089af091c26b41c392de070a003c96f130e001a32bc96f130e195a2d3c96f130e169a1f2c96f07c921a64b7898710d10fae4b7898707d50f6e4b783da816b25bc05a4537930e14da2aec98712de157235ec9870d79002e4c3800b15f62c4223ac98d08e912964c684a4935f091c60849ad930e2be24d5c98715ed051e1238c12824705f40a381228e4b1dec39242e381da0e4c17149998c461a044cc81209353203c1b349a78a7614943e949a588020fec172853b0465245e48b889c93470bdc2144917914a0c7418c80ed0726263c171891711420c7418c832106460c7c1ac8385105e226c29387a112ad26862418601096d267e44b82a504ed236e13c88db050126763f783ce933714743f38956919f215446747478bca1d1a4ccc97f053a07f24cbc0e30c31265643888f4932700cc050802a932300cc022498f81da0e4c16c44118d0609da1fbc98712de2bfc5898606814b2cd457f8650812310441fb40878cb20f42034c0a5010e0b2a014c069005202424c6cd1910e6346a123cc07048e301c38a8c08848f228c1238c088d77261c57c86ba912b2c8c44a49238962248c25a476f8652120c3b784e2931705e40ba82ca9313228c332896a930f2bb42dd8aee92cf22941c8824306f516ee44f85bb113912ee45283c1048612ea1bcc8a512ce0de2474c2e111d20b724bbc29312ed261610582049307222c6604981834e0cca37cc10f0df1196e32d840892fb069c4be497f880e00f444c497d87220b824bdc96f0cee22640aa8067116d05ae1c9816a8f130afc1c9878892f30a9404b827a92ef0a9404b827e92eb094413b436f86de22ba4b9c8a1069e0754268497192de225c51d884707b50e861d0896f94220ca45094239842208e409f496d8c5e2fa24b5c8a30ef611740384789865e1e224b4c69b0d3e0aca4b3c91306fd16c62d785b10565256e20e816f04510e861d080b5108e28f2358c95b10211abe35786b1095913e62ac84f892af1f644ab87da92cb0444089842892c3043c08684288e332274321871890ab0a1c42a495f87a22ccc5a349038a4e1f7a1eec0e305b10196129806504b50f463aa83d087171d543618b2307162cdc3658b4b0d9e0f7426b862f0da62fa445f8bff0dbe304c481838c88131d5420449598eaa0f72364c7550d9125563aa838a800f1d54003495385820cb41954951996e0fbc66086410dca32ac1c68ca30b3a334a022c0a1008a15aa4a7c89f10fe205a4a6c77b080a12b2419cbeb10652526075830b05bd1e6e59b88950bd61e6a4a2c39f02c91e5644e8795126a1e4a1c7cad70b422b62193c38f064d24ee3e989610fa91c0e2d4889f0c6e24ec38149418c86149c2f0491b9992332c3fc891a927f03c407c872c8bf70c942fd889c9107220c451493d87f20aca49bc00505c924c6213886108ce10d2497c16b02ce061403e84ac8107020c170446b88d60f4a441c883046d24b620d86dc91a7228c3a788d292570bd433a87dc9197228411188cb043d24a64508355009a1342492c52509f1125619980eb09292486442889e896712cc49086e88623139c188491f89da1004255491d89ca13ac286475596aa06145a940998eaa02644798acc8133026457248f395ae2b6456288f31585246e664887519950d661ac88a08dfb122437e476b84861daa48cc637113d24460af82e4811305940448166921f11bc453490b88de207a310c8990c421d5a125c8a504961ca2247c48f09220aca484c8a1009a0a94268414b8296051c457490788a6132a39fc73f12ba1d02013c28b034e009a481cc2519a630e466088ff989e104c44548fd9562133444c8ae115c61edc56183cc91f30a943c284e2907706fc41d48f78c72120c267413191320ffc098458790621fc42a1858489ab22642c3850709a9014e3c582af04f501460298051112d23d629388310fa518d644b863509ba0f7a470c371070d234e333852e90c3109c17286750e91)))) (q (q (ReplayFast.packedGroup 6 0xd644e48a091139081644e8899039a081410589e30caa04bc09983590a4e255c3f483c304f60a0402a833b139a282c08f4a0d91320cec1a2835702660d6407683930cc2048c16b876106262274293895688e711cc13d4a0b80662302504c637132a281c33549c983d22722503c2af054a27fa4f1c887113d19ce14a84731385195645086730526226401c833b03f5083e44d8555113a21c431b8781041e1952339c89f13c619ca502cb33010d09fe121827e8b3f332466587f51996143448e87ef0b3d1f063e087bf0a5d280e6838c5713f230846278413082e20fc1558c4b185a30d24c2c1bf130927a621382f513d20b92499c89701e224ca1d6c2430759197e32f868a8c0f181c1e849e3913e22641ac85330a99247e2d489e28a9b226c2aa889d0c6e1e043b188f50a4e21c448f854d0b6a22e423384590aae03f42eb860b032e12d20e7c89d10e2147c4ab81cf0bb116ae44e85250b561762500c39311820dea323c4330c8d27ae44e887108020fec4fb89870a4a16ac33a873d13d527fe44b846f10e2200c267881f05ea255c3ee89fd8a3e27ee33a8600930b090c145898493f330b461c41c7838e0d423f0c46508fd17363f0849f079e1ddc2e943df912e18041ef85cc8f1f0e4c3c745038dbe140a4fbc96906b60aca4fac7530d1527ce29b864491c730d462788e293e3090c41d49ef883615e24f6c073118127ae3a385d891eb21c433d87af11e927a633a8667078d1dd60a387750825279e47e89aa93cb1ddc340427f851609fa3f9c1c50fe5239652980d114a10b8617088e505b5052616388c10f0a1a9a030c14900c1278e31189e1928e0d9a48fc89d1136155431b85270ca9178e3a3891f0bc527462f58b148c933324665850d062e0c54324491387de3302295c52b031a01621dbc051076d10e62d5843885bb0b7448982d6916f289c55889d10a6e001445b4629918218a24efcbc711422f7431f836882a305442564875837e22823fcc7f910e9277644d8ac50f6e169a4edcab11132226c56287b7138127665f28208826f2b1409b8ac293af0c04165417582ea04124eacb4b12b119861dd82910cc105ae076816a83fb2b844d541fb83f607f24e8ca271562226429b838b0b26193a28ac51515b1273619d82e284132fec4d741fb841207ea4e0c3cd0a6d26f60ac815b056126a60ad878492a3251c408481b90361e844a3881088ef11dc66548e38826312c4a8488d8dbe30e4446416982ce238c0b4426b97d22ffc0a3412b8a6e2c22067c0cf115d009644c88c10212226419d82c711820714095802504d607f24a8c2ab107d246629b8650922f056c4604673910a2292252c6730949241e5e88be491bb2fec4d78c2091a30d0c4d748cf8bd21532463c9b9000a186a052cb0901492236446838c90bb001432746558caa226a052cb13115a2c740524835986a219a3fecb4707a11f3629b8b091639080601b822d04011f1651388971476211c32b4203837e215411482028ec306fc467466b8cfe0882330c183064d18ce1e885ff8f9626ba102c205118e080a2b5c39301da0cec46082d88a9b071c46845338f661e84291c33b131d141636f888b0a071d841c64501858e23040e2899088ef0c5418b82ca887314942814095812a10a2218c4fb0a3213e2207c431081d10d62328434885b0e4c41a43b190ba09b642c88b0800f001c31f866a841b227443885270e3209b420d85b504190e8e1c4868c86d31534335435b8cc221ba1a8c8711136231447a43218cce1f1218fc523087108e633a835a81530abc498402b8a662294054832906420c7c44f802b04a2267c450402b8056226c1a788a08057245c44c889f0a96141418e831906b200ac2dd889d0c6e200440589d30ffa0d24450402b80560d24450402b8a66229418f80a90652227c2458483063a08e41d1868d085a0dec3948487122e2264244850506320d6429d802b1132152c40e856b10ae216c22c8369110211da015c2d901ca10a4450889706420c8c18f82a5008e00ac13d81eb06a2149c44e4239913e245c44c854b0a0a0c7418c8359047216ec44e86371002202c4e987fd0692228211cc2390692228211cc31f063a14cc054889f0e520c844528487122e22642a584890a0a0c641ac853b076208e40548489090e14ec48b88990a9614141ac881d0f9a203424d80d70a02112211cc3930d1a0b6421680ef087a18cc213852f0472220c172829d05f217fa3fec89d076211c443889c11261140628085568f9b21344de447791321ddc24d84768cdf057c2554533910a227a26ac4a5089a19ca24ac0e50c3110ee1ff84db0241101e33787cc8763101c47483ab9132150c40e84d4815302a4442889e86c70abc3c584b88153245c44c80a90c4e227a1adc7f70fa90836159853b12a1030e33a8532815302a42dd89a9113a227c31b889b069e2282056c601024102a618f831d114a02a4128839306f502a644e890710e20c7c18e8729114a245c44c831906420c8c1ac80a9069e2282054c89b0a86149c05685271132150c438881d09aa21342b5893108b2119c1578369053a1dec4e188dd03fa246405489cd024102b61c9868d06f60b6417080c3049e093407780e5015a02cc158863308760eac10683b10ffa0d8c119840706b60b9417c84590bfe0a7424a48498ea62122483c3491141) (ReplayFast.packedGroup 6 0x2ac44368099135a048c1b089ab161a227c44c8359144e0e844ed8b09004a00f402d8bdd114218fc5e3886d01321aec36188950d921b2c3678329091606fc2418897054a09fc60b84d718ae328c4a8833d040232dc2f88cdb110a341c1e1827b05422cfc1488c2d16961b4c4ac88bf0c5e2fa45ff8147184a30e4627841311163304372838d0a56334a02dc03d06b2227c0128951067a2f74450863f178e2ac443680990d7626b4091836113562c343618a270742276c58488950d921b2c3678655068a0d5c56288990f6e17c466d8885110e0f0c4c28c1709ae035c44e833d1142226402d8897040a263a06bcaff0cc2148c3228117040a2ccc44b8a3b169a211c4ac83f70c5e09aa02dc639123d00f601288a1037e195444f889901ae00f4194848b0906155c44b82f7054a0f0c1ec8317085100f61ac889f004a254440c881301ae0cf45ee88a10c7e2f1c558886d01321aec4d6812306c226ac58686c3144e0e844ed8b09112a1b2436586cf0caa0d141ab8ac511321edc2f88cdb007a2bfc3308645022e2ccc5a689590c5e2fa45ff81470da2221444388810786261460b8c250daa0dd408088bd0f7e1eec3e088d312ae1d4c3a883cf0a3e149440b861f05ca016c1594101962a19440808a0286eb228431f8bdd178e2d344ac862f17d22ffc0a385f1147a0fdc5298a510f821d44278431782122642080c6590c65016e1f98120807b227444f885f06b200944a8833d1142188c22e8819102616a41e18887110226143e187c10e76171a012c8a1037e195444f889906b200f408083290916120c44b82a5004a227444f8101090628f42458bdd114218fc5e38ab110da026435d89ad02460d844d58b0d0d86289c1d089db1612225436486cb0d9e00f40528b4d12b218bc5f48bff028e1b4432a8ac511321edc2f8835919b6221424a87e70fca193c1fa83f6804b148c44e833b01da0e4c2398375092a080416b890d004a0c5418b805b0595125643889570fba149433d855682032f74450863f178e2ac443680990d7626b4091836113562c343618a270742276c58488950d921b2c367803d014a2d344ac862f17d22ffc0a386d10caa2b1444c87b7113e17c466d84950202227224ac523110a221c1e18205112e28ec42383f6840b06fc152847282032f74450863f178e2ac443680990d7626b4091836113562c343618a270742276c58488950d921b2c367803d014a2d344ac862f17d22ffc0a386d10caa2b1444c87b7113e17c41ac8cdb10e222f44428947040a21fc44083c309f621c4450863f17ba2f1c5a689590c5e2fa45ff8147037e289c46688990f6e17c45588639108e281c1fb8a3b08e627343f489570fba0d0428f85250cfe19d433d82210c020acc17581010242061408d81eb11b610a4083849489f728f41fb8a530b46255c3ee851f0cea193a24ac159092911ce16382c50d0609dc1278429021214021fbc8a107ee0f443e589af184e1b5419d8985182e280a102c2050d61082e315861f093d045e5948b2b0ca605c43b0403d913a226445081bf113e19544668357041614b423985ad067608046518bdd0c7e2f1c558886d01321aec4d6812306c226ac58686c3144e0e844ed8b09112a1b2436586cf0652120c44b82a504fe305c26b8673147a2214683862308ba2b143db8cb70be20d6466d85eb007a17ac2d48871113222840df833b0402328c5ee863f178e2ac443680990d761b0c44a86c90d961b3c1948483112e0a9413f8c1709ae19cc51e8487022e315c4428d0708ba1edc65b85f119b621fc44083c309f62cfc616867b03be091c3ee868b199224744ce403d94a612ac2ae803d166607ec148828707861ee4295c52b08ed16b645081bf0652120c44b82a50ce609fc22e885f0b96198c2ab8439113911ce44e8899114206fc356833b0402227c4cc8ca30a5a082c4428d0717ba18fc5e38ab110da026435d89ad02460d844d58b0d0d86289c1d089db1612225436486cb0d9e2b1432a87b7196e17c41ac8cdb0b5216b41e18985182e135c43f888108e6227c31c891e88e7225c51e847311420a940df82eb020221ec339809f0ad511ce27d80d908e622b42d987b888ef11dc66447b998ae228431f8bdd178e2d344ac862f17d22ffc0a38c250daa22fc36f838d19a63304445841313f2313a27dc5eb10e2315c65b8cdb130e0acc33a8525124a13ec32789570aba2ccc5a689590c5e2fa45ff8147184a1b5445f8c2d1872313c209888b19821b941c68cd30b673324324891d0fea1fbc2d946ad913a14b4450820b113e188c0df865511320d642d4843907861ab431185a90c720d9a356c897054a21fc44086ad11420a9431183c308ba06fc175810110f612d414a85a30502255c2148341020e0b1c3c846ad88e6168c34087771386127c31886888d57147c4f4452d928e227a239c8710b5a14b43ee420b910e227a102c6ad0d56122c45e88b911de249429287b912ad04e645e898682470d6444f855502720f0c4428811067a19540978133113222841ab8345040a148c08f866101da0e4c16382c50066048c16b842905621d840ad80b306fd081644f813906b21554408889d0a4e1eec4ab4139914219545068655039a04bc09c8133113e0814194848b0906225c15284731392088433f8995113908161028655039a04bc09c8133113e)) (q (ReplayFast.packedGroup 6 0x1e3419ec51515ad0ce6152833188520f6211dc24d04750c5e3b9867286231ec42d7843085771b241f6429f92aa0fb214cc6c90d950a5e4aa86ca84db11d41f04147828e1b42135c147184d09060a38c2484630f244d64099813226b2107cb4d12b1083657189aa840b0ca44cf41fb923e227a0e7c48b0edd072e47b8896838f004432e41898f4e10e20c1c33f0cc105ee4f0889e82e31c9445141498eee0c4209cc703113d025615d8240812716d43d385250a8901ce02883b480df01441d9406980d601a2012c89f01261224037889f004a024c09c8095113222844a383f5090e14ec0394139913a227c01280930b5201bc4388359110e0ca404a88a1128e0fd4308817b090e14ec08080d90a4a24944c385470bba170439b85bf109d040629d89f68127024c3d688a50f421ecc291889881ab22742db846d0c6e11c2039c18106b2035444e887106b2040446680730d361a7c4b488b9026d035644b809701aa233403981cd12d2110435389a281ab2274438889b01aa18dc29384670a8e175c2dd85f902d504de29281b880e7060440d8951067a03b41c9898f0292056c03981648203227444d820d0db9035644d8637019721c40e34095910a2292049c359113e009403788a11132227445e8885114a024c2dd85a90b6a25a44fb818110362544175833d01da0e4c4c789ed02c9024e44e88bd0126221445283f5110221fc44388711132032c06380d905ee24942928171130e03bc4ab81b90466225c04b82a502f60254077889d10e2188c30f84a90c1217342a383bd0e6e062204ac0d5012e07342208095041d035640d8951067a205406a807d08ba06041c9898f02ca056c1bb823081ab1dec08080ef0ef603541de851310c6072c42781fb1105040610284b68197227445e8093110a22941fa88870ef625a44fb881b06b6254417583fb0dfa0cf40288101026e05ec065807d08ba03b41c9898f0302245c0b240cb913a04dc4b48871096e04e40c181cf0a3e11bc4ab8897036a0a940654183927e1cb44d084e90316065c44b85db054a060a118c7850971081620086bf0b1907ee27583ce81ab035427684eb11620f3c42c884e8313144c42788630395032e0658183832202ea0bdc243051e09f209bc0970d222782080c62301da0e4c4c788c102b601cc0c440938ab2156c4fb406f804a227c5588899144e0e8447e89ab0126121c244853b13ee185459f86110916120c49c832900dd035622e877b0e5a08dc27284e704d902fe255893f0c9901be44b88a1054a2f7443680990d7626b458686c312aa0d6429d81710ab2221468388a507ea0bdc06c8a3d18ae1dec51385f119b62274589854d10e2261c492852516421edc46686750a8e17743cd864f087e119c2e18b4b071602fc05b82e5134a30b457f8959014a04dc27783ed168e21a425583d1081201f43bf8bd106862fa441989af0d9a051c61386d10daa30e46278413082e20fc1558c4b186a308460b824311f2056c03740938126227c44288a50a662262059c98d1995024e44f80b30c1600941ac809312a2205419e881b06b6221c44288a507ea22044a388a1113222742a688b907f61bf40768393131e048416b80d510e2253c23784bd0ea21fd43a589fd12ad03561028896816700941ac889f0126254440d8101016605c440a833d110a2294440894710fe227443889250a4a03bc4ab823301aa2274292887101a6220443f877b08ba21ec2f1817b134903561de83930a260b5c43187f50396035420085b9024103563bd842705ca11640ca86bf0e6502ce0808359113e024c4a8833d004a206c1ad8885114a0fd44a388a10ef6226444e854d117a23341ab834505660bac1fd887b024212b403e80ed0726263c16b82c5058e2304214815b06f2059404480b30306271c45781910c720a7c44b868301aa02ea0dcc89d08de21f20bdc4670b5504060128359113e024c4a88815067a206c1ad8885114a220443f8899030a188c30f8609079e03b41c9898f05ae06e40b880c7110221fc1e7877b113a21c4292810112ae151c39e87f5126222c4276817a8373229416382c506b625441c9877b113a22f415982eb0562056c0b2807d00ea1b04345417b8e1219c2049c89f004a1a6c34f809311722272049c8a106b2227c012854d068a0d5c46688851102251c43f826b052e05ec1ac889f004a1a7c34d888510fe22040e6854d04d60acc14b88a1068a0d5c46688a5128e187c304809282f7226434f869b056603b40b882f7039a2294450889d10e2040449285250466255c3de83bd0a26218c0e581fb08b20b944d2812109b613bc275889701260a940c880bb013e0284341842911bd05c628c8957037213e2049c8a10ef6226444e88710202249429285470cfe19d439e873701de255c2ee846f08ce06d414c889705ca0a9400182210e160c5c1de83930a2213dc302817102f6262c1188093115e0ce416b43178b4619c424f42978d3e1a6c159877b10f610c4200869b113a27ac438893084d722f444e420187260dea0fdc77b095a1abc20089b283970a5c4144025913200943d68533114904e62ab81290661009644f8025110a2292091c1cb062d045e31c881e820321c409c40d78212041c158405b90d21022012c899004a00e44508293067607ea01ec1bf052625dc4868978804b19544508357119a) (q (ReplayFast.packedGroup 6 0xed444f438583820e121d1c3a311490e361c688a4881310244514633910e227a1adc70f06b517e645a889c887f064421f45ab855e16aa0ebc1d70ed9136e2fc84da86871c4c1a1426384c63102315c3c103920eca30fc01d0032054a30ec023003e054a027c5430c3900ee01d804f02d104fe17a82e50cea04fa30bc037045a07fa30ac85710b622c22e5c9bf0b95183e20e82239142088446682228c1322944de8728808f0a9402345a1857e1c9a160c2c10e4d0f2e44c8821080a11ea1c0c347056625a424786f286db0e04323806e84cb22641b6882104c90b8607c83ca851b16842b34285851a0a140a541a5834a0b82131cc430846098a303c0f901e220c449543cb912e180417284650795124644b841b0922183a302c10b113113fe45181a700f50e6644c862d0ead099627f884080b3225c152804d00b1055e451839904ca055a2f6c69f068e1bf227dc4fb113d05de0bb85e591da04f212ac8a106aa013412a892886e70dcc4f345e39132189c29f884c8b9b140444f44af883a044c03c816884a7048425a84af00fa0a7412945cb9586226c44c8aaf0cee27021fbc74507ee1d0a234c4e508d2196a226c6930899160e05287fc825f1e2c21b40318062160a035c07900d605a2031c06300d504b6097812d09a1170e450835906e2134412ac9010435053e451888904a901ae451806b1112053a1b9c6b911362b14566837285632c1c44e8b230f35053e035806304a901262c7814f1135011e44b82b10d06011c02c403f807e012413b40a587421ae456681fd014915161478440898722941c982b906f50b0e16182e482ab0bdc2ab40878b4e021a02dcb1500b502ce0598cc882a72b5c56c8155113219dc44d81530a8910fe21f84c3016d058e311839f00f206143138162823b22640c280ed0239170614587ec8b7f07540e7453787421ae456681fd079a14dc0528aff1626181a2dec019003600741ea45b9855e0a94395430b8df20cd419540eb81d60c2c16d45b3880a159a2d6c29d11b514661e0851882031084080408381060b622d5c67f09a105de0c881768b1b10a420844038f16100a292c4d70da5044e113822d0225092e4de824a8013063c00445158356089c1124403903e066213cc70104f10d162cc838f05c9044e089834487ef19fc2f643678f4a0fda088c111110a2292088c88702210cce3a8840283a326f41004111910a0afc088896503aa14041a7832d0655050e438884882232004405834f03aa145444b81d10ae2140415282770142027c194854b009a04440a181d10a2a225c280851903aa0a9413b832911b60a7444e82a5009a14920a1c7270666227431385010a9621c440389950fa6147c0a183670b7628020a1c341032217440a18743084e0ffc33e45718cfe2422199c89d0c4e201c2b883f909a603bc1c983328ae321c4389870f0ae2261a292c8710c4e21fc40388810a4a1f742b8c67f12e5074628a88970a02075408881d10d46104228ac885057e14522b6c22f0439030e21380c305c9153e3c3849e8a2b0754280834f065a0cac4b285148a9b227445c81b8815b120c31381b70c4e02b21f9c9d507e5059e2c4816700fa25322a2c14f0595148e021821c88071d3421384030a4504460888885114914ce15782a5114d04460ea83c1022105de1a08571070d044e0bb8173059504461c982bf110a0d3c47d832b022604440ad896506f514b60ac86ee86e70dcc41b81fc8a570ffc090815f0ad9149637b85a308b222ea291c13b0acd146e2eb85d91296227228cc1d50eb514561c982bf0906189c1e0837b113a18e428a451787f2048228ac5bb02f5144e2dd83668a231bac17243d380a201341e945098cfe087a1c2c33507090dce26681fd06e60832208c2a5082104460cf895302220ac2280c3c3110a229227ecb33041d136e2fa8937131510660bd85bd08c1103e3ee89430fb104de44e8871026d0fce317888b17d210621dbc40f076d03a6074850907e5100620084db095d0f2624483c889f7120c0fd446188c2227227cc95d12d513de5ff814689e3289c44b8a3b0f8a211c275c65b0bd60d82272c3610cae17ac32d44c1925a226a254c6690d8d06d644d889d0a4e17a42a385dd032606d224ac78d090f212c19e44798526236a23ac55703f508ee4508bdd0c7e2762119c9690c2d07460e8823a836b1f6c11981b505c9034644b8a3d01a10f8644e86370b520f82012c02b0049021e04389d10c0d11ae31e854f0df6123c2354473869a22e2236c0e9126511a6234864e8883025c1414439913618f44f744318efe2fa220ccbff0ee90f8644e851b0bca0f821a6c89b0c6e154c20d834c881311644fa40d19626227457f8ac31562289c1d083cd113622dc32880d087ef198c43743f38b521d1c2e343d78a4e08ca136c26d07ad0ce6341899306710fb644f85a90c6e0d9a1f0c4c1126a1cc21ecc8ad0ff90f46050827a87931dec1fd887a877b116c233847e87471ca448a83a2867f24541bd40d18cb611a4425833f14a6294432780d1000a26e21dac62308310b9e05a83cc85c72ffc1204025804a226415c833b05ce0b8a1d9c2430516236a1d1c24308f10e361d283a286f31eac2da84fd0a2e13e21bbcc3b189d0dd66608c3b11fd0d8657f8b1300b50d164ad816d04510d0e24388bc867f2ac444c865b00b6) (ReplayFast.packedGroup 6 0x2844644745879e0c92358c0ef0a160e444c040179142005c00a87850d610e8615b88e8841b0e840fe820d11e60f32179c2f31135097612e869c86430b9417a8320806b00d40ff408d912e228444d805901190a3e4f986910d1901ee147807a8e87225c51d884707c91b360fe8837016915e648c88370999154e02685788a63189c29844399136154c21c464b8aae189c32546bd879a2462348cb131231151e44e86370a8d0b6e16f88fb05b519a64be80830f6902d605a81fd041a23cc17344f9888204ac55886770d222aba0b8c66910be13e40b845a78b4e28f20fac6bd03e913ee32286510d861cf427d41c386e6070a120cc01048109ae600826a828f30040a346b98efe1b3234dc77f17d518be31786cc841f2cd4107468d966a1ff2118c2311619002e118800a81330264585465181322c32322c099001508461088644899b0844328444184222c221d0c3a109990d3e1d086b8816b02d426640a583820d3a043c0a5010d0dc64188370821b06fc22040e1821a03822f6c887113d161e34688a483970a940e54563910a229206ec10701b9116e233845a833f00440cf4449801e11220c7c69b031d099606485ec81a7034c13243678e1e0d9a0fac6c303e913ee4ea829e83eb07d414f4373816a1ae209cc8a1113e2cfc14b85630016161c44e86c316162bfc44288a50272227c31c84fa8273225c51e803d016a279c09c83728ac7227c04c823110da1ae45628ab1016a28f451d8563114a221c01e473d913a2c4c2f586fa8e7711bc43889408933068c24c458780162c343614415882a161a38dc2a704f5181644f85a78c7213ea14dc8a304860a6a07ac1110c09037607a80dc80b7169c02d46d18ef6194a326c119134d0dc61b88359113604f447686d082ef226c0c8834102ed09fe0df827e86570cbc37c832a83b304344b081d889d71c9c326442d858e10b202dc4eb00b515460e4842a8a6b03dc06d8930894b019c47285510c9d02f602f80570179113622684a4822f225c247811688ff1c3c29a445b88b6179c3a9847e8e2310140ca46918f6e226a30fc691113917d638d88a488830a4c22044ff8c3e0e3c463429b91460a6c27f456b872a09b20cfc015033d15860ad89bd033f067c2b54261914601d42b0425d84c209740a545e583920f0419540e185a603821c3c5f511390dee128871106f50bce2f2838685e30bc4179473797ba228431f86ce8993068c16542f385e61342263c4c7099215e2399c293037e25e2358c8a1054a1ac2296c89b158619dc38441f5856227520f8c1f503e20b621c5c48b13950b3e1c5865082eb0b3c2964145828a039c0ba4279851e09e2346c39305721a32366c6cd17ba2fa2398c5210a991cae1a18100879b0e841e647298e521a2a074c62308ba217c0744729835225ba198c12306611276121849c8e4b2bfc5838b3f113a2c4c58e87fd118e2cca389c67f081d07660ec84b88e17019c47289d70c9d1c2656681fc85ab0b546644703910a229237ec7d712c61f520bdc89f0c7205ea37dcb21166d16ce41085b28b23239446345858f4220c43ed451d8a3a20b42c8858486af0e3c1ab44b788ba12da365cac51136226455886ca8de720c448146ef85ea103a21ac427086a0b92363c6230d8d1ac645081ad1251178635888988ba722144524403912e18e4237840289470b943a384670bc1128625184a10ba506ce44e863908de06ca375c51f0fce1e843eb4661913603d41aa83868aef15dc2b989568a47228420e83550a4619820d5c41d0356087a357c4590d5d1b961ac8508899f225c26f8787099d156631e846c831315640c440ff81fe225a36ec97f04a51b461ac88e08d971edc29b46c99062266a307c8a1037e183a363c45712451b06033859910ba054a35fc87310d61a3235dc29b00721a621a7c32d069e0caa358c40509a51abe26c87530fc103ee07c80f101f621c406146ad8e221c54100431f8b5e1ec418f4673872621da2e5c5cb03fd072e44b82af08de072a2eec55511360e142a588988b170b24339444981ca005c4de83931165008601080231142070420e81ab0692232a0c9c5dd0326151a212c0ef01da1122183c2b9060e0b7a1dec89b082a162c212435b8e8e109c1de82e4811b0234450418f8f5e0d6a042c8a11136063c042412f88de21c409743578b3226d40a942ad910e227a042c89b06ae0134156821d083a0214040813c8d4f09ec157897a8ce70cd4339467d913a226c238846710e2149c3ca85e905ca0bd433a87de8ce70704417467183920c2a331c2d30851198641e82ca8cbb226c418839c8a8b04441c2889886ff0f040ea8544867f229419f837e834b0ae416585fd034912a63bd8405104a12a232cc91d0165195631b85308ca704840ca89108c9b044444c4545848615122e0c1c90b81172e4bf84b487170e842e542118eaa0e2c44c40eb929223ec0754201840222920eec21103ba0f122d2c78d113914ae24184590ef613642028627096d121644b84850f1611f2118c23115ae02644368ab1155e23c456c414d913622640a685a4875f25fc1d7433386662262043c0870a6d02b6056889887d714ac44c4047808e225a052c3eb0149160e1f5858283a30744452447588ea227a323ca01114903a607d80e888d711ac44b426581b209922f6c0c50bd90476313811c876b))))) (q (q (q (ReplayFast.packedGroup 6 0x308c61d8c4f0826222c0a98cab055602bc625426b899a281212ec549112104c62cc838f026108c60df8477123614e430b421f845207fa0e9c83107ad074610f826a82e3294c2778a5082a70f0c320414d96560e1c5944131926e054a057cc2d18690296052843f015d04662098d070a09042e3a8889681eb0d2c16480f4811b023458e40f582160a1205dc2b912ca0d2c19685e4816f048c21440ab85ea1bca052c89d10e21bfa046c441106e04aa01ac1bf045a00d2041c0f5014901be0ea83c10b41002e306800a808f228c145825c808b228c1c8833b034e0a2c12d8065037e020c20e8669006e081a01fc20904d5002e00586391139002e2808885114a228402385750322225c152800b03aa00fc085808d013e0284160403f9142226421e81110d62228a005c8a1110e225c1528b3f18ae184443f88810a0222146838bdd008e30b42ba8ac5001613141b98acd0d9a08c4361819100a2336c01f8097013e289c05587b7008a221405b40459146305c3bd85f1023205c4391868100de328c55881d30b3e10bc173836d07c604ac05d889505ee0c444ea8785084e0aec39b80bf008a135c65b8a510da6160c45f84310eaa223205dc3c90e5502de44388a5048614044508897054a20ea055c887012e228415286110a022214452804711321c8c4518243107500fe44388a1008e221445285010c22225c1528051087e064405d80b7026206fc01f40458c62228c3bd84e90e461a04172814d09e6262418d875a807f00fc222827709c609ec4ba824d114602ac22880d707920112098c19100a2228444b82a5017622640df84e304f6228c0558722817f0bcc494404591461174311810105ee0c4421480bf12fe0112023c047110a2292023c501008e22740e888a30262221468380e910be117431c88970bd6221c30f8cdb0c462284399829d064218441db429d8c72225c4508733144e06fc0918c57098a15d45628ab105fa091c127824d08520a7406b83f0853b30b445185f1182e2f74450863f00160dcc56686cd04621b0c5e387b705ce04ac44a82990d9e135c369871511a6193c2ae84fd12da0b8c61c8c4f0826105c3ab85ff16260a72123c205048d0a7632b8a04826303a422e86231132152c098832083a3221c44e8639112e0ecc0df88a0839f05d421441c584860a2c0d383910d761b7434c4009874e0aa4004410d90e2127c33d87dd01fb1bf41a0837080cb069c1c88064808f011c451889d0c72225c44383b3037e2282067c4310ea9011e2ba8047113a18e406788970686228408381090bda06fc214858d021a000407e88c305f9033e44e8639112e228431f8bdd0be2328c30f8cdb178e30b42ba8ac5001613141b98acd0d9a08c43618899155e0b9c44288871a0e315c39981bf144e0ecc60b8b3f052e1b3c26b86d3117e074444a89d512da0b8c61c8c4f0826222c3208cab0556312c61a8c2107b217fa042cbcf0481011e02388a10c7e2f7444e8639112e17c422e8ca30c3e336c5e38c2d0aea2b1400584c506e62b3436682310d86188c02888851a0e221c62b8733054a090c0e28c170e7a32dc14c86cf010a135c1db86d3117e073a023c8a1113a18e444b8343008e15d408680fd05fa230c0678001058e221c19c41cf910a341c31d85f1194630b443f81cf167e0fcc281410d912e117431181bf021a08141c582478b5a12b20f8c5610401011e44c8047058a0b1c44e8639112e221c3088683114206fc15287330b1a270c022897f0e41011e2ba8ac5098a2abc17388990be21174651861f19b62f1c6168373159a1b34118800b0c4622742f586390c76225c4508bdd0c7e033c443888510fe184462b87331a0e0edc59f8243049a093c5138c17008e32dc0e7824703a304ac3608440839f14342cf845a808f18e444b88a1054a06fc0c8840d07e203cc02341c5914218e444b840d06060952023c0470a45033e31c889706861174443888507261a8c100815b02c2071446d8479053a07c43258045118600040e84085914206fc31f8bdd18ae328c5e381910652120c0e7889700b22cfc60b82a1054a275426b80bb04f625b4369829105c622fc61c8c4f0826222c2818cc919960c3c23b80850626033a30fc3c1110e07243a6861f01ea228230fc8a30766187a3a6c0a51141097645181a70722096c032825c8e0b04ac4f943b782520eda262ca3d098a28ea363c88511490c6e3828815104e1fac18d432190be1e84285881d0b8e179c19042fd81fa0bf2120c69b048112de5e784130d361d3208cc129023212da274c4e90d8d0bf608c82fc87bb0b1c1ee43b7823212d212dc8a3034e0e4412d42fd876e0eba179c2fd06060bca3adc63b0c620ec21d0c5fd0741192e06380c90c951d5e4518c170be2308447144ed923a143427680b28eab18fc171475395fe0a3a2fcc1a7040d09d613a8c56896f188c25b4565914a09dc35189a90401154e0288552814b0afc052418b85660d1c492407f8956062c2fc407b80f6228a03bc07f00ee15923a8c63912151766266891900ce0cf228ac355009a0a9428a45318a62227a0bbc5db0bf205dc2ec4285866a179212fc63f1141095e10f81468297228c0a5828504be095a20fc09b083d14b6106852d156100d614980348e9b313c61c82418482087e5ee8be48437087c482821a8933089c24c474b912e) (ReplayFast.packedGroup 6 0x334c336840b0d2a333c227839504da0d7c0a6884b1372010400180a88413289c1a78aff0132132c158838b15860f3458389f3090e0aec31784d70da622fc36f8bdd12da2284147875500b6082412f877118421a3c336841310ce102c4c18cab0d2a0fcc669844c84bf0da412f4209979e08221dbc1530dea1922104cbdd17ca0822167c48102010216042889e847f17fc1db40af93be02ba0c5ccb71882108c2f8878307ad021644e84fd11420214264823e810b227444d86371146021444b848308da1102043c5bb0726021c44c843d0c4e03bc34481f304f5021e1c980ed0ac207cc1e8408591420a9444e88a3113618dc2aa88310a4e154c043889d010a13f445288a1059e0ae40c7889b0aaa18dc3c088710a4e20c41a183930b76056c0ac879503261e1417288c5084e177c33289cf078e1e743e489510d3e062c07782da859f161c17d82ff037e1342043c887162613f4452889d1136155431b808511460d0c5ee8cb718ae149c45088310aa6063c3c08871054a17c460b839319b6328c513834f15fe026426582b1071618fc0df84e3185a11040fb8195147a021c16780cf08620aec39b84f70231065644d85270c6e1554418858110e21dec41084050c4e19740ca84250ca6032c11c87b305b5138e194848904f6261c0f6866a810b227427e8085047e021445084fd099108fe4528243112e11bc45283931136149c43880d50a8e08fc2dd833e899322940df88870765021626488870109132644e88a3113618dc44b848308da1106237889b0c6e1554418852710e20d342c085d70a9a06ec213847e810b2cfc44e889b0c6e20c42aa88a10a4e154c62b82a5037e228c60b8a27069e2bfc04c84cb05620e2c5e3829909fa336c4ea862f09ae13242818ca3182e289c1a78aff0132132c158838b178e0a644ea862f09ae228c2f8889b09fa30b436988bf0aaa227431b878110e2149c4188b0716262c7466d8ac30b761c643ca8193147a0b9400280851136155431b8781144e132c2de87250bfd02166108c3510ce11042098771010a13cc33b84e28a07161c17d82ff09a1132644d86371062155429385530f02315c15285f10c7e2f1c4528393194632dc5ee896d05c630b40fb8118847f226c41886370aaa149c2c0887111ea225c23784c10906220426788b90a761cec467823f0bde17dc43f88b083ef06fc293850d0c9208b4110867f132a1ecc26440b1816213020f9c1f303ee0b62154c03705510826104825e89fb221444f4451944e1d0a1dbcca31146305c0678c21072230d445f83b7082611044c188670dc63104621842306e21d94228826c89e72bfc2658b071586226c44c8ab1079a1252196c63f09ed016e57f8a27079a246402d408791362bfc51e889916262b0c5138ab1079a0cb444b84cb160e2c7444e8a05010e1e340b884f284d72714172408791362bfc55888991586289c1e6826b09962c1c58e8a051096021a277c14305e90cb648c882b04d50b3e57f8a2709962c1c58e834f01320ac427e820f065a0b3a264c871114a050c1bd85bb032512c61718118890f1a4410744698a1a054c05984590eee12c21d0c4ef090d0cb60b8859081e30cb403388e509920e8202dc46901e2016a243cac3090e226a19ec57b0e8909ae51385031231021e57f8a2709962c1c58e808701ee03e42d2826a810f2bfc2658b07163a2b0c1e6889b067a1764043426b8c9e09aa043c0870b222812281c593099a176407c864e890f13c4243865a89e72bfc561889b140a121c04344ef8b4a196a276ccad07c513a632784cc84c307241d642459146091413041b5913a226c31b8555101606d2271c28f12be0f9447289b880b72bfc32d859100b512565898b1d113a257c24a828e89ab1a1408c44cb869e14b215ec2bd06aa1bc43c288e6883f104c4c186d510ce22fc65586e3197a335420f443f99b610fa226c44f089a15aa23cc4790419131666d86a8895b0a4c13e412f8e2e04ba1b6c44f06d9111656283e486db0db4222449d9842104c61a88670883328c22041fd910e07f223cc8370e110f5e6518c35076e104c1eb898319561b8c4338371188609b43af84518696246c455441f86e2107a222c34b04d9070e05a88370385110665583d682331b4c3b888bf023110fe1b88cd3083f09b4354834a87af328c1eb87e30d520d2c136839508331b8c1ec830d196d103665583d686bf0d7c26a43f38d2633421f7c3ef0dc10f8e1f78cc287b3222c37043d79116330a1dbcc3b18a10e4661c86d6871f1914362438b8c8a1b0a1b8cd070d650db668386b68697341c35a433980fa132a086c7a9021907c60f888a4831714ec0c54321801a1fca125c24b11490c6e009841e85430a8444f4313910a227a187c655113d0c0e24e88a480cb01944514009877e002217ec1bf0a290976244825c84230bcc10840e182b20382067c0cf11410bce1068440858b16cc44c41fd83fa221445241fd913a16a40fe846f0c720a6c162832908310b161e1889d114216a444e8871026e11bc31c8293037e09f4353827b0e2a19ec2478532814b227443880a483fb225c01e88a08277310462186850eba04ea0e1c1c303f90b063d08813104e2542155c4d70da90aa619d85f88543169c173429d86f20aca112c1e104490a16280888713e1054e32c84e709d902be6518d07114a)) (q (ReplayFast.packedGroup 6 0x2cfc10681f50d9e0ac44ea8b07113e0d0c0c78057090605ec2da88b9059e0fec1328ac5024212fc22884f1051e23445e8843104ae0342019c56100660cec24185610172042408e408f9142000c1e1889f110e01140418cdb128e220443f805709062cfc09a839315fe22645578627087602e4616808f09062264313843b0ef614ac2028821079610f4246894d058a02b419980ef09be137433a86650a7a24bc1e38289102e2194061871f0bf5023e2f88847144e227458980850a1a11a42f786ae810b08345838b1d114218fc5ee834f013207d436782b113aa2f1c4b684f7037e315c65b8ca3032a046434682e3099a305c1d98a3a808f257c425813a808b000c45083931146069c44f8285054624141458243048a096404280ed0676067c0c18045008e035c01982d7040e049c060817c810b3064450863f17ba289c1a78aff01322cfc0018057108e0f0c44f888711460a141528a3b038607d436784d70562275458382430516019462b8947110221fc2418c2d026a0e4c65b8899155e189c4b88211017204ec25d8967019e336c04285ff0796023c162417d82fa08a2042cca3072222fc65b808482772bfc147895f0b4a04c209ac885113d041e45c8136810b308404240b98b7605ec44e408f8c4e10142418ca3011e1de409d811905aa1964129408f8c4e120c651848d0802054c26a40818896030c22987fa800b2bfc51e80b5160e2c7444b8a270326257c3468005137223942664045914601140d3828b048a2302024c0490279015e44f88a1112e0a9405c88a50726000c02683c3037e221c02b80b9114a228444b82a50006227c14288a3110e06fc1e18393009a07b455780ed0676048c0cf85610b1a041c1638791085a1afc1bd82df068206a404081ed155e0cec05c88a5114206fc001889f110e225c1e1819f0246163421681a3058e2c4c61686a3167e06e45e38627054a0a14451808319b617c460b8c57110221fc65b8ca3144e0ca41348617076e26e40cb408184f6270c0f084090369015e44c8ab101da0cec091819f0ac2163408382c70f221a8c2168c2d0d2e0b7c04081f103ce023c10e813500ad07b60dc889f0006228405c88a50786225c15282851146020c66d85f1110e315c31f8a3d15fe2c4c6168b3f182e2f745e38a27069e062c04c80b505620a6436784d7196e328c4ea81ed12da332425841f1817222941278b13000622841e1889f112e0a9414288a30106336c2f8888718ae18fc1c98a3d15fe10a446080e505b62cfc0f6cc1717ba2f1c513834f0316026405a82b105321b3c26b8cb7194627544b682e30232332c3fb8193047d06e644f8627017222944508897054a000c14288a3110e06fc1e18393009a1dec0c781b901da0cec091819f0ac2163417b8107058e1e4421685570d7e0b6c1a081e70e2206d20dcc0b9114a000c41084051142225c152889f050a228c31383c3110e251c440887f07260f2c21e82c5066603bc44e877b094e063c45081bf054a013443881b910e206fc194809f01421b4446086750cca07cc16d88db0fee273c12886fd042a173c2e88688837309dc13d824f03e607b4460821d04460bac1ac89b0836b08741118359026a19fc3ea80570ff1065e1a78aff03160a5c5ee88a101321bec4ea873712da135c3aa8118832b2f1c5ee88a108620cb42ff8bcf01a1064e05a8b07144e2c744af868d029a13a2047c2cb0d4a228420e82cb011e088a05cc885113d015e02b805f0171000e0018501113d062e04c838a81e30e1c28d40d5923614344598185080102a611682a8810b30d40c58377083d0106232847c8007000c04288a111360104054889f113a18dc45282b7069216fc0ea83a3012a16ec0ad853106562262054c885113d01060428003008202a2068ccb7194607441c88119117e062a054c8a5113e226c12184bb0a1e16ec439883103690106442889e80071e4c0208003010a2284451889f01520cbc45282bf03aa20bc087896103e102a644e84831132189c21d8440810f16ec0dc4041913620c4001889f113a0d3429388f510e21532010c33f040a144a001c89f110e228444b82a518ae228c3c980a9113a226c44f8637167e17c404288a507260afc07580f10082150c0e08b13061a0d2433b8a3d1946149c41888710aa6008426882ff05de161c1ae8789010e094455780028153227c443889d114202143c9889b0082227c29f863710e2035445185f1185a149c58980a9155e225c15281d518ae2cfc65b8677147a22941c98c17194620c447a87810aa607dc1048bc709c60652054c0850082227c44d853f0f26228c418889d0c6e149c2c0855f113a149c31b88a510621e243138871047223d43f884670326175c2da81970aae0482020c0850f26228444c8041114a1e2419782bf03aa20bc4b082ed06b901060208887113d010659f889b11321e4c45288a11062225c1528c57182e289c1a78aff0132132c15889d503ea2c1c5618ab1079a125435c84d7196e227c2aa83931146328c44e86370a4e1e042a98c2d0be21b4c45f8bdd03ee033c36f87710826260c669836d199e32f46558867186a308406888d0800730b460b8a27069e2bfc04c84cb056227540fa8b0715860f3414786b909ae0d845e882410daa22fc11d8c2106ee104c1ec8bdd114218fc4518bc713be1a3c4338cab07c6) (q (ReplayFast.packedGroup 6 0x15ba0cbc1bf096616e40cb419986961f1c0a988dd06e9065e14a8280832b1b8c21f4147828e0b8c3b88413082e241c46e8c3510ce244c371813b032a09b20bec89b158a05f20cac34b0b3a054a0c9c887113d05f63db836082ef1b7c3b8813b082609b44c181530695005600880150c51059e006831a82c70d3c23c84ca82bb3354262415399a613120a3cbd10d3504ee66d8370826b051c1c8413189ee1b4a095c2f3112904760958894800f001c450405b80b613c2042c5a9010902be08e80ae806700cc44c402d805a226a093c637113d04962aa889e80130d4c004411d817a13e208dc2a513e103f637c858a80e322642a588a301d20e6403883ff0e1e03f208cc8a310be26ea08ac2c90a89042613588a2811f023c15940718b52228c22e862710be142c2e380e9103a0d0c2a5862111aa208c30182b30e8e109c294866700e2172424d81fa820f0a940df80c111b60d5402681c7035a089207ec8a3084e217c46984a106b503c60ae866e81d722641ff828c81ab033c5ee40d395fe226c513834f158a11e45838a3b08a202ba068c3f90e4102f60e184ca8173007432d409591362b1404a40b78742289c44b8a3b108e133200ecac51136225c423801c815f1d4c3db8046812b1edc35e408f8a4214a2044c0fd081d01f645183cf00f9021643885270c6e128a040c3110e5501fe069810080fb0ec43434075913a115c2f3807e80930e1c3cf40459006224a019cab105e62bfc24a86ca8033068c00c4027890605ea010c175016d00765138a3b08a215e200dc4830c4e10ea00cc31505b9001603381308007000c013801b000a227c00c83f5114a0e4c15c80ed05b605d40cf833b114200cc2618587049e10a417480d700960c841378048803300140018027003a006c44f889d0c722c4c45081bf0906229415c8b3f108e0e4c31f8bdd1946289c1a78aff0132226455781110c4e152c1068cdb0876144c22f807d110e2c1c15881f506fa00846168c1718ae2c744ea86cf10e609442f8846f09ae1b4c45f8019055e0a9410b81991476186c0c983cb099a033c2ff865b015d0066651889f114a0ae4450889d090622644438c57072630b42f886d3117e18e40df854b0c4e117c01082510a260df4439843b0222336c59f8bdd0032231c4af80cf0ee201d402285fe800b009c00d88a507260ae407588a10006225c00280ed0676067c0ba830902460a9434183d50ac202f2002c0270036229415c8003003a228444f8b3f112e17c46168a3d072603ac31f8bdd1946289c1a78aff013222645578111041a336c15881f513aa1b3c0df85bd05fa0a945898523137200140338431099a13dc32d86d311a22f440e8877107ce01d645283f5110e0a1462b8c170939012645081bf06aa134415e804b0e0e0b6200dc885113d006600c801b0a45010e44e818f020e1caa016c0f30091007600188a10102010c451839f004e0d5404288a505720254047889901da05d400e810901ae26f4125807506fa0eec1df894501120454223830705d208d410d401d8006020400c801d011e226434e80ed004e228c4508095010a229415c83f500fa18240c2802d0249023e04288a3113e189c03ec027114a227c44e83f500fa0e8c24185bb02f50216442889e810722840d582ca8103020445180271142000c44f8083011e02e40428026811f000c01388a30102227c04188a5073e17f404281a501e6051444e863908de140404740b99146227431c88a50486025415c848306aa0fd44a3860909860c0c02585bb0a2621cc237816302f205da047c8a50486130c18185bb0751021645284831132189c121889d0c72152c22f85130985020e442889e810302044528885113d0206451807d804e225c00183c300fa221444f407d913e221c15c88a1002e0a94121860901421592013c027114a221444f404795fe2abc1068b07113208441ed804680af149c3218414808b22643bd84b3031e101421d8080804f01f402285f1185a000c45080570786227c047803301da020c66d8887167e04d41c9884715fe289c5898027030a189c459811b156200dc23b8084804f2c4c450863f17ba289c1a78aff03162cfc03e8bc7052e1b3c02285f1185a023c00183c3113e221c0df808319b6315c440887f00ae120c09a8847196e0264068807d0006228402b83c3113e023c01980450106336c443888110fe120c59f8135108e289c21d80b9069e2bfc04c8bdd114218fc0df833b03162f1c14b86cf01aa2c4c44e8bc709ae13dc60b896d004e275446386fa81ab17c46168c57196e328c08c8b13113a228431f8bdd069e2bfc0c58bc7052e1b3c616819f067606fc62b809901aa2c4c44e88a1037e18fc5ee83b30246305c2c682e3058e25b435689d501f6186c37d40d59476070c58382b1163a27544b6819505c6257c60b8027118d0346558820d010a2c1c158815304622c744ea81c5109625b44af84f7047d03060df81230b1902e61db8019046101f6022877b185a000c45080570786227c04780330f6e03b40418cdb110e315c241813507262274589887108de01f444e846f113e0d0c438818f0ef6120c313848d02ce05ec2da8381097a25ec33a86010a3e03c203ecab10172227431c848300060614305816b0f1e046c2ed807d006e1cbc26d40b98dd20354450863f17ba289c1a78aff0132) (ReplayFast.packedGroup 6 0xa7c01987370a4a051c58980b680e71b2c4ee820f05761cdc2928147167e05f2038c885113d01b644d88310161011644b889d0002000c3d088310a4e190c428804480c3227400080030126289c1a78aff013228ec44b8847017a0ac44ea87a10b3a033c0a387710826105c36f813b04da0d2c0a9891310ce30d446e87c7178e123411984df104e20c412480b8806f104c4898194800f001c0d6402d81b60b82000c001110e227a000c89f000222144524001913a181444b8001113e140408d88a0800b08b401b80608003227c31188a3113a1814438889700e6000406380c905d6156c24483c908ea0f0c1f681910c6218ec005802d113a181444b889f00e6000406380c908ea0644450804d037e0a9424486230ab60fb405f8cb70c7e228c1e48bc7167e289c1a78ac502c619441c5829717ba1b3c0028ca30f6e21fc31d8631078622142f88c1718ae1cf44ea896d05c60aac45f806d0eee02cc0bb406d8be2227c1e48bc7167e289c1a784890c46156c1f68ac502c619441c582970d9e1cf44ea896d05c60aac45f8b1310fe031c06484750c7617ac442845d0c961a040a88ab10b3e0a8436f87cd0276257c0cc826c805b226403880d107f2097414a87770242073440487ff100a236c2b3884308f60944127815f01de109c0e188c10b2a1e5c1b283e900da057c44b88a1009a21c41aa82fd0b7a15c401682cb1092033427a406d8726171416d852f078a077431240198026027c1984005913a181444b889f00e6228402682a5037e18fc3db88a300020f245e38b3f144e0d3c24486230ab60fb456281630ca20e2c14b887f018e032423a863b0c6206442d483c3147a21c42f588850be2117460b8c570f4203a442f8bdd017e1b3c65b8005011219fc33a85c30c9e255c1f285c9023a2c4c2e389d50f9a142c4b6895f0eaa2ac415584e5185a051a002c5a313ca127a000c89f0a02228431f88a3113e22741a1800100fe2f1c59f8a27069e2abc106865107160a5c0398075000a22641668421118619ec1948605112e0a940df831708ba079c5ee86cf009a328c51e8871110a17c460b8c5704f630b44248525068a22fc00c82b91252110c17781e103d223a200cccb711ea2b14150811d13aa25b41718771082605744c18867083230d409d88dd04da1f1c1a5858302a605c42864001913e001419488a1113a181444b82a500e6000417b85010661000644f80050652228c45081bf113a181444b82a5062e01cc02683430b521174395842105662f1c0f380a50c9e2f74280889f113a01cc03a8ca318ae305c45185f1167e289c1a785eb0c0a225c450812300022c4c1c78297147a02f4328873d13aa18bc31f896d05c60aac45f8885018230b43b8841302ba219c61a88dd0f8e26f44af80dd011a23d42224005913e227403980751946228c1a1853b0c0a28f444b8871110a17c460b8b3f18ae289c1a781fb0c6e18c431d8ac502c619441c588a10c7e06fc1528005113e22740398605112e048c03a833b11420a940df8a27069e07ec31b8ac502c6194431d86310322328c45183430a7628f443885eb110a17c460b8b3f18ae0f0c43f8b130e7a13ec4ea806d052a1dec3bb831711b62f1c059809f185a0934214862f01ae149417b80e307e222fc1598cb70dbe19ec09d808904da006429e834b0e16054c1f2808d021901b644f889d0c4621fc1e180730c0a225c09180750676228402682a5037e07ec31d86310c6e0644451834308ba054405f806d104e0f3c03e82f7033e030203ec8a308420acc1c9868b000206a41ee858c80db048c19d81bf0a7621c4451845d00da036417b8987018210a4040406d90e2228c21082b3000219ec2c687d3058e038c28f81b8800b2264557807f059a230c1508bc70a0221fc21080010cf60a5c03e8777062e02cc3418c2d10922f743678525117e0014442892907e20bfc0368586800b32dc36f813b04da0d2c0a9898308261dc4171896d13aa0474002812a80fb19ec44f8897114621c4442845d0c461a040a8839300fa0ae449482ef05fe0b6c0b0837c80fb046441383cf00fa08f43a44119914611740f3867b10e2227c3e9851f046e0b9438e885909ce077c3b38950821b260c4af84b6810319fc00a40758c0a225c451834308ba06240e8807108420acc0e68119000222843bb877d054a013418b8329013e1a0c0fd80d7032218dc318863b0cc20432039c605112e228c1a185a908ba188c44d88310aaa18dc29383ed0d121e043b183c30b0212244508073037e0a94217831712ea0dac03a849703da1224451845d092e157c1d7845b01021cb20f6c45b1132230c0f387f080eb226c2aa86370f02181431183ed09121d8c03984330f3216a41e188a1037e225c34482a512ea0c5c440887108ba12ac03a83e110c208f42ca41e791461d3c32f41198312046415941d183120d9c15941c790621e840e340f181e219342be41c79336181c1ef41c588de21c44bd87410dd615a412d4041912e136402041c3908a21820dcc8a3046e109c394415d994605720d6c66d035905762068419027609b41a5815302ba0c3465b87a2836b15fc493839c835b102c2768152832b105c0ca408d817a02320d5c3570cf2089c1fb4135985a04d20d3c887113d0696443889e82ef30b40bb408f9172023a0d1c507103a0d0c3138379127a)))) (q (q (ReplayFast.packedGroup 6 0x229401d889f0a020eca01dca27069e000457f8099156208341588899003a229462b8005113a000c3d088a3182e17c4450863f054a30b401d804d0f6e227c59f81f513aa0f0c43f8881009632dc5ee87370a4a009456283cd0e0a00cc0a38b13012a016c32d8a3d0baa212c20e860f043a19fc1ac840f0a9e25ea012c001113a000c3d089950cfe15c4111812d0266272446d8251004a07940f1811e809700840ba81068077001445082a5113a000400187a1113620c4293889f0c6e15542a9803b185a305c45185f1114218fc002801d114a2f745138ab1041a0d3c0008aff01322cfc0fa86cf0a4a227444d889f0aaa18dc3c088310a4e154c1a18ac3079a0a9443880030f42167422185bd045e089c20e89b905f2019c4f482f506f2164c3798705006619ec00382b3069a28f201dc995019619fc17c859680671a44346401d910a227a002c0050ac6227a002c1a50002000c0028897113a11bc438801d196e227c2a586270c72120c442845f0a260e8c451801b114200cc15785b912f619d433d87d105ca068c0dd851a806700040018897000a227c2a58483113a18e4313851308be007465b88850746228c1a188a1003601cc1aa85f1182e30b431f8a27069e2bfc04c8a3b108e02f41588b3f13aa062c14f8bdd0d9e149423788710b3a148c17c884b007e2b1406983930572130c2c3837b05fe03ec0d584d1000e012c0e78aae800f0d3c57f8099017a0ac44ea8c57000e0d844834005800a158c44f4005834e228444c8897113a11bc438801d196e000400288a1112e22742378871003a32dc00080030f42227c31c848311020d0c2678033055e072c15385b9021625ec26e82f50cea19ec3e7860106f20acc0818951058220644298615067900ce44c88a100022bfc5138897108e28ec558821112e20d3c04c80bd0562227c01d87b7090e062c15d8737003a32dc1aa80650be230b45ee8c570c7e000c2ce852305f2212c59f8033086204c401f8ac502fa241c0038c17078627c201dc89d0686225c241863910e2007465b800100061e8444d88310aaa11b41a6876300a20204221822f083a0be417a89e900fa1bca002c8a3072e090c0028885113d001644f8639090601d41aa803b055e072c1e984e1000a020c04480790fa2053c13387408077007465b835511460a2c12181bd00020e5c0c18897113a11bc438852304fe27c4044807900d6018c0ab803b077e0d0429389bd0296035c0258140811301e41cb808702d205e428d4007819e1dc4209841711ba30d443383c307de04ec1368b13000e0d2a01fc89d112e18e42378483099e2204438800100061e842aa846d05ea1bcc33f867509a20b9402883d30a3a03fc31a87350c2a00fc4a74081913a226c418834d0aaa0d0c24186390002000c15785b912f6231403ec67b05390196442889e807f17cc192401d803a158c44f401d807e225c44e846f0002000c3d0889f0a96189c31c8483110a221c289845f003a0a2c121807507460a0415788a102160f4c4ff835900ca227c44e803f0c4e225c31c84830a960004001888708be007401385b7110a2284121828b05020abc049881d08de21c403e80450e7d019603281c5083a142200ec89d112e227c31c803f0c4e120c2a580010006117c28988a3182e0d0c00d88a1167e21fc616807300fe018412888970036227407d861b0002000c513834f15fe026451d8847017a0ac44ea818b053e1cdc2f88c2d0a4a2f74450863f110e315c442887105ea030c00e854b113a21c400080030f421bcc3f8867b0345007606981470cb62c4c00e4061944e0d3c0008aff013228ec44b8847017a0ac44ea818b053e227400183430e6e17c42928bdd0a96228431f801b110e315c4428881090618e42ce819709860bd403088970906227431c88710002000c3d08577038d018606980cf0ee2104c20b86df027609b41a581531226219c61a88dd0f8e2f1c3bd8b1300c101fe241862705f214ac26c84590a7210742e540738c72152c43887a1113619743b18427083611fc04740458cea19ec49e80ac807f00fc2b1889e807f0f0c513834f00022bfc04c8a3b112e211c05e82b103162ac410889711132010c039889f00ea1edc24382bb0e6e22845ee828b00062cfc019804502fa30b403e8c19007e221c62b403f886218fc483803f026a051c054826280fb01d444b8483113a18e4121800103060a2c1cb846f10e2000c3d0819305020abc15185b9103e0f4c39f867505ca147c043833f095e1b944ff4045913a21c444b8527010e011203ac89d112e21c444d8527010e0f0c022c243072e0cfc121828b112e227423788710002000c3d081d30d9218042428281075a0abc194804480e7221444f40718a461c4c307404380861b1c44f4043912e228c2f88c17144e211c51d800115fe2ac41088899069e026405e82b10316000c1e18c2d11422f7431f8071113e221c62b8073110e315c4518071114218fc5ee83c3112e17c460b8a27108e28ec0008aff156208444b88899069e026405e82b1000616740c580750f6e121c15d87370a4a2cfc01980d50ee2104c20b86df027609b41a581531226219c61a88dd0f8e2f1c240804280eb227444b888718ae01c4450863f17ba0f0c45185f1182e289c558897111320d3c0008aff013228ec42380bd0562000c0c58b3f13aa) (q (ReplayFast.packedGroup 6 0x2e00b801b002e00042e680250016221c44f400b8c5609844f88329055e16e402080231136002c44f401b81f2036c44f80f71146226400081111136021444e40178002203c406880b1002226431685cd004a005c000880f1002226431680250d62134c2f0897f0b81005e451845d004e00b444c862d0052226c00b89d3076a150444f82e50b5e006c2d8402d912e227c088889b0736274c18f82e5005a101c2ab83ed113900b600081c104a210841fc824680530004088889e804f221c44f402586262292011c0f70059008644f81fc803f1e84055401d855e0a9444b846f022d006e21084068033163c2c040179136150c41881b48013257c27f8016800f226c2938001114207044db88ce800b226c0928780800300040df88a080030004363889e80030004443889e8003000444f80050a020eca002c89f0a02001444f8897113a11bc43888a10002090c145830113e20abc0e5801f0c0219d43a0875904b5000644f85011142228c00d82a5000e013444f889d068600642a580010006024c0108bc717ba17c44428c170c7e315c002859d144e0d3c57f8099031630b40048cb7003a2b140b182b105321b3c2928023069e2bfc04c816305622cfc4ea402392da0b8c3b8803710ce30d446e87c7167e289c0b186db15fe257c58987388043000400187a1046625a41ac856d095100764408064801300040018019103a227c451889d0a96189c438801b1142001c0268885054a001418083550096095400480f308860bc42b882ef05fe08ac117835d04a221244f485e307d603ac3b4813d065203bc0c6827b020a05cc42a4019913e14046168001000e001459f8a27069e2bfc04c8ab1041a0ac44ea81f50036226445185f10006227c44288a1054a305c31f8c570db6187400c8cb717ba1cdc0128525158a0f3400b81470cb62c4c04a40078002000c44e88a3113e1e8444d88310aaa18dc2f4876310e20d0c0038093009e040c047842103f2016a003c89d10e2228c0028301113620c444f85550c6e17a42cd88a10a4e006c2a98a27069e000457f809909960ac45618003110a0a9460b863f0db618743d0859d03162ac41e68705090e0aec6168bdd0e6e149459f8017003a000457f8a270996001430e8ac315620f3400d8b3f002e305c4518301113620c444e889f0aaa18dc2f4859b185a0d3c04c82b10e0a121c0c582bb0e6e14945ee842710e22284293855300062214152863f0db61674221822f13d203e43278007147a130423f854c803b0d443038957132a23d4327867f000e088451e822f098e130444081491172082c013401b982e228c0028301113a00040018897113e22142418639003a21c41a18c2d0042152c3138093003621fc22f8513084e11fc15983f90242180407d871509862cfc65b80608043227400283011142228c44b889f003e30b42f8801d0002000c4428bdd144e0d3c57f8099108e28ec05e82b1182e18fc36d861d0b3a2264558804312e2084459f8cb7015e121c0fa8021000a03cc1aa889d112e18e4241803f08c61abc028814505de1342010c6b9158a1494003401f855e072c4fd897a803b227444b889f0c72228c0008003113620c42aa85e9068601cc00288a1112e28ec4518bdd113e226c5618451113a18e42aa88310bd2289c1a7800115fe026442380bd0562062c30e8705090e0aec39b83010b36000c4428c170c7e1b6c2ce8ab10a6e033c1558c2d167e001a00cc02111b60a1c0ba80f30012060c09180e7003e008c34e827700321a0c350835d074a0bb417d82ff020a066c0b681ef03c20dba002c89f110e001200bc70500650016002801d114a005c1d98501113d005e000800300762074002889d114622841528063009a227c2a5862701260d0c033801706b2201410e8367045e10742ab82b305f20fac1fc847b13d1005e6168c17114617c4450863f0002000c3d0803b103a2274002801d114a227c049854b06862f7459f8a27069e2bfc04c8067155e08340fa86cf0a4a0ac44ea83c318ae16741198bc712da0b8c3b88413082e011401d8001000a007445288a100c6227c2a580030f42227404988a3068608cc0338881078621fc313804d054a00241aa80170a46095422182f105de0bfc2b882f9045608bc0238483065209ec02c829103d607840c6811304060e241c683b9137a0174014874a808f2274438800100061e8437b83eb0d561f7a022ccb703621b7c252813b04da0d2c0a9891310ce30d446e87c7008e28f400d804500fe1bba033c01d114a0f0c00080030076227400288a100c6227c04988a30686189c438804d054a012c0338359100a15c410e83670dd608bc20e855705660be41fc825d13d204a40904067967e289c1a7800115fe026401d88a3000a22841528063009a0074452889f11020f0c0258065158a058c15889d5196e1edc61680030f422274049854b06862f7443f86270be218fc60b8c570b3a062c1198bc7052e1b3c292896d05c61dc4209841716261b7c39c813b04da0d2c0a9891310ce30d446e87c712be00cc0a6878d1096129403883e50dee120c51e4065913a0d0c000800310fe024c313854b10e21e8429388f50432155c04785a30a2d018e451803b113620c400080030f42013c2a1889d10e2227c04983430c6e1e043b18103011e108433d805b828602aa01dc005003a) (ReplayFast.packedGroup 6 0x227c31b80050c261dac19488d70059008644d863d113a11c401088b8804b00bc2dd802480630ef421a400d912e2274237863912f604dc43884610cf619d40d9848f022e1442000c00100b602740018009137a0ab4280800d097219fc157897a805f0a9438c8896805b0a9c38d80030971002600485d3113d00ae1e0800502ce0f040028243072e003c02440238782008a010c0c9018a01b200dc02d11b1005e063802a802b06d444d401186fe0012006c24d0029002614d800580660002001c003049a0082001c0030486158c44f40038042228c0178273065209d4134827100aa09bc00c889f0006025c04e8701112e0bdc07d88a1001200641398003012e225c23788a301f621c444f8701005e0ca4002805100ae1a7c2ad800d11460bdc07d818f0096004400b8341058e1bb200bc0db10e211bc0c0805e8023228c2958898801b0244172800d05ca147c0c0805e801b22641fe88210c1606da004c00905a200342a288990022012a004c003012e225c45088a301f621c444f86390e020bdc04e8b3f065200d4450800901ae002c0c0803911820cec4cb883903fe112424c8030801328ec1b9800b15fe02646168c17114617c444b8bdd1142005c292863f178e03ec44c8aaf016a0ac44ea896d05c61dc401b804111ba1f1c589873912be002430d82e700362b1201ac89b0096149c2aa883111ea1ebc33d87df0f021a842778034806f104c36c80590b3a00dc65b86a1009a010a00fc2e50a3e03941c98589003e175a02fc00502d6007c28d404b9136012c2938831087222e2028c2f7113e00140c78101117201440bd4011913e18e445085450bba0ef4438847f0022109a02bc18f113e11bc07d863905ee05ec028810112d20d1c04880e50726162400f846080a3061423783390ce5012e31c889b0e76149c4188555069a16043c082b303760b0a021c00b01ca0e4c02b8589074e010c0b280a303fe044c19b83268087029c0bf8187043d00d6005804d000603941c98057006a0b6c2c483a70bfa01a4182844900be05bc0c382b4805f09cc017824d00060564380402f8ac6227a010c5d3113d006612885f48023201c454400d913e0044006808b03920a4c3198979112e18e438182d30cc61c0401781d70d4e00a4028889b0cf611ac3b140119146090c381400d801a0e1444d812700720cd40e4818101da012c44f824d0852093c4b08555061621e41ac8018801b18cc14981c9001a0044017809d0616084c13d400b8042002a012c043114a0f04012405d8086009202dc885114900de021803680b3010c0ae40578086161a027c0430c8d0136021838c80971e4c4524049808623aa023c04307050116021850e804b00944524043910a227a020cc2d0be220d201fc897121e227201dc897092600ea007c00f0022076c13c401380660034009809b0aa1006644d80e1111e0d0400c403b913a225c0d98402805f043c04e802e80670f04001402d84a21c3413e402b913a03643984029852621d40294027912e227423784910a99008e15f81d509d6227a00fc0491139006e06d8056800b00140054017978e18fc09c86ce800f228c0d0807a800b07f444f40039242000400281c9113e002c00180071062005c451802304a20934127801b11420d2407e88990bc6189c1d5889d10e2149c31b893108aa01442d58143003d008e00b88a3000e227c002800b0002227431b88310aaa000c3d088a1022a009c261401b8176000200bc001000a0b240e482430746005c1ae815b11320bec17f86e70ce1005e44f8627000e001400b83a30b760c3c44e40078002001444d80f51132227c44e81a5000e00042a58627002e18ac1d188970c72144a003c8a3022a2282002c89f110a006c44d889f000e227431b8004800f002c00187a10036226c364889f0aaa20c401682431146093412888a100520a9400081c9113a21c41a189950a4e23d40e98637126204fc2c2867f0212009c2a985ab08b20c5c1108007063a0c64191802b06521a0c0f280df05ee186415980771102008a016c00b0036228401482a5113600040e4889f000600b445187a11062155444e8871132a149c31b867f119e1e042a9803309a2088446d81e1005500ce451870d0ee6002c00180f701f20422016c00b0036228400081c90052226c001828b0506028404f82d107061824439819d035e22742938831127500a600d889b113e225c418889d0e3223d423940278016000c2dd867c804b0afc10040238016000c31383f910fe168c25a401b8036227c00088a1057e151200dc89f1146005c121828b0002072400d889f11460004443862a8037227444f88970c72002c00187a1000206944038281055e27fa00bc0010652122c130400b9142227c00b80f901b603dc005889b010a2272005c001001601bc0124017913e009400b80230002203c40388a308ba070431180271136006c15280290652184418b80f08053009c44d86230002203c1f6889c804f0094005806f0001008e000800b0b9a00940e082bf0e4e227c01183e11135008e00081c10b9a005c451800b004a227c443880d10160b940138205090609441268897080e05540114027800207042e6800b004a0afc393889f0c46226c40783ed1139008e00081c1082216344b089928037225c2418558802f227c0008025110e18ac44b86051139))) (q (ReplayFast.packedGroup 3 0x227423788f50041004645083c1000a004c44f83c10aaa0044016889d0c6e001401280170032000c07d8029006225ec3e78014804b00144508897007a221c44f4013913218cc2c5801312c200940ec4017913e005c44e846f114207541e080110c6e00141b18027078216ec02e4027804e228400286330a31009e2488421007600fc19484ac80230f044518243002221cc0224011914622840ea8243000a0f04008889706c6227444f8527005e04bc013402d9142075444e83c1113e00140168023114100b645182430022225c2378363005a15cc0178871025e009a017c2430782227c002800f0056011c4398086805b) (q (ReplayFast.packedGroup 2 0x221c01e800b112e0a4c0048053003609ec44e863908de21c407d800d086e14d42dd85b511720074175801f0855001e45080111136008c1e0889f000a228c1218007110e003a003c8a30486001400980071379004e44f88a311420754443802a8023227443888a10c66004444b803d0009004644f8011005a) (ReplayFast.packedGroup 1 0x227c2e980090b9a227444f8005000e026c04e8887114200f444b81bf0006000402740098b9a001445081bf113e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000804000000000002000000000000020084020000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000804000000000002000000000000020084020000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000804000000000002000000000000020084020000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 77, 86, 91, 101, 157, 206, 215, 231, 235, 251] 0x800088000804000000000002000000000000020084020000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
